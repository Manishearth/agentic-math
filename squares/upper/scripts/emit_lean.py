"""Witness converter and Lean 4 case emitter for upper-bound square packings.

Generates:
1. Clean-schema JSON witness `squares/upper/witnesses/n536.json` from numerical coordinates.
2. Exact integer-interval Lean 4 proof `Squares/Cases/N536.lean` (`Squares.Upper.Interval`).
3. 12 exact Z[sqrt(2)] quarter-integer Lean 4 proofs (`Squares.Upper.Sqrt2`).
4. 2 exact Z[sqrt(2), sqrt(1+sqrt(2))] quarter-integer Lean 4 proofs (`Squares.Upper.QAlpha`).
5. Aggregator module `Squares/Cases/UpperAll.lean`.

Every generated witness is independently verified in Python using the exact same integer
predicates as the corresponding Lean 4 kernel checker prior to emitting Lean source files.
"""

from __future__ import annotations

import argparse
import functools
import json
import math
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[3]
WITNESS_DIR = REPO_ROOT / "squares" / "upper" / "witnesses"
CASES_DIR = REPO_ROOT / "squares" / "lean" / "Squares" / "Cases"

SQRT2 = math.sqrt(2.0)
ALPHA = math.sqrt(1.0 + SQRT2)

SQRT2_CASES = [101, 122, 124, 145, 148, 173, 197, 200, 226, 290, 291, 294]
QALPHA_CASES = [54, 178]


# ---------------------------------------------------------------------------
# Exact integer sign & arithmetic replicas (matching Lean checkers bit-for-bit)
# ---------------------------------------------------------------------------

def zsqrt2_add(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] + y[0], x[1] + y[1])


def zsqrt2_sub(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] - y[0], x[1] - y[1])


def zsqrt2_neg(x: tuple[int, int]) -> tuple[int, int]:
    return (-x[0], -x[1])


def zsqrt2_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def zsqrt2_nonneg(z: tuple[int, int]) -> bool:
    a, b = z
    if a >= 0:
        return True if b >= 0 else (2 * b * b <= a * a)
    return (a * a <= 2 * b * b) if b >= 0 else False


def qalpha_add(x: tuple[int, int, int, int], y: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def qalpha_sub(x: tuple[int, int, int, int], y: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def qalpha_neg(x: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (-x[0], -x[1], -x[2], -x[3])


def qalpha_mul(x: tuple[int, int, int, int], y: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    p1, q1 = (x[0], x[1]), (x[2], x[3])
    p2, q2 = (y[0], y[1]), (y[2], y[3])
    real_part = zsqrt2_add(zsqrt2_mul(p1, p2), zsqrt2_mul(zsqrt2_mul(q1, q2), (1, 1)))
    alpha_part = zsqrt2_add(zsqrt2_mul(p1, q2), zsqrt2_mul(q1, p2))
    return (real_part[0], real_part[1], alpha_part[0], alpha_part[1])


def qalpha_nonneg(x: tuple[int, int, int, int]) -> bool:
    p, q = (x[0], x[1]), (x[2], x[3])
    p2 = zsqrt2_mul(p, p)
    q2 = zsqrt2_mul(zsqrt2_mul(q, q), (1, 1))
    if zsqrt2_nonneg(p):
        return True if zsqrt2_nonneg(q) else zsqrt2_nonneg(zsqrt2_sub(p2, q2))
    return zsqrt2_nonneg(zsqrt2_sub(q2, p2)) if zsqrt2_nonneg(q) else False


QALPHA_C0 = (1, -1, 1, 0)
QALPHA_S0 = (1, 0, -1, 1)


# ---------------------------------------------------------------------------
# Coordinate lifting helpers
# ---------------------------------------------------------------------------

def lift_zsqrt2_quarter(val: float) -> tuple[int, int]:
    v4 = val * 4.0
    best_err = float("inf")
    best = (0, 0)
    for b in range(-64, 65):
        a = round(v4 - b * SQRT2)
        err = abs(v4 - (a + b * SQRT2))
        if err < best_err:
            best_err = err
            best = (a, b)
    if best_err > 1e-11:
        raise ValueError(f"Failed to lift {val} to (1/4) Z[sqrt2]: residual={best_err}")
    return best


def lift_qalpha_quarter(val: float) -> tuple[int, int, int, int]:
    v4 = val * 4.0
    best_err = float("inf")
    best = (0, 0, 0, 0)
    for d in range(-12, 13):
        for c in range(-12, 13):
            rem1 = v4 - c * ALPHA - d * SQRT2 * ALPHA
            for b in range(-16, 17):
                a = round(rem1 - b * SQRT2)
                err = abs(rem1 - (a + b * SQRT2))
                if err < best_err:
                    best_err = err
                    best = (a, b, c, d)
    if best_err > 1e-11:
        raise ValueError(f"Failed to lift {val} to (1/4) Z[sqrt2, alpha]: residual={best_err}")
    return best


def write_if_changed(path: Path, content: str) -> None:
    if path.exists() and path.read_bytes() == content.encode("utf-8"):
        return
    with path.open("w", encoding="utf-8", newline="\n") as f:
        f.write(content)


def fmt_int(n: int) -> str:
    return f"({n})" if n < 0 else str(n)


def format_chunks(elem_type: str, entries: list[str], chunk_size: int = 50) -> tuple[str, str]:
    """Emit chunked list definitions so Lean elaboration stays shallow."""
    chunks: list[list[str]] = [
        entries[i : i + chunk_size] for i in range(0, len(entries), chunk_size)
    ]
    lines: list[str] = []
    chunk_names: list[str] = []
    for idx, ch in enumerate(chunks):
        name = f"squaresChunk{idx}"
        chunk_names.append(name)
        lines.append(f"private def {name} : List {elem_type} := [")
        for j, entry in enumerate(ch):
            comma = "," if j + 1 < len(ch) else ""
            lines.append(f"  {entry}{comma}")
        lines.append("]")
        lines.append("")
    concat_expr = " ++ ".join(chunk_names)
    lines.append(f"private def squares : List {elem_type} :=")
    lines.append(f"  {concat_expr}")
    return "\n".join(lines), f"squaresChunk0"


# ---------------------------------------------------------------------------
# Case 1: n = 536 (Interval checker)
# ---------------------------------------------------------------------------

def mul_lo(k: int, lo: int, hi: int) -> int:
    return k * lo if k >= 0 else k * hi


def mul_hi(k: int, lo: int, hi: int) -> int:
    return k * hi if k >= 0 else k * lo


def verify_interval_packing(
    D: int, Lnum: int, Lden: int, squares: list[tuple[int, int, int, int, int, int]]
) -> tuple[bool, int]:
    """Exact replica of Squares.Upper.checkIntervalPacking; returns (ok, pair_checks)."""
    assert D > 0 and Lden > 0
    for idx, (x, y, cLo, cHi, sLo, sHi) in enumerate(squares):
        checks = [
            0 <= cLo <= cHi,
            0 <= sLo <= sHi,
            cLo * cLo + sLo * sLo <= D * D <= cHi * cHi + sHi * sHi,
            cHi + sHi <= 2 * x,
            cHi + sHi <= 2 * y,
            (2 * x + cHi + sHi) * Lden <= 2 * D * Lnum,
            (2 * y + cHi + sHi) * Lden <= 2 * D * Lnum,
        ]
        if not all(checks):
            print(f"Square {idx} failed checkIntervalSquare: {checks}")
            return False, 0

    def xLo2(s: tuple[int, int, int, int, int, int]) -> int:
        return 2 * s[0] - (s[3] + s[5])

    def xHi2(s: tuple[int, int, int, int, int, int]) -> int:
        return 2 * s[0] + (s[3] + s[5])

    for i in range(len(squares) - 1):
        if not (xLo2(squares[i]) <= xLo2(squares[i + 1])):
            print(f"Not sorted at {i}")
            return False, 0

    def sep_aabb(a: tuple[int, int, int, int, int, int], b: tuple[int, int, int, int, int, int]) -> bool:
        sumH = (a[3] + a[5]) + (b[3] + b[5])
        dx2 = 2 * (b[0] - a[0])
        dy2 = 2 * (b[1] - a[1])
        return sumH <= dx2 or sumH <= -dx2 or sumH <= dy2 or sumH <= -dy2

    def sep_axes_of(a: tuple[int, int, int, int, int, int], b: tuple[int, int, int, int, int, int]) -> bool:
        dx = b[0] - a[0]
        dy = b[1] - a[1]
        rhs = (
            D * D
            + a[3] * b[3]
            + a[5] * b[5]
            + max(a[5] * b[3] - a[2] * b[4], a[3] * b[5] - a[4] * b[2])
        )
        p1Lo = mul_lo(dx, a[2], a[3]) + mul_lo(dy, a[4], a[5])
        p1Hi = mul_hi(dx, a[2], a[3]) + mul_hi(dy, a[4], a[5])
        p2Lo = mul_lo(-dx, a[4], a[5]) + mul_lo(dy, a[2], a[3])
        p2Hi = mul_hi(-dx, a[4], a[5]) + mul_hi(dy, a[2], a[3])
        return (
            rhs <= 2 * p1Lo
            or rhs <= -2 * p1Hi
            or rhs <= 2 * p2Lo
            or rhs <= -2 * p2Hi
        )

    pair_checks = 0
    for i in range(len(squares)):
        a = squares[i]
        for j in range(i + 1, len(squares)):
            b = squares[j]
            if xHi2(a) <= xLo2(b):
                break
            pair_checks += 1
            if not (sep_aabb(a, b) or sep_axes_of(a, b) or sep_axes_of(b, a)):
                print(f"Pair ({i}, {j}) failed intervalPairCheck")
                return False, pair_checks
    return True, pair_checks


def build_n536(src: Path | None = None) -> None:
    src = src or (WITNESS_DIR / "n536.json")
    with src.open("r", encoding="utf-8") as f:
        raw = json.load(f)

    Lnum = int(raw.get("side_num", 2365659870130244613))
    Lden = int(raw.get("side_den", 100000000000000000))
    assert raw["n"] == 536
    assert len(raw["squares"]) == 536

    D = 10**13
    interval_squares: list[tuple[int, int, int, int, int, int]] = []
    for sq in raw["squares"]:
        theta = sq["theta"] % (math.pi / 2.0)
        c = math.cos(theta)
        s = math.sin(theta)
        x = round(sq["cx"] * D)
        y = round(sq["cy"] * D)
        cLo = max(0, math.floor(c * D) - 1)
        cHi = math.ceil(c * D) + 1
        sLo = max(0, math.floor(s * D) - 1)
        sHi = math.ceil(s * D) + 1
        while cLo * cLo + sLo * sLo > D * D:
            if cLo > 0:
                cLo -= 1
            if sLo > 0:
                sLo -= 1
        while cHi * cHi + sHi * sHi < D * D:
            cHi += 1
            sHi += 1
        interval_squares.append((x, y, cLo, cHi, sLo, sHi))

    interval_squares.sort(key=lambda sq: (2 * sq[0] - (sq[3] + sq[5]), sq[1]))
    ok, pair_checks = verify_interval_packing(D, Lnum, Lden, interval_squares)
    if not ok:
        raise RuntimeError("N536 interval verification failed at D=10^13")
    print(f"[OK] N536 verified in Python (D={D}, sweep pair checks={pair_checks})")

    entries = [
        f"⟨{x}, {y}, {cLo}, {cHi}, {sLo}, {sHi}⟩"
        for (x, y, cLo, cHi, sLo, sHi) in interval_squares
    ]
    chunks_src, _ = format_chunks("IntervalSquare", entries, chunk_size=50)

    lean_src = f"""import Squares.Upper.Interval

/-!
# Formal Upper Bound for `n = 536`

Proves `s(536) ≤ 2365659870130244613 / 10^17 ≈ 23.65659870130244613`,
a strict improvement over the prior C3 benchmark for `n = 536`, verified in Lean's
kernel via `Squares.Upper.checkIntervalPacking` (pure integer arithmetic + IVT lifting).
-/

namespace Squares.Cases.N536

open Squares Squares.Upper

private def D : Int := {D}
private def Lnum : Int := {Lnum}
private def Lden : Int := {Lden}

{chunks_src}

private theorem squares_length : squares.length = 536 := by
  simp only [squares, List.length_append]
  rfl

set_option maxRecDepth 4096 in
private theorem check_ok : checkIntervalPacking D Lnum Lden squares = true := by
  decide

/-- Formal proof of `ValidPacking 536 (2365659870130244613 / 10^17)`. -/
theorem packing_n536 :
    ValidPacking 536 ((2365659870130244613 : ℝ) / 100000000000000000) := by
  have h := checkIntervalPacking_sound D Lnum Lden squares check_ok
  rw [squares_length] at h
  have hL : ((Lnum : ℝ) / (Lden : ℝ)) =
      ((2365659870130244613 : ℝ) / 100000000000000000) := by
    simp only [Lnum, Lden]
    push_cast
    rfl
  rw [hL] at h
  exact h

end Squares.Cases.N536
"""
    CASES_DIR.mkdir(parents=True, exist_ok=True)
    write_if_changed(CASES_DIR / "N536.lean", lean_src)


# ---------------------------------------------------------------------------
# Case 2: 12 exact Z[sqrt2] quarter-integer cases
# ---------------------------------------------------------------------------

def verify_sqrt2_packing(
    La: int, Lb: int, squares: list[tuple[int, int, int, int, bool]]
) -> tuple[bool, int]:
    L = (La, Lb)

    def hAxis(rot: bool) -> tuple[int, int]:
        return (0, 2) if rot else (2, 0)

    def hDiag(rot: bool) -> tuple[int, int]:
        return (0, 2) if rot else (4, 0)

    def xLo(sq: tuple[int, int, int, int, bool]) -> tuple[int, int]:
        return zsqrt2_sub((sq[0], sq[1]), hAxis(sq[4]))

    def xHi(sq: tuple[int, int, int, int, bool]) -> tuple[int, int]:
        return zsqrt2_add((sq[0], sq[1]), hAxis(sq[4]))

    for idx, (xa, xb, ya, yb, rot) in enumerate(squares):
        x, y, h = (xa, xb), (ya, yb), hAxis(rot)
        ok = (
            zsqrt2_nonneg(zsqrt2_sub(x, h))
            and zsqrt2_nonneg(zsqrt2_sub(L, zsqrt2_add(x, h)))
            and zsqrt2_nonneg(zsqrt2_sub(y, h))
            and zsqrt2_nonneg(zsqrt2_sub(L, zsqrt2_add(y, h)))
        )
        if not ok:
            print(f"Sqrt2 square {idx} failed containment")
            return False, 0

    for i in range(len(squares) - 1):
        if not zsqrt2_nonneg(zsqrt2_sub(xLo(squares[i + 1]), xLo(squares[i]))):
            print(f"Sqrt2 not sorted at {i}")
            return False, 0

    pair_checks = 0
    for i in range(len(squares)):
        a = squares[i]
        for j in range(i + 1, len(squares)):
            b = squares[j]
            if zsqrt2_nonneg(zsqrt2_sub(xLo(b), xHi(a))):
                break
            pair_checks += 1
            dx = zsqrt2_sub((b[0], b[1]), (a[0], a[1]))
            dy = zsqrt2_sub((b[2], b[3]), (a[2], a[3]))
            sumA = zsqrt2_add(hAxis(a[4]), hAxis(b[4]))
            sumD = zsqrt2_add(hDiag(a[4]), hDiag(b[4]))
            dPlus = zsqrt2_add(dx, dy)
            dMinus = zsqrt2_sub(dx, dy)
            sep = (
                zsqrt2_nonneg(zsqrt2_sub(dx, sumA))
                or zsqrt2_nonneg(zsqrt2_sub(zsqrt2_neg(dx), sumA))
                or zsqrt2_nonneg(zsqrt2_sub(dy, sumA))
                or zsqrt2_nonneg(zsqrt2_sub(zsqrt2_neg(dy), sumA))
                or zsqrt2_nonneg(zsqrt2_sub(dPlus, sumD))
                or zsqrt2_nonneg(zsqrt2_sub(zsqrt2_neg(dPlus), sumD))
                or zsqrt2_nonneg(zsqrt2_sub(dMinus, sumD))
                or zsqrt2_nonneg(zsqrt2_sub(zsqrt2_neg(dMinus), sumD))
            )
            if not sep:
                print(f"Sqrt2 pair ({i}, {j}) failed SAT")
                return False, pair_checks
    return True, pair_checks


def pretty_sqrt2_side(La: int, Lb: int) -> str:
    """Canonical Lean ℝ expression for (La + Lb * √2) / 4."""
    assert La % 4 == 0
    a_int = La // 4
    if Lb % 4 == 0:
        b_int = Lb // 4
        return f"({a_int} : ℝ) + {b_int} * Real.sqrt 2"
    if Lb % 2 == 0:
        b_half = Lb // 2
        return f"({a_int} : ℝ) + {b_half} * Real.sqrt 2 / 2"
    return f"(({La} : ℝ) + {Lb} * Real.sqrt 2) / 4"


def build_sqrt2_case(n: int, seeds_dir: Path) -> None:
    src = seeds_dir / f"n_{n:03d}.json"
    with src.open("r", encoding="utf-8") as f:
        raw = json.load(f)
    assert len(raw["squares"]) == n
    La, Lb = lift_zsqrt2_quarter(raw["L"])

    squares: list[tuple[int, int, int, int, bool]] = []
    for sq in raw["squares"]:
        xa, xb = lift_zsqrt2_quarter(sq["cx"])
        ya, yb = lift_zsqrt2_quarter(sq["cy"])
        rot = abs(sq["theta"]) > 0.1
        squares.append((xa, xb, ya, yb, rot))

    def cmp_sqrt2(a: tuple[int, int, int, int, bool], b: tuple[int, int, int, int, bool]) -> int:
        ha = (0, 2) if a[4] else (2, 0)
        hb = (0, 2) if b[4] else (2, 0)
        xa_lo = zsqrt2_sub((a[0], a[1]), ha)
        xb_lo = zsqrt2_sub((b[0], b[1]), hb)
        if xa_lo != xb_lo:
            return -1 if zsqrt2_nonneg(zsqrt2_sub(xb_lo, xa_lo)) else 1
        ya = (a[2], a[3])
        yb = (b[2], b[3])
        if ya != yb:
            return -1 if zsqrt2_nonneg(zsqrt2_sub(yb, ya)) else 1
        return 0

    squares.sort(key=functools.cmp_to_key(cmp_sqrt2))
    ok, pair_checks = verify_sqrt2_packing(La, Lb, squares)
    if not ok:
        raise RuntimeError(f"N{n} Sqrt2 verification failed")

    side_expr = pretty_sqrt2_side(La, Lb)
    print(f"[OK] N{n:3d} verified in Python (L={side_expr}, sweep pair checks={pair_checks})")

    entries = [
        f"⟨{fmt_int(xa)}, {fmt_int(xb)}, {fmt_int(ya)}, {fmt_int(yb)}, {'true' if rot else 'false'}⟩"
        for (xa, xb, ya, yb, rot) in squares
    ]
    chunks_src, _ = format_chunks("Sqrt2Square", entries, chunk_size=50)

    lean_src = f"""import Squares.Upper.Sqrt2

/-!
# Exact Zero-Padding Algebraic Packing for `n = {n}`

Proves `ValidPacking {n} ({side_expr})` in `(1/4) ℤ[√2]` with angles `{{0°, 45°}}`,
verified in Lean's kernel via `Squares.Upper.checkSqrt2Packing`.
-/

namespace Squares.Cases.N{n}

open Squares Squares.Upper

private def La : Int := {fmt_int(La)}
private def Lb : Int := {fmt_int(Lb)}

{chunks_src}

private theorem squares_length : squares.length = {n} := by
  simp only [squares, List.length_append]
  rfl

set_option maxRecDepth 4096 in
private theorem check_ok : checkSqrt2Packing La Lb squares = true := by
  decide

/-- Exact zero-padding upper bound for `n = {n}`: `s({n}) ≤ {side_expr}`. -/
theorem packing_n{n} :
    ValidPacking {n} ({side_expr}) := by
  have h := checkSqrt2Packing_sound La Lb squares check_ok
  rw [squares_length] at h
  have hL : (((La : ℝ) + (Lb : ℝ) * Real.sqrt 2) / 4) = ({side_expr}) := by
    simp only [La, Lb]
    push_cast
    ring
  rw [hL] at h
  exact h

end Squares.Cases.N{n}
"""
    write_if_changed(CASES_DIR / f"N{n}.lean", lean_src)


# ---------------------------------------------------------------------------
# Case 3: 2 exact Q(alpha) quarter-integer cases (n = 54, 178)
# ---------------------------------------------------------------------------

def verify_qalpha_packing(
    L4: tuple[int, int, int, int],
    squares: list[tuple[tuple[int, int, int, int], tuple[int, int, int, int], bool]],
) -> tuple[bool, int]:
    def hAxis(rot: bool) -> tuple[int, int, int, int]:
        return (2, -1, 0, 1) if rot else (2, 0, 0, 0)

    def hRot(rot: bool) -> tuple[int, int, int, int]:
        return (4, 0, 0, 0) if rot else (4, -2, 0, 2)

    def xLo(sq: tuple[tuple[int, int, int, int], tuple[int, int, int, int], bool]) -> tuple[int, int, int, int]:
        return qalpha_sub(sq[0], hAxis(sq[2]))

    def xHi(sq: tuple[tuple[int, int, int, int], tuple[int, int, int, int], bool]) -> tuple[int, int, int, int]:
        return qalpha_add(sq[0], hAxis(sq[2]))

    for idx, (x, y, rot) in enumerate(squares):
        h = hAxis(rot)
        ok = (
            qalpha_nonneg(qalpha_sub(x, h))
            and qalpha_nonneg(qalpha_sub(L4, qalpha_add(x, h)))
            and qalpha_nonneg(qalpha_sub(y, h))
            and qalpha_nonneg(qalpha_sub(L4, qalpha_add(y, h)))
        )
        if not ok:
            print(f"QAlpha square {idx} failed containment")
            return False, 0

    for i in range(len(squares) - 1):
        if not qalpha_nonneg(qalpha_sub(xLo(squares[i + 1]), xLo(squares[i]))):
            print(f"QAlpha not sorted at {i}")
            return False, 0

    pair_checks = 0
    for i in range(len(squares)):
        a = squares[i]
        for j in range(i + 1, len(squares)):
            b = squares[j]
            if qalpha_nonneg(qalpha_sub(xLo(b), xHi(a))):
                break
            pair_checks += 1
            dx = qalpha_sub(b[0], a[0])
            dy = qalpha_sub(b[1], a[1])
            sumA = qalpha_add(hAxis(a[2]), hAxis(b[2]))
            sumR = qalpha_add(hRot(a[2]), hRot(b[2]))
            pRot1 = qalpha_add(qalpha_mul(dx, QALPHA_C0), qalpha_mul(dy, QALPHA_S0))
            pRot2 = qalpha_sub(qalpha_mul(dy, QALPHA_C0), qalpha_mul(dx, QALPHA_S0))
            sep = (
                qalpha_nonneg(qalpha_sub(dx, sumA))
                or qalpha_nonneg(qalpha_sub(qalpha_neg(dx), sumA))
                or qalpha_nonneg(qalpha_sub(dy, sumA))
                or qalpha_nonneg(qalpha_sub(qalpha_neg(dy), sumA))
                or qalpha_nonneg(qalpha_sub(pRot1, sumR))
                or qalpha_nonneg(qalpha_sub(qalpha_neg(pRot1), sumR))
                or qalpha_nonneg(qalpha_sub(pRot2, sumR))
                or qalpha_nonneg(qalpha_sub(qalpha_neg(pRot2), sumR))
            )
            if not sep:
                print(f"QAlpha pair ({i}, {j}) failed SAT")
                return False, pair_checks
    return True, pair_checks


def build_qalpha_case(n: int, seeds_dir: Path) -> None:
    src = seeds_dir / f"n_{n:03d}.json"
    with src.open("r", encoding="utf-8") as f:
        raw = json.load(f)
    assert len(raw["squares"]) == n
    L4 = lift_qalpha_quarter(raw["L"])

    squares: list[tuple[tuple[int, int, int, int], tuple[int, int, int, int], bool]] = []
    for sq in raw["squares"]:
        x = lift_qalpha_quarter(sq["cx"])
        y = lift_qalpha_quarter(sq["cy"])
        rot = abs(sq["theta"]) > 0.1
        squares.append((x, y, rot))

    def cmp_qalpha(
        a: tuple[tuple[int, int, int, int], tuple[int, int, int, int], bool],
        b: tuple[tuple[int, int, int, int], tuple[int, int, int, int], bool],
    ) -> int:
        ha = (2, -1, 0, 1) if a[2] else (2, 0, 0, 0)
        hb = (2, -1, 0, 1) if b[2] else (2, 0, 0, 0)
        xa_lo = qalpha_sub(a[0], ha)
        xb_lo = qalpha_sub(b[0], hb)
        if xa_lo != xb_lo:
            return -1 if qalpha_nonneg(qalpha_sub(xb_lo, xa_lo)) else 1
        if a[1] != b[1]:
            return -1 if qalpha_nonneg(qalpha_sub(b[1], a[1])) else 1
        return 0

    squares.sort(key=functools.cmp_to_key(cmp_qalpha))
    ok, pair_checks = verify_qalpha_packing(L4, squares)
    if not ok:
        raise RuntimeError(f"N{n} QAlpha verification failed")

    a_int = L4[0] // 4
    assert L4 == (a_int * 4, -2, 4, 0), f"Unexpected L4 for n={n}: {L4}"
    side_expr = f"({a_int} : ℝ) - Real.sqrt 2 / 2 + Real.sqrt (1 + Real.sqrt 2)"
    print(f"[OK] N{n:3d} verified in Python (L={side_expr}, sweep pair checks={pair_checks})")

    def fmt_elem(e: tuple[int, int, int, int]) -> str:
        return f"⟨{fmt_int(e[0])}, {fmt_int(e[1])}, {fmt_int(e[2])}, {fmt_int(e[3])}⟩"

    entries = [
        f"⟨{fmt_elem(x)}, {fmt_elem(y)}, {'true' if rot else 'false'}⟩"
        for (x, y, rot) in squares
    ]
    chunks_src, _ = format_chunks("QAlphaSquare", entries, chunk_size=50)

    lean_src = f"""import Squares.Upper.QAlpha

/-!
# Exact Zero-Padding Algebraic Packing for `n = {n}`

Proves `ValidPacking {n} ({side_expr})` in `(1/4) ℤ[√2, √(1 + √2)]` with angles `{{0°, θ₀}}`,
verified in Lean's kernel via `Squares.Upper.checkQAlphaPacking`.
-/

namespace Squares.Cases.N{n}

open Squares Squares.Upper

private def L4 : QAlphaElem := {fmt_elem(L4)}

{chunks_src}

private theorem squares_length : squares.length = {n} := by
  simp only [squares, List.length_append]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check_ok : checkQAlphaPacking L4 squares = true := by
  decide

/-- Exact zero-padding upper bound for `n = {n}`: `s({n}) ≤ {side_expr}`. -/
theorem packing_n{n} :
    ValidPacking {n} ({side_expr}) := by
  have h := checkQAlphaPacking_sound L4 squares check_ok
  rw [squares_length] at h
  have hL : L4.toReal / 4 = ({side_expr}) := by
    simp only [L4, QAlphaElem.toReal, alpha]
    push_cast
    ring
  rw [hL] at h
  exact h

end Squares.Cases.N{n}
"""
    write_if_changed(CASES_DIR / f"N{n}.lean", lean_src)


def build_upper_all() -> None:
    all_ns = sorted(QALPHA_CASES + SQRT2_CASES + [536])
    imports = "\n".join(f"import Squares.Cases.N{n}" for n in all_ns)
    src = f"""{imports}

/-!
# Aggregator for All Formal Upper-Bound Square Packing Proofs

Imports all 15 formally verified upper-bound cases:
* 1 strict C3 improvement (`n = 536`, pure integer interval + IVT lifting)
* 2 exact zero-padding `ℤ[√2, √(1 + √2)]` cases (`n = 54, 178`)
* 12 exact zero-padding `ℤ[√2]` cases (`n = 101, 122, 124, 145, 148, 173, 197, 200, 226, 290, 291, 294`)
-/
"""
    write_if_changed(CASES_DIR / "UpperAll.lean", src)


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Verify and emit Lean 4 upper-bound square-packing case files."
    )
    parser.add_argument(
        "--n536-witness",
        type=Path,
        default=WITNESS_DIR / "n536.json",
        help="Path to the n = 536 float64 seed witness JSON (default: squares/upper/witnesses/n536.json).",
    )
    parser.add_argument(
        "--seeds-dir",
        type=Path,
        default=None,
        help="Optional directory containing float64 seed JSONs `n_XXX.json` to regenerate the 14 algebraic cases.",
    )
    args = parser.parse_args()

    build_n536(args.n536_witness)
    if args.seeds_dir is not None:
        for n in QALPHA_CASES:
            build_qalpha_case(n, args.seeds_dir)
        for n in SQRT2_CASES:
            build_sqrt2_case(n, args.seeds_dir)
    build_upper_all()
    print("Lean upper-bound emission completed successfully.")


if __name__ == "__main__":
    main()
