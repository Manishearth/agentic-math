//! Verified Lean 4 Part 1 & Part 2 witness export and `.lean` case file emitter.
//!
//! Generates and self-verifies the exact pure-integer witness data for `Squares/Cases/N42.lean`:
//! - Part 1: exact rotated-frame `(u, v)` integer strip-cover intervals & slices directly
//!   from the verified `qT = 8192` Weierstrass half-angle partition covering all `theta in [0, pi/2]`.
//! - Part 2: `D4` symmetry permutations (`SymPerm`), packed core bitmasks, and compressed
//!   lexicographic DFS witness streams (`evalStream` / `checkSubsetsRange`) matching
//!   `Squares/Lower/MarkCover.lean`.

use num_bigint::BigInt;
use num_traits::ToPrimitive;
use serde::{Deserialize, Serialize};
use std::fmt::Write as FmtWrite;

use crate::cert::{Certificate, CoverInterval, SymmetryElem};
use crate::marks::{indices_to_mask, permute_mask};
use crate::part1::verify_part1;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeanRotSlice {
    pub u_lo: i128,
    pub u_hi: i128,
    pub v_lo: i128,
    pub v_hi: i128,
    pub marks: Vec<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeanRotInterval {
    pub t_lo: usize,
    pub t_hi: usize,
    pub bound: i64,
    pub r_scaled: i128,
    pub slices: Vec<LeanRotSlice>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeanSymPerm {
    pub name: String,
    pub swap: bool,
    pub flip_x: bool,
    pub flip_y: bool,
    pub perm: Vec<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeanSubsetChunk {
    pub lo: usize,
    pub hi: usize,
    pub stream: Vec<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeanCore {
    pub id: usize,
    pub mask: u64,
    pub marks: Vec<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeanExport {
    pub n: usize,
    pub num_marks: usize,
    pub unit: i64,
    pub half_board: i64,
    pub own_radius: i64,
    pub marks: Vec<[i64; 2]>,
    pub qt: i64,
    pub intervals: Vec<CoverInterval>,
    pub rot_intervals: Vec<LeanRotInterval>,
    pub symmetries: Vec<SymmetryElem>,
    pub lean_syms: Vec<LeanSymPerm>,
    pub cores: Vec<LeanCore>,
    pub num_subsets: usize,
    pub num_orbits: usize,
    pub witness_stream: Vec<[usize; 2]>,
    pub subset_chunks: Vec<LeanSubsetChunk>,
}

// ============================================================================
// Part 1: Exact Rotated-Frame Integer Strip-Cover Builder & Self-Verifier
// ============================================================================

fn floor_div_bigint(a: &BigInt, b: &BigInt) -> BigInt {
    let q = a / b;
    let r = a % b;
    if r != BigInt::from(0) && (r < BigInt::from(0)) != (*b < BigInt::from(0)) {
        q - BigInt::from(1)
    } else {
        q
    }
}

fn ceil_div_bigint(a: &BigInt, b: &BigInt) -> BigInt {
    -floor_div_bigint(&(-a), b)
}

fn build_and_verify_rot_intervals(cert: &Certificate) -> Result<Vec<LeanRotInterval>, String> {
    let qt = cert.part1.qt;
    let h = cert.half_board;
    let u = cert.unit;
    let own_rad = cert.own_radius;

    let mut out = Vec::with_capacity(cert.part1.intervals.len());
    let mut cur_t = 0i64;

    for (iv_idx, iv) in cert.part1.intervals.iter().enumerate() {
        let a = iv.t0_num;
        let b = iv.t1_num;
        if a != cur_t || a >= b || b > qt {
            return Err(format!("rot interval {iv_idx}: bad span [{a}, {b}]"));
        }
        cur_t = b;

        let m = a + b;
        let d = 2 * qt;
        let c = d * d - m * m;
        let s = 2 * m * d;
        let cap_d = d * d + m * m;

        // Exact integer center bound B >= H - min(h(a), h(b)):
        // 2 * (H - B) * (qT^2 + t^2) <= U * (qT^2 + 2*qT*t - t^2)
        let h_ep = |t: i64| -> i64 {
            let num = (u as i128) * ((qt as i128) * (qt as i128) + 2 * (qt as i128) * (t as i128) - (t as i128) * (t as i128));
            let den = 2 * ((qt as i128) * (qt as i128) + (t as i128) * (t as i128));
            (num / den) as i64
        };
        let min_h = h_ep(a).min(h_ep(b));
        let bound = h - min_h;

        // Check center bound inequality exactly (matching Lean checkRotCenterBound).
        for t in [a, b] {
            let lhs = BigInt::from(2) * BigInt::from(h - bound) * (BigInt::from(qt) * BigInt::from(qt) + BigInt::from(t) * BigInt::from(t));
            let rhs = BigInt::from(u) * (BigInt::from(qt) * BigInt::from(qt) + BigInt::from(2) * BigInt::from(qt) * BigInt::from(t) - BigInt::from(t) * BigInt::from(t));
            if lhs > rhs {
                return Err(format!("rot interval {iv_idx}: center bound failed at t={t}"));
            }
        }

        // Exact scaled effective radius r_scaled = floor(own_rad * D * (pDen^2 + pNum^2) / (pDen^2 + 2*pNum*pDen - pNum^2))
        let p_num = BigInt::from(b - a) * BigInt::from(qt);
        let p_den = BigInt::from(2) * BigInt::from(qt) * BigInt::from(qt) + BigInt::from(a) * BigInt::from(a + b);
        if BigInt::from(5) * &p_num > BigInt::from(2) * &p_den {
            return Err(format!("rot interval {iv_idx}: tau_max > 2/5"));
        }
        let s_num = &p_den * &p_den + BigInt::from(2) * &p_num * &p_den - &p_num * &p_num;
        let s_den = &p_den * &p_den + &p_num * &p_num;
        let r_scaled_big = (BigInt::from(own_rad) * BigInt::from(cap_d) * &s_den) / &s_num;
        let r_scaled = r_scaled_big.to_i128().unwrap();
        if BigInt::from(r_scaled) * &s_num > BigInt::from(own_rad) * BigInt::from(cap_d) * &s_den {
            return Err(format!("rot interval {iv_idx}: r_scaled check failed"));
        }

        let rot_marks: Vec<(i128, i128)> = cert
            .marks
            .iter()
            .map(|&[mx, my]| {
                (
                    (c as i128) * (mx as i128) + (s as i128) * (my as i128),
                    -(s as i128) * (mx as i128) + (c as i128) * (my as i128),
                )
            })
            .collect();

        let cap_d_big = BigInt::from(cap_d);
        let c_big = BigInt::from(c);
        let s_big = BigInt::from(s);
        let d2b = &cap_d_big * &cap_d_big * BigInt::from(bound);
        let u_max = ((c + s) as i128) * (bound as i128);

        let mut lean_slices = Vec::with_capacity(iv.slices.len());
        let n_sl = iv.slices.len();
        for (si, sl) in iv.slices.iter().enumerate() {
            let mut u_lo = (sl.u_lo as i128) * (cap_d as i128);
            let mut u_hi = (sl.u_hi as i128) * (cap_d as i128);
            // Clamp outermost endpoints to ensure -u_max and +u_max are covered even after 1-tick bound rounding.
            if si == 0 && u_lo > -u_max {
                u_lo = -u_max;
            }
            if si + 1 == n_sl && u_hi < u_max {
                u_hi = u_max;
            }

            let ul_big = BigInt::from(u_lo);
            let uh_big = BigInt::from(u_hi);

            // vLo <= max((C*uLo - D^2*B)/S, (-D^2*B - S*uHi)/C)
            let v_lo_1 = floor_div_bigint(&(&c_big * &ul_big - &d2b), &s_big);
            let v_lo_2 = floor_div_bigint(&(-&d2b - &s_big * &uh_big), &c_big);
            let v_lo = if v_lo_1 >= v_lo_2 { v_lo_1 } else { v_lo_2 }
                .to_i128()
                .unwrap();

            // vHi >= min((C*uHi + D^2*B)/S, (D^2*B - S*uLo)/C)
            let v_hi_1 = ceil_div_bigint(&(&c_big * &uh_big + &d2b), &s_big);
            let v_hi_2 = ceil_div_bigint(&(&d2b - &s_big * &ul_big), &c_big);
            let v_hi = if v_hi_1 <= v_hi_2 { v_hi_1 } else { v_hi_2 }
                .to_i128()
                .unwrap();

            // Self-verify exact linear inequalities matching Lean `checkRotSlice`:
            let vlo_b = BigInt::from(v_lo);
            let vhi_b = BigInt::from(v_hi);
            let vlo_ok = &s_big * &vlo_b <= &c_big * &ul_big - &d2b
                || &c_big * &vlo_b <= -&d2b - &s_big * &uh_big;
            let vhi_ok = &c_big * &uh_big + &d2b <= &s_big * &vhi_b
                || &d2b - &s_big * &ul_big <= &c_big * &vhi_b;
            if !vlo_ok || !vhi_ok {
                return Err(format!("rot interval {iv_idx} slice {si}: vLo/vHi check failed"));
            }

            // Self-verify mark sweep:
            let mut cur_v = v_lo;
            for &mi in &sl.marks {
                let (uk, vk) = rot_marks[mi];
                if uk - r_scaled > u_lo || u_hi > uk + r_scaled {
                    return Err(format!(
                        "rot interval {iv_idx} slice {si} mark {mi}: u-span check failed"
                    ));
                }
                if vk - r_scaled > cur_v {
                    return Err(format!(
                        "rot interval {iv_idx} slice {si} mark {mi}: v-gap check failed"
                    ));
                }
                cur_v = cur_v.max(vk + r_scaled);
            }
            if cur_v < v_hi {
                return Err(format!(
                    "rot interval {iv_idx} slice {si}: did not reach v_hi"
                ));
            }

            lean_slices.push(LeanRotSlice {
                u_lo,
                u_hi,
                v_lo,
                v_hi,
                marks: sl.marks.clone(),
            });
        }

        // Check u-continuity across slices:
        if lean_slices.is_empty() || lean_slices[0].u_lo > -u_max {
            return Err(format!("rot interval {iv_idx}: first slice > -u_max"));
        }
        let mut cur_u = lean_slices[0].u_lo;
        for (si, sl) in lean_slices.iter().enumerate() {
            if sl.u_lo > cur_u || sl.u_lo > sl.u_hi {
                return Err(format!("rot interval {iv_idx} slice {si}: u continuity failed"));
            }
            cur_u = cur_u.max(sl.u_hi);
        }
        if cur_u < u_max {
            return Err(format!("rot interval {iv_idx}: last slice < +u_max"));
        }

        out.push(LeanRotInterval {
            t_lo: a as usize,
            t_hi: b as usize,
            bound,
            r_scaled,
            slices: lean_slices,
        });
    }

    if cur_t != qt {
        return Err(format!("rot intervals ended at {cur_t} != {qt}"));
    }
    Ok(out)
}

// ============================================================================
// Part 2: Exact Rust mirror of MarkCover.lean SymPerm & evalStream
// ============================================================================

fn d4_to_lean_flags(d4_id: u8) -> Result<(bool, bool, bool), String> {
    match d4_id {
        0 => Ok((false, false, false)), // id: (x, y)
        1 => Ok((true, true, false)),   // r90: (-y, x)
        2 => Ok((false, true, true)),   // r180: (-x, -y)
        3 => Ok((true, false, true)),   // r270: (y, -x)
        4 => Ok((false, true, false)),  // fx: (-x, y)
        5 => Ok((false, false, true)),  // fy: (x, -y)
        6 => Ok((true, false, false)),  // swap: (y, x)
        7 => Ok((true, true, true)),    // aswap: (-y, -x)
        _ => Err(format!("invalid d4_id {d4_id}")),
    }
}

fn gen_eval_stream(
    steps: usize,
    prefix_mask: u64,
    lo: usize,
    rem: usize,
    trans_masks: &[u64],
    out: &mut Vec<usize>,
) -> Result<(), String> {
    if rem == 0 {
        let w = trans_masks
            .iter()
            .position(|&m| (prefix_mask & m) == 0)
            .ok_or_else(|| format!("no core covers prefix_mask={prefix_mask:#x}"))?;
        out.push(w + 1);
        return Ok(());
    }
    if steps < rem {
        return Ok(());
    }
    if let Some(w) = trans_masks
        .iter()
        .position(|&m| (prefix_mask & m) == 0 && (m >> lo) == 0)
    {
        out.push(w + 1);
        return Ok(());
    }
    out.push(0);
    gen_eval_stream(
        steps - 1,
        prefix_mask | (1u64 << lo),
        lo + 1,
        rem - 1,
        trans_masks,
        out,
    )?;
    gen_eval_stream(steps - 1, prefix_mask, lo + 1, rem, trans_masks, out)?;
    Ok(())
}

fn verify_eval_stream(
    steps: usize,
    prefix_mask: u64,
    lo: usize,
    rem: usize,
    trans_masks: &[u64],
    stream: &[usize],
) -> Option<usize> {
    if rem == 0 {
        let tok = *stream.first()?;
        if tok == 0 {
            return None;
        }
        let m = *trans_masks.get(tok - 1)?;
        if (prefix_mask & m) == 0 {
            Some(1)
        } else {
            None
        }
    } else if steps < rem {
        Some(0)
    } else {
        let tok = *stream.first()?;
        if tok == 0 {
            let used1 = verify_eval_stream(
                steps - 1,
                prefix_mask | (1u64 << lo),
                lo + 1,
                rem - 1,
                trans_masks,
                &stream[1..],
            )?;
            let used2 = verify_eval_stream(
                steps - 1,
                prefix_mask,
                lo + 1,
                rem,
                trans_masks,
                &stream[1 + used1..],
            )?;
            Some(1 + used1 + used2)
        } else {
            let m = *trans_masks.get(tok - 1)?;
            if (prefix_mask & m) == 0 && (m >> lo) == 0 {
                Some(1)
            } else {
                None
            }
        }
    }
}

fn build_subset_chunks(
    num_marks: usize,
    k_holes: usize,
    core_masks: &[u64],
    syms: &[LeanSymPerm],
    chunk_width: usize,
) -> Result<Vec<LeanSubsetChunk>, String> {
    let mut trans_masks = Vec::with_capacity(syms.len() * core_masks.len());
    for sp in syms {
        for &cm in core_masks {
            trans_masks.push(permute_mask(cm, &sp.perm));
        }
    }

    let mut chunks = Vec::new();
    let mut lo = 0usize;
    while lo < num_marks {
        let hi = (lo + chunk_width).min(num_marks);
        let mut stream = Vec::new();
        for cur in lo..hi {
            gen_eval_stream(
                num_marks - (cur + 1),
                1u64 << cur,
                cur + 1,
                k_holes - 1,
                &trans_masks,
                &mut stream,
            )?;
        }
        let mut pos = 0usize;
        for cur in lo..hi {
            let used = verify_eval_stream(
                num_marks - (cur + 1),
                1u64 << cur,
                cur + 1,
                k_holes - 1,
                &trans_masks,
                &stream[pos..],
            )
            .ok_or_else(|| format!("subset chunk [{lo}, {hi}) failed self-verification at cur={cur}"))?;
            pos += used;
        }
        if pos != stream.len() {
            return Err(format!("subset chunk [{lo}, {hi}) had trailing tokens"));
        }
        chunks.push(LeanSubsetChunk { lo, hi, stream });
        lo = hi;
    }
    Ok(chunks)
}

/// Build and self-verify the Lean 4 Part 1 & Part 2 witness export from a verified certificate.
pub fn build_lean_export(cert: &Certificate) -> Result<LeanExport, String> {
    verify_part1(
        &cert.marks,
        cert.unit,
        cert.half_board,
        cert.own_radius,
        &cert.part1,
    )?;

    let num_marks = cert.marks.len();
    let k_holes = num_marks - cert.n;

    let rot_intervals = build_and_verify_rot_intervals(cert)?;

    let cores: Vec<LeanCore> = cert
        .part3
        .cores
        .iter()
        .enumerate()
        .map(|(idx, c)| LeanCore {
            id: idx,
            mask: indices_to_mask(&c.marks),
            marks: c.marks.clone(),
        })
        .collect();

    let lean_syms: Vec<LeanSymPerm> = cert
        .part2
        .symmetries
        .iter()
        .map(|s| {
            let (swap, flip_x, flip_y) = d4_to_lean_flags(s.d4_id)?;
            Ok(LeanSymPerm {
                name: s.name.clone(),
                swap,
                flip_x,
                flip_y,
                perm: s.perm.clone(),
            })
        })
        .collect::<Result<Vec<_>, String>>()?;

    let core_masks: Vec<u64> = cores.iter().map(|c| c.mask).collect();
    let subset_chunks = build_subset_chunks(num_marks, k_holes, &core_masks, &lean_syms, 2)?;

    let mut core_sym_imgs: Vec<(usize, usize, u64)> =
        Vec::with_capacity(cores.len() * cert.part2.symmetries.len());
    for core in &cores {
        for (sym_idx, sym) in cert.part2.symmetries.iter().enumerate() {
            let img = permute_mask(core.mask, &sym.perm);
            core_sym_imgs.push((core.id, sym_idx, img));
        }
    }

    let mut witness_stream: Vec<[usize; 2]> = Vec::with_capacity(cert.part2.num_subsets);
    let mut cur = Vec::with_capacity(k_holes);

    fn dfs(
        start: usize,
        num_marks: usize,
        rem: usize,
        cur: &mut Vec<usize>,
        core_sym_imgs: &[(usize, usize, u64)],
        witness_stream: &mut Vec<[usize; 2]>,
    ) -> Result<(), String> {
        if rem == 0 {
            let mut u_mask = 0u64;
            for &i in cur.iter() {
                u_mask |= 1u64 << i;
            }
            if let Some(&(cid, sid, _)) =
                core_sym_imgs.iter().find(|&&(_, _, img)| (img & u_mask) == 0)
            {
                witness_stream.push([cid, sid]);
                return Ok(());
            }
            return Err(format!(
                "export-lean: uncovered hole subset {:?} has no covering core!",
                cur
            ));
        }
        if start + rem > num_marks {
            return Ok(());
        }
        for i in start..=(num_marks - rem) {
            cur.push(i);
            dfs(i + 1, num_marks, rem - 1, cur, core_sym_imgs, witness_stream)?;
            cur.pop();
        }
        Ok(())
    }

    dfs(
        0,
        num_marks,
        k_holes,
        &mut cur,
        &core_sym_imgs,
        &mut witness_stream,
    )?;

    if witness_stream.len() != cert.part2.num_subsets {
        return Err(format!(
            "witness stream length {} != num_subsets {}",
            witness_stream.len(),
            cert.part2.num_subsets
        ));
    }

    Ok(LeanExport {
        n: cert.n,
        num_marks,
        unit: cert.unit,
        half_board: cert.half_board,
        own_radius: cert.own_radius,
        marks: cert.marks.clone(),
        qt: cert.part1.qt,
        intervals: cert.part1.intervals.clone(),
        rot_intervals,
        symmetries: cert.part2.symmetries.clone(),
        lean_syms,
        cores,
        num_subsets: cert.part2.num_subsets,
        num_orbits: cert.part2.num_orbits,
        witness_stream,
        subset_chunks,
    })
}

fn fmt_i128_lean(v: i128) -> String {
    if v < 0 {
        format!("({v})")
    } else {
        format!("{v}")
    }
}

/// Emit a complete, zero-`sorry`, zero-`native_decide` Lean 4 case module
/// (`Squares/Cases/N42.lean`) verifying Part 1 (exact rotated-frame `(u, v)` strip cover
/// over all `theta in [0, pi/2]`) and Part 2 (`V4` symmetries + all 14,190 3-subsets)
/// in Lean's kernel via `by decide`, and proving `no_packing_n42_of_cores`.
pub fn emit_lean_n42_module(export: &LeanExport) -> String {
    let mut out = String::with_capacity(4 * 1024 * 1024);
    let k_holes = export.num_marks - export.n;

    let _ = writeln!(out, "import Squares.Lower.MarkCover\n");
    let _ = writeln!(out, "/-!");
    let _ = writeln!(out, "# Lower-Bound Mark-Cover Reduction for `n = {}` (`s({}) ≥ 6.90`)", export.n, export.n);
    let _ = writeln!(out);
    let _ = writeln!(out, "Kernel-verified Part 1 (exact rotated-frame `(u, v)` strip-sweep over the entire");
    let _ = writeln!(out, "Weierstrass half-angle domain `t = sin θ / (1 + cos θ) ∈ [0, 1]`, covering all `θ ∈ [0, π/2]`");
    let _ = writeln!(out, "in `{}` intervals and `{}` slices) and Part 2 (`V₄` symmetry bijections and exhaustive", export.rot_intervals.len(), export.rot_intervals.iter().map(|i| i.slices.len()).sum::<usize>());
    let _ = writeln!(out, "`{k_holes}`-subset subsumption over all `{}` uncovered-mark triples by `{}` canonical", export.num_subsets, export.cores.len());
    let _ = writeln!(out, "C4-Voronoi cores).");
    let _ = writeln!(out);
    let _ = writeln!(out, "Every computational step is verified in Lean's kernel via `by decide` (zero `sorry`,");
    let _ = writeln!(out, "zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).");
    let _ = writeln!(out, "-/\n");
    let _ = writeln!(out, "namespace Squares.Cases.N{}\n", export.n);
    let _ = writeln!(out, "open Squares Squares.Lower\n");
    let _ = writeln!(out, "set_option maxRecDepth 200000");
    let _ = writeln!(out, "set_option maxHeartbeats 8000000\n");

    let _ = writeln!(out, "def H : Nat := {}", export.half_board);
    let _ = writeln!(out, "def U : Nat := {}", export.unit);
    let _ = writeln!(out, "def ownRad : Nat := {}", export.own_radius);
    let _ = writeln!(out, "def qT : Nat := {}\n", export.qt);

    // Marks
    let _ = writeln!(out, "def n{}Marks : List (Int × Int) := [", export.n);
    for (i, &[x, y]) in export.marks.iter().enumerate() {
        let comma = if i + 1 < export.marks.len() { "," } else { "" };
        let _ = writeln!(out, "  ({}, {}){comma}", fmt_i128_lean(x as i128), fmt_i128_lean(y as i128));
    }
    let _ = writeln!(out, "]\n");

    // Symmetries
    let _ = writeln!(out, "def n{}Syms : List SymPerm := [", export.n);
    for (i, s) in export.lean_syms.iter().enumerate() {
        let comma = if i + 1 < export.lean_syms.len() { "," } else { "" };
        let perm_s: Vec<String> = s.perm.iter().map(|v| v.to_string()).collect();
        let _ = writeln!(
            out,
            "  ⟨{}, {}, {}, [{}]⟩{comma}",
            s.swap,
            s.flip_x,
            s.flip_y,
            perm_s.join(", ")
        );
    }
    let _ = writeln!(out, "]\n");

    // Cores (chunked into <= 400-element blocks to keep parser/elaborator recursion shallow)
    let core_blocks: Vec<&[LeanCore]> = export.cores.chunks(400).collect();
    for (bi, blk) in core_blocks.iter().enumerate() {
        let _ = writeln!(out, "private def n{}CoresBlock{bi} : List Nat := [", export.n);
        for (ri, row) in blk.chunks(8).enumerate() {
            let vals: Vec<String> = row.iter().map(|c| c.mask.to_string()).collect();
            let comma = if (ri + 1) * 8 < blk.len() { "," } else { "" };
            let _ = writeln!(out, "  {}{comma}", vals.join(", "));
        }
        let _ = writeln!(out, "]\n");
    }
    let block_names: Vec<String> = (0..core_blocks.len())
        .map(|bi| format!("n{}CoresBlock{bi}", export.n))
        .collect();
    let _ = writeln!(
        out,
        "def n{}Cores : List Nat :=\n  {}\n",
        export.n,
        block_names.join(" ++ ")
    );

    // Emit the self-contained rotated-frame (u, v) checker and soundness proofs
    out.push_str(LEAN_ROT_PART1_THEORY);

    // Emit Part 1 intervals in balanced chunks (~10 intervals / ~320 slices per chunk for fast `by decide`)
    let chunk_size = 10usize;
    let mut chunk_bounds: Vec<(usize, usize)> = Vec::new();
    for (ci, ch) in export.rot_intervals.chunks(chunk_size).enumerate() {
        let lo = ch.first().unwrap().t_lo;
        let hi = ch.last().unwrap().t_hi;
        chunk_bounds.push((lo, hi));
        let _ = writeln!(out, "private def rotChunk{ci} : List RotInterval := [");
        for (ii, iv) in ch.iter().enumerate() {
            let comma_iv = if ii + 1 < ch.len() { "," } else { "" };
            let _ = writeln!(
                out,
                "  ⟨{}, {}, {}, {}, [",
                iv.t_lo,
                iv.t_hi,
                fmt_i128_lean(iv.bound as i128),
                fmt_i128_lean(iv.r_scaled)
            );
            for (si, sl) in iv.slices.iter().enumerate() {
                let comma_sl = if si + 1 < iv.slices.len() { "," } else { "" };
                let ms: Vec<String> = sl.marks.iter().map(|v| v.to_string()).collect();
                let _ = writeln!(
                    out,
                    "    ⟨{}, {}, {}, {}, [{}]⟩{comma_sl}",
                    fmt_i128_lean(sl.u_lo),
                    fmt_i128_lean(sl.u_hi),
                    fmt_i128_lean(sl.v_lo),
                    fmt_i128_lean(sl.v_hi),
                    ms.join(", ")
                );
            }
            let _ = writeln!(out, "  ]⟩{comma_iv}");
        }
        let _ = writeln!(out, "]\n");
        let _ = writeln!(
            out,
            "private lemma rotChunk{ci}_ok : RotRangeCovered H U ownRad qT n{}Marks {lo} {hi} :=\n  checkRotRange_sound (by decide) (by decide) (by decide : checkRotRange H U ownRad qT n{}Marks {lo} {hi} rotChunk{ci} = true)\n",
            export.n, export.n
        );
    }

    let _ = writeln!(
        out,
        "theorem part1_rot_covered : RotRangeCovered H U ownRad qT n{}Marks 0 qT := by",
        export.n
    );
    if chunk_bounds.len() == 1 {
        let _ = writeln!(out, "  exact rotChunk0_ok\n");
    } else {
        let _ = write!(out, "  exact ");
        for ci in 0..(chunk_bounds.len() - 1) {
            let _ = write!(out, "RotRangeCovered.trans rotChunk{ci}_ok (");
        }
        let _ = write!(out, "rotChunk{}_ok", chunk_bounds.len() - 1);
        for _ in 0..(chunk_bounds.len() - 1) {
            let _ = write!(out, ")");
        }
        let _ = writeln!(out, "\n");
    }

    let _ = writeln!(out, "theorem full_cover_n{} :", export.n);
    let _ = writeln!(out, "    ∀ s : UnitSquare, ContainedIn s ((2 * H : ℝ) / (U : ℝ)) →");
    let _ = writeln!(out, "      ∃ k : Fin n{}Marks.length,", export.n);
    let _ = writeln!(out, "        sqLinfDist s (markWorldX H U n{}Marks[k]) (markWorldY H U n{}Marks[k]) ≤", export.n, export.n);
    let _ = writeln!(out, "          (ownRad : ℝ) / (U : ℝ) :=");
    let _ = writeln!(out, "  part1_rot_covered.full_cover (by decide)\n");

    // Part 2 symmetries and subset chunks (reusing MarkCover.lean directly!)
    let _ = writeln!(out, "/-! ## Part 2: `V₄` symmetries and exhaustive `{k_holes}`-subset subsumption -/\n");
    let _ = writeln!(
        out,
        "private lemma syms_all_ok : n{}Syms.all (checkSymPerm n{}Marks) = true := by decide\n",
        export.n, export.n
    );
    let _ = writeln!(
        out,
        "theorem part2_syms_ok : ∀ sp ∈ n{}Syms, checkSymPerm n{}Marks sp = true :=\n  List.all_eq_true.mp syms_all_ok\n",
        export.n, export.n
    );

    for (ci, ch) in export.subset_chunks.iter().enumerate() {
        let _ = writeln!(out, "private def subStream{ci} : List Nat := [");
        for (ri, row) in ch.stream.chunks(24).enumerate() {
            let vals: Vec<String> = row.iter().map(|v| v.to_string()).collect();
            let comma = if (ri + 1) * 24 < ch.stream.len() { "," } else { "" };
            let _ = writeln!(out, "  {}{comma}", vals.join(", "));
        }
        let _ = writeln!(out, "]\n");
        let _ = writeln!(
            out,
            "private lemma subChunk{ci}_ok : SubsetsCovered {} {k_holes} n{}Cores n{}Syms {} {} :=\n  checkSubsetsRange_sound (by decide : checkSubsetsRange {} {k_holes} {} {} n{}Cores n{}Syms subStream{ci} = true)\n",
            export.num_marks,
            export.n,
            export.n,
            ch.lo,
            ch.hi,
            export.num_marks,
            ch.lo,
            ch.hi,
            export.n,
            export.n
        );
    }

    let _ = writeln!(
        out,
        "theorem part2_subsets_covered : SubsetsCovered {} {k_holes} n{}Cores n{}Syms 0 {} := by",
        export.num_marks, export.n, export.n, export.num_marks
    );
    if export.subset_chunks.len() == 1 {
        let _ = writeln!(out, "  exact subChunk0_ok\n");
    } else {
        let _ = write!(out, "  exact ");
        for ci in 0..(export.subset_chunks.len() - 1) {
            let _ = write!(out, "SubsetsCovered.trans subChunk{ci}_ok (");
        }
        let _ = write!(out, "subChunk{}_ok", export.subset_chunks.len() - 1);
        for _ in 0..(export.subset_chunks.len() - 1) {
            let _ = write!(out, ")");
        }
        let _ = writeln!(out, "\n");
    }

    // Master theorem for n = 42, L = 69 / 10
    let _ = writeln!(out, "/-! ## Master Reduction Theorem for `n = {}`, `L = 69 / 10` -/\n", export.n);
    let _ = writeln!(out, "/-- **Kernel-verified Part 1 & Part 2 reduction for `n = {}`, `L = 69 / 10`**:", export.n);
    let _ = writeln!(out, "if none of the `{}` canonical C4-Voronoi cores in `n{}Cores` admits a valid core packing", export.cores.len(), export.n);
    let _ = writeln!(out, "inside `[0, 69/10]²`, then `NoPacking {} (69 / 10)` holds. -/", export.n);
    let _ = writeln!(out, "theorem no_packing_n{}_of_cores", export.n);
    let _ = writeln!(out, "    (hcores : ∀ coreMask ∈ n{}Cores, ¬ ValidCorePackingC4 H U ownRad n{}Marks coreMask) :", export.n, export.n);
    let _ = writeln!(out, "    NoPacking {} (69 / 10 : ℝ) := by", export.n);
    let _ = writeln!(out, "  have hL : ((2 * H : ℝ) / (U : ℝ)) = (69 / 10 : ℝ) := by");
    let _ = writeln!(out, "    norm_num [H, U]");
    let _ = writeln!(out, "  rw [← hL]");
    let _ = writeln!(out, "  intro hpack");
    let _ = writeln!(out, "  obtain ⟨f, hcont, hdisj⟩ := hpack");
    let _ = writeln!(out, "  let L : ℝ := (2 * H : ℝ) / (U : ℝ)");
    let _ = writeln!(out, "  have hex_owner : ∀ i : Fin {}, ∃ k : Fin n{}Marks.length,", export.n, export.n);
    let _ = writeln!(out, "      sqLinfDist (f i) (markWorldX H U n{}Marks[k]) (markWorldY H U n{}Marks[k]) ≤", export.n, export.n);
    let _ = writeln!(out, "        (ownRad : ℝ) / (U : ℝ) ∧");
    let _ = writeln!(out, "      ∀ j : Fin n{}Marks.length,", export.n);
    let _ = writeln!(out, "        sqLinfDist (f i) (markWorldX H U n{}Marks[k]) (markWorldY H U n{}Marks[k]) ≤", export.n, export.n);
    let _ = writeln!(out, "        sqLinfDist (f i) (markWorldX H U n{}Marks[j]) (markWorldY H U n{}Marks[j]) := by", export.n, export.n);
    let _ = writeln!(out, "    intro i");
    let _ = writeln!(out, "    obtain ⟨k0, hk0⟩ := full_cover_n{} (f i) (hcont i)", export.n);
    let _ = writeln!(out, "    have hne : (Finset.univ : Finset (Fin n{}Marks.length)).Nonempty := ⟨k0, Finset.mem_univ k0⟩", export.n);
    let _ = writeln!(out, "    obtain ⟨kmin, _, hkmin⟩ := Finset.exists_min_image Finset.univ");
    let _ = writeln!(out, "      (fun j : Fin n{}Marks.length =>", export.n);
    let _ = writeln!(out, "        sqLinfDist (f i) (markWorldX H U n{}Marks[j]) (markWorldY H U n{}Marks[j])) hne", export.n, export.n);
    let _ = writeln!(out, "    exact ⟨kmin, le_trans (hkmin k0 (Finset.mem_univ k0)) hk0, fun j => hkmin j (Finset.mem_univ j)⟩");
    let _ = writeln!(out, "  choose owner hown_rad hown_min using hex_owner");
    let _ = writeln!(out, "  have hrad_lt : (ownRad : ℝ) / (U : ℝ) < 1 / 2 := by norm_num [ownRad, U]");
    let _ = writeln!(out, "  have howner_inj : Function.Injective owner := by");
    let _ = writeln!(out, "    intro i j hij");
    let _ = writeln!(out, "    by_contra hne");
    let _ = writeln!(out, "    have hpi : (markWorldX H U n{}Marks[owner i], markWorldY H U n{}Marks[owner i]) ∈ openSquare (f i) :=", export.n, export.n);
    let _ = writeln!(out, "      mem_openSquare_of_linfDist_lt (lt_of_le_of_lt (hown_rad i) hrad_lt)");
    let _ = writeln!(out, "    have hpj : (markWorldX H U n{}Marks[owner i], markWorldY H U n{}Marks[owner i]) ∈ openSquare (f j) := by", export.n, export.n);
    let _ = writeln!(out, "      have hmk : n{}Marks[owner i] = n{}Marks[owner j] :=", export.n, export.n);
    let _ = writeln!(out, "        congrArg (fun k : Fin n{}Marks.length => n{}Marks[k]) hij", export.n, export.n);
    let _ = writeln!(out, "      rw [hmk]");
    let _ = writeln!(out, "      exact mem_openSquare_of_linfDist_lt (lt_of_le_of_lt (hown_rad j) hrad_lt)");
    let _ = writeln!(out, "    exact Set.disjoint_left.mp (hdisj i j hne) hpi hpj");
    let _ = writeln!(out, "  let owned : Finset (Fin n{}Marks.length) := Finset.univ.image owner", export.n);
    let _ = writeln!(out, "  let uncov : Finset (Fin n{}Marks.length) := Finset.univ \\ owned", export.n);
    let _ = writeln!(out, "  have howned_card : owned.card = {} := by", export.n);
    let _ = writeln!(out, "    rw [Finset.card_image_of_injective _ howner_inj, Finset.card_fin]");
    let _ = writeln!(out, "  have huncov_card : uncov.card = {k_holes} := by");
    let _ = writeln!(out, "    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, howned_card]");
    let _ = writeln!(out, "    decide");
    let _ = writeln!(out, "  have hlen45 : n{}Marks.length = {} := by decide", export.n, export.num_marks);
    let _ = writeln!(out, "  have hsub' : SubsetsCovered n{}Marks.length {k_holes} n{}Cores n{}Syms 0 n{}Marks.length := by", export.n, export.n, export.n, export.n);
    let _ = writeln!(out, "    rw [hlen45]; exact part2_subsets_covered");
    let _ = writeln!(out, "  obtain ⟨sp, hsp_mem, coreMask, hcore_mem, hdisj_core⟩ :=");
    let _ = writeln!(out, "    hsub' uncov huncov_card (fun h => ⟨Nat.zero_le _, (uncov.min' h).isLt⟩)");
    let _ = writeln!(out, "  obtain ⟨σ, hσ_perm, hσ_marks⟩ := checkSymPerm_sound (part2_syms_ok sp hsp_mem)");
    let _ = writeln!(out, "  have howned_core : ∀ i : {{i : Fin n{}Marks.length // Nat.testBit coreMask i.val = true}},", export.n);
    let _ = writeln!(out, "      ∃ idx : Fin {}, owner idx = σ i.1 := by", export.n);
    let _ = writeln!(out, "    intro i");
    let _ = writeln!(out, "    have hbit_trans : Nat.testBit (applyPermToMask sp.perm coreMask) (σ i.1).val = true :=");
    let _ = writeln!(out, "      testBit_applyPermToMask (hσ_perm i.1) i.2");
    let _ = writeln!(out, "    have hnot_uncov : σ i.1 ∉ uncov := hdisj_core (σ i.1) hbit_trans");
    let _ = writeln!(out, "    have hmem_owned : σ i.1 ∈ owned := by");
    let _ = writeln!(out, "      by_contra hnot");
    let _ = writeln!(out, "      exact hnot_uncov (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)");
    let _ = writeln!(out, "    obtain ⟨idx, _, hidx⟩ := Finset.mem_image.mp hmem_owned");
    let _ = writeln!(out, "    exact ⟨idx, hidx⟩");
    let _ = writeln!(out, "  choose sqIdx hsqIdx using howned_core");
    let _ = writeln!(out, "  apply hcores coreMask hcore_mem");
    let _ = writeln!(out, "  refine ⟨fun i => sp.applySquareInv L (f (sqIdx i)), ?_, ?_, ?_, ?_⟩");
    let _ = writeln!(out, "  · intro i; exact sp.applySquareInv_containedIn L (hcont (sqIdx i))");
    let _ = writeln!(out, "  · intro i j hij");
    let _ = writeln!(out, "    have hidx_ne : sqIdx i ≠ sqIdx j := by");
    let _ = writeln!(out, "      intro heq");
    let _ = writeln!(out, "      have hσ_eq : σ i.1 = σ j.1 := by rw [← hsqIdx i, ← hsqIdx j, heq]");
    let _ = writeln!(out, "      exact hij (Subtype.ext (σ.injective hσ_eq))");
    let _ = writeln!(out, "    exact sp.applySquareInv_interiorDisjoint L (hdisj _ _ hidx_ne)");
    let _ = writeln!(out, "  · intro i");
    let _ = writeln!(out, "    have hpt := sp.applyPoint_markWorld H U n{}Marks[i.1]", export.n);
    let _ = writeln!(out, "    have hdist : sqLinfDist (sp.applySquareInv L (f (sqIdx i)))");
    let _ = writeln!(out, "        (markWorldX H U n{}Marks[i.1]) (markWorldY H U n{}Marks[i.1]) =", export.n, export.n);
    let _ = writeln!(out, "        sqLinfDist (f (sqIdx i))");
    let _ = writeln!(out, "        (markWorldX H U n{}Marks[σ i.1]) (markWorldY H U n{}Marks[σ i.1]) := by", export.n, export.n);
    let _ = writeln!(out, "      rw [sp.sqLinfDist_applySquareInv L (f (sqIdx i))");
    let _ = writeln!(out, "        (markWorldX H U n{}Marks[i.1], markWorldY H U n{}Marks[i.1])]", export.n, export.n);
    let _ = writeln!(out, "      dsimp only [L]; rw [hpt, ← hσ_marks i.1]");
    let _ = writeln!(out, "    have hmk : n{}Marks[σ i.1] = n{}Marks[owner (sqIdx i)] :=", export.n, export.n);
    let _ = writeln!(out, "      congrArg (fun k : Fin n{}Marks.length => n{}Marks[k]) (hsqIdx i).symm", export.n, export.n);
    let _ = writeln!(out, "    rw [hdist, hmk]; exact hown_rad (sqIdx i)");
    let _ = writeln!(out, "  · intro i j");
    let _ = writeln!(out, "    have hpti := sp.applyPoint_markWorld H U n{}Marks[i.1]", export.n);
    let _ = writeln!(out, "    have hptj := sp.applyPoint_markWorld H U n{}Marks[j]", export.n);
    let _ = writeln!(out, "    have hdist_i : sqLinfDist (sp.applySquareInv L (f (sqIdx i)))");
    let _ = writeln!(out, "        (markWorldX H U n{}Marks[i.1]) (markWorldY H U n{}Marks[i.1]) =", export.n, export.n);
    let _ = writeln!(out, "        sqLinfDist (f (sqIdx i))");
    let _ = writeln!(out, "        (markWorldX H U n{}Marks[σ i.1]) (markWorldY H U n{}Marks[σ i.1]) := by", export.n, export.n);
    let _ = writeln!(out, "      rw [sp.sqLinfDist_applySquareInv L (f (sqIdx i))");
    let _ = writeln!(out, "        (markWorldX H U n{}Marks[i.1], markWorldY H U n{}Marks[i.1])]", export.n, export.n);
    let _ = writeln!(out, "      dsimp only [L]; rw [hpti, ← hσ_marks i.1]");
    let _ = writeln!(out, "    have hdist_j : sqLinfDist (sp.applySquareInv L (f (sqIdx i)))");
    let _ = writeln!(out, "        (markWorldX H U n{}Marks[j]) (markWorldY H U n{}Marks[j]) =", export.n, export.n);
    let _ = writeln!(out, "        sqLinfDist (f (sqIdx i))");
    let _ = writeln!(out, "        (markWorldX H U n{}Marks[σ j]) (markWorldY H U n{}Marks[σ j]) := by", export.n, export.n);
    let _ = writeln!(out, "      rw [sp.sqLinfDist_applySquareInv L (f (sqIdx i))");
    let _ = writeln!(out, "        (markWorldX H U n{}Marks[j], markWorldY H U n{}Marks[j])]", export.n, export.n);
    let _ = writeln!(out, "      dsimp only [L]; rw [hptj, ← hσ_marks j]");
    let _ = writeln!(out, "    have hmk : n{}Marks[σ i.1] = n{}Marks[owner (sqIdx i)] :=", export.n, export.n);
    let _ = writeln!(out, "      congrArg (fun k : Fin n{}Marks.length => n{}Marks[k]) (hsqIdx i).symm", export.n, export.n);
    let _ = writeln!(out, "    rw [hdist_i, hdist_j, hmk]; exact hown_min (sqIdx i) (σ j)\n");
    let _ = writeln!(out, "end Squares.Cases.N{}", export.n);

    out
}

const LEAN_ROT_PART1_THEORY: &str = r#"/-! ## Part 1: Exact Rotated-Frame `(u, v)` Half-Angle Strip-Sweep Verifier -/

/-- One rotated-frame `u`-slice `[uLo, uHi]` (in scaled `D = (2 qT)² + (tLo + tHi)²` units)
covering `v ∈ [vLo, vHi]` by the listed mark indices. -/
structure RotSlice where
  uLo : Int
  uHi : Int
  vLo : Int
  vHi : Int
  marks : List Nat
  deriving DecidableEq, Repr

/-- One Weierstrass half-angle interval `[tLo / qT, tHi / qT]` with integer center bound `bound`
and scaled effective radius `rScaled` (in `D` units). -/
structure RotInterval where
  tLo : Nat
  tHi : Nat
  bound : Int
  rScaled : Int
  slices : List RotSlice
  deriving DecidableEq, Repr

private def checkRotMarksCont (rmTree : BinTree (Int × Int)) (uLo uHi rD curV vHi : Int) :
    List Nat → Bool
  | [] => decide (vHi ≤ curV)
  | mi :: rest =>
    match rmTree.get? mi with
    | some (uk, vk) =>
      decide (uk - rD ≤ uLo) &&
      decide (uHi ≤ uk + rD) &&
      decide (vk - rD ≤ curV) &&
      checkRotMarksCont rmTree uLo uHi rD (max curV (vk + rD)) vHi rest
    | none => false

private def checkRotMarks (rmTree : BinTree (Int × Int)) (uLo uHi rD vLo vHi : Int) :
    List Nat → Bool
  | [] => false
  | mi :: rest =>
    match rmTree.get? mi with
    | some (uk, vk) =>
      decide (uk - rD ≤ uLo) &&
      decide (uHi ≤ uk + rD) &&
      decide (vk - rD ≤ vLo) &&
      checkRotMarksCont rmTree uLo uHi rD (vk + rD) vHi rest
    | none => false

private def checkRotSlicesCont (rmTree : BinTree (Int × Int)) (C S D2B rD curU uMax : Int) :
    List RotSlice → Bool
  | [] => decide (uMax ≤ curU)
  | sl :: rest =>
    decide (sl.uLo ≤ curU) &&
    decide (sl.uLo ≤ sl.uHi) &&
    (decide (S * sl.vLo ≤ C * sl.uLo - D2B) || decide (C * sl.vLo ≤ -D2B - S * sl.uHi)) &&
    (decide (C * sl.uHi + D2B ≤ S * sl.vHi) || decide (D2B - S * sl.uLo ≤ C * sl.vHi)) &&
    checkRotMarks rmTree sl.uLo sl.uHi rD sl.vLo sl.vHi sl.marks &&
    checkRotSlicesCont rmTree C S D2B rD (max curU sl.uHi) uMax rest

private def checkRotSlices (rmTree : BinTree (Int × Int)) (C S D2B rD uMax : Int) :
    List RotSlice → Bool
  | [] => false
  | sl :: rest =>
    decide (sl.uLo ≤ -uMax) &&
    decide (sl.uLo ≤ sl.uHi) &&
    (decide (S * sl.vLo ≤ C * sl.uLo - D2B) || decide (C * sl.vLo ≤ -D2B - S * sl.uHi)) &&
    (decide (C * sl.uHi + D2B ≤ S * sl.vHi) || decide (D2B - S * sl.uLo ≤ C * sl.vHi)) &&
    checkRotMarks rmTree sl.uLo sl.uHi rD sl.vLo sl.vHi sl.marks &&
    checkRotSlicesCont rmTree C S D2B rD sl.uHi uMax rest

private def checkRotOneInterval (H U ownRad qT : Nat) (marks : List (Int × Int))
    (iv : RotInterval) : Bool :=
  let a : Int := iv.tLo
  let b : Int := iv.tHi
  let q : Int := qT
  let m : Int := a + b
  let d : Int := 2 * q
  let C : Int := d * d - m * m
  let S : Int := 2 * m * d
  let D : Int := d * d + m * m
  let pNum : Int := (b - a) * q
  let pDen : Int := 2 * q * q + a * m
  let sNum : Int := pDen * pDen + 2 * pNum * pDen - pNum * pNum
  let sDen : Int := pDen * pDen + pNum * pNum
  let B : Int := iv.bound
  let hb : Int := (H : Int) - B
  let uI : Int := U
  let rI : Int := ownRad
  let rotMarks := marks.map (fun p => (C * p.1 + S * p.2, -S * p.1 + C * p.2))
  let rmTree := BinTree.ofList rotMarks
  decide (iv.tLo < iv.tHi) &&
  decide (iv.tHi ≤ qT) &&
  decide (0 < C) &&
  decide (0 < S) &&
  decide (0 ≤ iv.rScaled) &&
  decide (5 * pNum ≤ 2 * pDen) &&
  decide (iv.rScaled * sNum ≤ rI * D * sDen) &&
  decide (2 * hb * (q * q + a * a) ≤ uI * (q * q + 2 * q * a - a * a)) &&
  decide (2 * hb * (q * q + b * b) ≤ uI * (q * q + 2 * q * b - b * b)) &&
  checkRotSlices rmTree C S (D * D * B) iv.rScaled ((C + S) * B) iv.slices

private def checkRotRangeCont (H U ownRad qT : Nat) (marks : List (Int × Int))
    (cur hi : Nat) : List RotInterval → Bool
  | [] => decide (hi ≤ cur)
  | iv :: rest =>
    decide (iv.tLo ≤ cur) &&
    checkRotOneInterval H U ownRad qT marks iv &&
    checkRotRangeCont H U ownRad qT marks (max cur iv.tHi) hi rest

private def checkRotRange (H U ownRad qT : Nat) (marks : List (Int × Int))
    (lo hi : Nat) : List RotInterval → Bool
  | [] => false
  | iv :: rest =>
    decide (iv.tLo ≤ lo) &&
    checkRotOneInterval H U ownRad qT marks iv &&
    checkRotRangeCont H U ownRad qT marks iv.tHi hi rest

/-- Semantic proposition: every unit square contained in `[0, 2H/U]²` with `cos θ ≥ 0`,
`sin θ ≥ 0`, and Weierstrass half-angle parameter `t = sin θ / (1 + cos θ) ∈ [lo / qT, hi / qT]`
lies within rotated `L∞` distance `ownRad / U` of some mark in `marks`. -/
def RotRangeCovered (H U ownRad qT : Nat) (marks : List (Int × Int)) (lo hi : Nat) : Prop :=
  ∀ s : UnitSquare,
    ContainedIn s ((2 * H : ℝ) / (U : ℝ)) →
    0 ≤ s.cos → 0 ≤ s.sin →
    (lo : ℝ) / (qT : ℝ) ≤ s.sin / (1 + s.cos) →
    s.sin / (1 + s.cos) ≤ (hi : ℝ) / (qT : ℝ) →
    ∃ k : Fin marks.length,
      sqLinfDist s (markWorldX H U marks[k]) (markWorldY H U marks[k]) ≤ (ownRad : ℝ) / (U : ℝ)

theorem RotRangeCovered.trans {H U ownRad qT lo mid hi : Nat} {marks : List (Int × Int)}
    (h₁ : RotRangeCovered H U ownRad qT marks lo mid)
    (h₂ : RotRangeCovered H U ownRad qT marks mid hi) :
    RotRangeCovered H U ownRad qT marks lo hi := by
  intro s hcont hc hs hlo hhi
  by_cases hmid : s.sin / (1 + s.cos) ≤ (mid : ℝ) / (qT : ℝ)
  · exact h₁ s hcont hc hs hlo hmid
  · exact h₂ s hcont hc hs (le_of_not_ge hmid) hhi

theorem RotRangeCovered.full_cover {H U ownRad qT : Nat} {marks : List (Int × Int)}
    (hqT : 0 < qT) (hrange : RotRangeCovered H U ownRad qT marks 0 qT) :
    ∀ s : UnitSquare, ContainedIn s ((2 * H : ℝ) / (U : ℝ)) →
      ∃ k : Fin marks.length,
        sqLinfDist s (markWorldX H U marks[k]) (markWorldY H U marks[k]) ≤
          (ownRad : ℝ) / (U : ℝ) := by
  intro s hcont
  obtain ⟨s₁, _, _, hθ0, hθpi, hcl, _, hlinf⟩ := exists_first_quadrant_linf s
  have hs₁_cont : ContainedIn s₁ ((2 * H : ℝ) / (U : ℝ)) := by
    unfold ContainedIn; rw [hcl]; exact hcont
  have hc_nn : 0 ≤ s₁.cos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθpi⟩
  have hs_nn : 0 ≤ s₁.sin := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have h1c_pos : 0 < 1 + s₁.cos := by linarith
  have hs_le1 : s₁.sin ≤ 1 := by
    have hsq := s₁.cos_sq_add_sin_sq
    nlinarith
  have hlo : ((0 : Nat) : ℝ) / (qT : ℝ) ≤ s₁.sin / (1 + s₁.cos) := by
    simp only [Nat.cast_zero, zero_div]
    exact div_nonneg hs_nn (le_of_lt h1c_pos)
  have hhi : s₁.sin / (1 + s₁.cos) ≤ (qT : ℝ) / (qT : ℝ) := by
    rw [div_self (ne_of_gt (Nat.cast_pos.mpr hqT)), div_le_one h1c_pos]
    linarith
  obtain ⟨k, hk⟩ := hrange s₁ hs₁_cont hc_nn hs_nn hlo hhi
  exact ⟨k, by rw [← hlinf]; exact hk⟩

private lemma weierstrass_cos_sin {c s : ℝ} (hc : 0 ≤ c) (hcs : c ^ 2 + s ^ 2 = 1) :
    let t := s / (1 + c)
    c = (1 - t ^ 2) / (1 + t ^ 2) ∧ s = 2 * t / (1 + t ^ 2) := by
  dsimp only
  have h1c : 0 < 1 + c := by linarith
  have h1t : 0 < 1 + (s / (1 + c)) ^ 2 := by positivity
  constructor
  · rw [eq_div_iff (ne_of_gt h1t)]
    have : c * (1 + (s / (1 + c)) ^ 2) - (1 - (s / (1 + c)) ^ 2) =
        ((c ^ 2 + s ^ 2 - 1) * (1 + c)) / (1 + c) ^ 2 := by field_simp; ring
    rw [hcs, sub_self, zero_mul, zero_div] at this
    linarith
  · rw [eq_div_iff (ne_of_gt h1t)]
    have : s * (1 + (s / (1 + c)) ^ 2) - 2 * (s / (1 + c)) =
        (s * (c ^ 2 + s ^ 2 - 1)) / (1 + c) ^ 2 := by field_simp; ring
    rw [hcs, sub_self, mul_zero, zero_div] at this
    linarith

private lemma weierstrass_sum_ge_endpoints {t t0 t1 : ℝ}
    (ht0 : 0 ≤ t0) (h0t : t0 ≤ t) (ht1 : t ≤ t1) (_h1 : t1 ≤ 1) :
    min ((1 + 2 * t0 - t0 ^ 2) / (1 + t0 ^ 2)) ((1 + 2 * t1 - t1 ^ 2) / (1 + t1 ^ 2)) ≤
      (1 + 2 * t - t ^ 2) / (1 + t ^ 2) := by
  have hdt : 0 < 1 + t ^ 2 := by positivity
  have hd0 : 0 < 1 + t0 ^ 2 := by positivity
  have hd1 : 0 < 1 + t1 ^ 2 := by positivity
  by_cases hsign : 0 ≤ 1 - 2 * t - t ^ 2
  · refine le_trans (min_le_left _ _) ?_
    rw [div_le_div_iff₀ hd0 hdt]
    have hid : (1 + 2 * t - t ^ 2) * (1 + t0 ^ 2) - (1 + 2 * t0 - t0 ^ 2) * (1 + t ^ 2) =
        2 * (t - t0) * (1 - t - t0 - t * t0) := by ring
    have hfac : 0 ≤ 1 - t - t0 - t * t0 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h0t) hfac]
  · refine le_trans (min_le_right _ _) ?_
    rw [div_le_div_iff₀ hd1 hdt]
    have hid : (1 + 2 * t - t ^ 2) * (1 + t1 ^ 2) - (1 + 2 * t1 - t1 ^ 2) * (1 + t ^ 2) =
        2 * (t1 - t) * (t + t1 + t * t1 - 1) := by ring
    have hfac : 0 ≤ t + t1 + t * t1 - 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hfac]

private lemma rot_err_bound {t tm tmax : ℝ}
    (ht0 : 0 ≤ t) (htm0 : 0 ≤ tm) (htmax_nn : 0 ≤ tmax) (htmax_le : tmax ≤ 2 / 5)
    (hdiff : |t - tm| ≤ tmax * (1 + t * tm)) :
    let c := (1 - t ^ 2) / (1 + t ^ 2)
    let s := 2 * t / (1 + t ^ 2)
    let cm := (1 - tm ^ 2) / (1 + tm ^ 2)
    let sm := 2 * tm / (1 + tm ^ 2)
    |c * cm + s * sm| + |s * cm - c * sm| ≤ (1 + 2 * tmax - tmax ^ 2) / (1 + tmax ^ 2) := by
  dsimp only
  have h1t : 0 < 1 + t ^ 2 := by positivity
  have h1tm : 0 < 1 + tm ^ 2 := by positivity
  have h1ttm : 0 < 1 + t * tm := by positivity
  set tau : ℝ := (t - tm) / (1 + t * tm)
  have htau_abs : |tau| ≤ tmax := by
    dsimp only [tau]
    rw [abs_div, abs_of_pos h1ttm, div_le_iff₀ h1ttm]
    exact hdiff
  have h1tau : 0 < 1 + tau ^ 2 := by positivity
  have h1tmax : 0 < 1 + tmax ^ 2 := by positivity
  have hcos_eq : (1 - t ^ 2) / (1 + t ^ 2) * ((1 - tm ^ 2) / (1 + tm ^ 2)) +
      2 * t / (1 + t ^ 2) * (2 * tm / (1 + tm ^ 2)) = (1 - tau ^ 2) / (1 + tau ^ 2) := by
    dsimp only [tau]; field_simp; ring
  have hsin_eq : 2 * t / (1 + t ^ 2) * ((1 - tm ^ 2) / (1 + tm ^ 2)) -
      (1 - t ^ 2) / (1 + t ^ 2) * (2 * tm / (1 + tm ^ 2)) = 2 * tau / (1 + tau ^ 2) := by
    dsimp only [tau]; field_simp; ring
  rw [hcos_eq, hsin_eq]
  have htau_sq : tau ^ 2 ≤ tmax ^ 2 := by
    rw [← sq_abs tau]
    nlinarith [abs_nonneg tau]
  have hcos_nn : 0 ≤ (1 - tau ^ 2) / (1 + tau ^ 2) :=
    div_nonneg (by nlinarith) (le_of_lt h1tau)
  rw [abs_of_nonneg hcos_nn, abs_div, abs_of_pos h1tau, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [← add_div, div_le_div_iff₀ h1tau h1tmax]
  have hsqa : |tau| ^ 2 = tau ^ 2 := sq_abs tau
  have hid : (1 + 2 * tmax - tmax ^ 2) * (1 + tau ^ 2) - (1 - tau ^ 2 + 2 * |tau|) * (1 + tmax ^ 2) =
      2 * (tmax - |tau|) * (1 - tmax - |tau| - tmax * |tau|) := by nlinarith [hsqa]
  have hfac : 0 ≤ 1 - tmax - |tau| - tmax * |tau| := by nlinarith [abs_nonneg tau]
  nlinarith [mul_nonneg (sub_nonneg.mpr htau_abs) hfac]

private lemma checkRotMarksCont_sound {marks : List (Int × Int)} {C S rD uLo uHi curV vHi : Int}
    {Upt Vpt : ℝ} {ms : List Nat}
    (hchk : checkRotMarksCont (BinTree.ofList (marks.map (fun p => (C * p.1 + S * p.2, -S * p.1 + C * p.2))))
      uLo uHi rD curV vHi ms = true)
    (huLo : (uLo : ℝ) ≤ Upt) (huHi : Upt ≤ (uHi : ℝ))
    (hvLo : (curV : ℝ) < Vpt) (hvHi : Vpt ≤ (vHi : ℝ)) :
    ∃ k : Fin marks.length,
      |(C : ℝ) * (marks[k].1 : ℝ) + (S : ℝ) * (marks[k].2 : ℝ) - Upt| ≤ (rD : ℝ) ∧
      |-(S : ℝ) * (marks[k].1 : ℝ) + (C : ℝ) * (marks[k].2 : ℝ) - Vpt| ≤ (rD : ℝ) := by
  induction ms generalizing curV with
  | nil =>
    simp only [checkRotMarksCont, decide_eq_true_eq] at hchk
    exfalso
    have hle : (vHi : ℝ) ≤ (curV : ℝ) := by exact_mod_cast hchk
    linarith
  | cons mi rest ih =>
    simp only [checkRotMarksCont] at hchk
    rw [BinTree.get?_ofList] at hchk
    cases hget : (marks.map (fun p => (C * p.1 + S * p.2, -S * p.1 + C * p.2)))[mi]? with
    | none => rw [hget] at hchk; simp at hchk
    | some uv =>
      rw [hget] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨hu1, hu2⟩, hv1⟩, hrest⟩
      by_cases hV : Vpt ≤ ((uv.2 + rD : Int) : ℝ)
      · have hlt : mi < marks.length := by
          by_contra hge
          have hge' : (marks.map (fun p => (C * p.1 + S * p.2, -S * p.1 + C * p.2))).length ≤ mi := by
            rw [List.length_map]; exact not_lt.mp hge
          rw [List.getElem?_eq_none hge'] at hget
          cases hget
        have huv_eq : uv = (C * marks[mi].1 + S * marks[mi].2, -S * marks[mi].1 + C * marks[mi].2) := by
          have hlen' : mi < (marks.map (fun p => (C * p.1 + S * p.2, -S * p.1 + C * p.2))).length := by
            rw [List.length_map]; exact hlt
          rw [List.getElem?_eq_getElem hlen'] at hget
          have hsome := Option.some.inj hget
          rw [← hsome, List.getElem_map]
        refine ⟨⟨mi, hlt⟩, ?_, ?_⟩
        · change |(C : ℝ) * (marks[mi].1 : ℝ) + (S : ℝ) * (marks[mi].2 : ℝ) - Upt| ≤ (rD : ℝ)
          have hu1r : ((uv.1 - rD : Int) : ℝ) ≤ (uLo : ℝ) := by exact_mod_cast hu1
          have hu2r : (uHi : ℝ) ≤ ((uv.1 + rD : Int) : ℝ) := by exact_mod_cast hu2
          have h1 : ((uv.1 : Int) : ℝ) = (C : ℝ) * (marks[mi].1 : ℝ) + (S : ℝ) * (marks[mi].2 : ℝ) := by
            rw [huv_eq]; push_cast; ring
          rw [← h1, abs_le]; push_cast at hu1r hu2r
          exact ⟨by linarith, by linarith⟩
        · change |-(S : ℝ) * (marks[mi].1 : ℝ) + (C : ℝ) * (marks[mi].2 : ℝ) - Vpt| ≤ (rD : ℝ)
          have hv1r : ((uv.2 - rD : Int) : ℝ) ≤ (curV : ℝ) := by exact_mod_cast hv1
          have h2 : ((uv.2 : Int) : ℝ) = -(S : ℝ) * (marks[mi].1 : ℝ) + (C : ℝ) * (marks[mi].2 : ℝ) := by
            rw [huv_eq]; push_cast; ring
          rw [← h2, abs_le]; push_cast at hv1r hV
          exact ⟨by linarith, by linarith⟩
      · push Not at hV
        have hmax_lt : ((max curV (uv.2 + rD) : Int) : ℝ) < Vpt := by
          rw [Int.cast_max]; exact max_lt hvLo hV
        exact ih hrest hmax_lt

private lemma checkRotMarks_sound {marks : List (Int × Int)} {C S rD uLo uHi vLo vHi : Int}
    {Upt Vpt : ℝ} {ms : List Nat}
    (hchk : checkRotMarks (BinTree.ofList (marks.map (fun p => (C * p.1 + S * p.2, -S * p.1 + C * p.2))))
      uLo uHi rD vLo vHi ms = true)
    (huLo : (uLo : ℝ) ≤ Upt) (huHi : Upt ≤ (uHi : ℝ))
    (hvLo : (vLo : ℝ) ≤ Vpt) (hvHi : Vpt ≤ (vHi : ℝ)) :
    ∃ k : Fin marks.length,
      |(C : ℝ) * (marks[k].1 : ℝ) + (S : ℝ) * (marks[k].2 : ℝ) - Upt| ≤ (rD : ℝ) ∧
      |-(S : ℝ) * (marks[k].1 : ℝ) + (C : ℝ) * (marks[k].2 : ℝ) - Vpt| ≤ (rD : ℝ) := by
  cases ms with
  | nil => simp [checkRotMarks] at hchk
  | cons mi rest =>
    simp only [checkRotMarks] at hchk
    rw [BinTree.get?_ofList] at hchk
    cases hget : (marks.map (fun p => (C * p.1 + S * p.2, -S * p.1 + C * p.2)))[mi]? with
    | none => rw [hget] at hchk; simp at hchk
    | some uv =>
      rw [hget] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨hu1, hu2⟩, hv1⟩, hrest⟩
      by_cases hV : Vpt ≤ ((uv.2 + rD : Int) : ℝ)
      · have hlt : mi < marks.length := by
          by_contra hge
          have hge' : (marks.map (fun p => (C * p.1 + S * p.2, -S * p.1 + C * p.2))).length ≤ mi := by
            rw [List.length_map]; exact not_lt.mp hge
          rw [List.getElem?_eq_none hge'] at hget
          cases hget
        have huv_eq : uv = (C * marks[mi].1 + S * marks[mi].2, -S * marks[mi].1 + C * marks[mi].2) := by
          have hlen' : mi < (marks.map (fun p => (C * p.1 + S * p.2, -S * p.1 + C * p.2))).length := by
            rw [List.length_map]; exact hlt
          rw [List.getElem?_eq_getElem hlen'] at hget
          have hsome := Option.some.inj hget
          rw [← hsome, List.getElem_map]
        refine ⟨⟨mi, hlt⟩, ?_, ?_⟩
        · change |(C : ℝ) * (marks[mi].1 : ℝ) + (S : ℝ) * (marks[mi].2 : ℝ) - Upt| ≤ (rD : ℝ)
          have hu1r : ((uv.1 - rD : Int) : ℝ) ≤ (uLo : ℝ) := by exact_mod_cast hu1
          have hu2r : (uHi : ℝ) ≤ ((uv.1 + rD : Int) : ℝ) := by exact_mod_cast hu2
          have h1 : ((uv.1 : Int) : ℝ) = (C : ℝ) * (marks[mi].1 : ℝ) + (S : ℝ) * (marks[mi].2 : ℝ) := by
            rw [huv_eq]; push_cast; ring
          rw [← h1, abs_le]; push_cast at hu1r hu2r
          exact ⟨by linarith, by linarith⟩
        · change |-(S : ℝ) * (marks[mi].1 : ℝ) + (C : ℝ) * (marks[mi].2 : ℝ) - Vpt| ≤ (rD : ℝ)
          have hv1r : ((uv.2 - rD : Int) : ℝ) ≤ (vLo : ℝ) := by exact_mod_cast hv1
          have h2 : ((uv.2 : Int) : ℝ) = -(S : ℝ) * (marks[mi].1 : ℝ) + (C : ℝ) * (marks[mi].2 : ℝ) := by
            rw [huv_eq]; push_cast; ring
          rw [← h2, abs_le]; push_cast at hv1r hV
          exact ⟨by linarith, by linarith⟩
      · push Not at hV
        exact checkRotMarksCont_sound hrest huLo huHi hV hvHi

private lemma rotSlice_vbounds {C S D B uLo uHi vLo vHi : Int} {X Y : ℝ}
    (hC : 0 < C) (hS : 0 < S) (hPyth : C * C + S * S = D * D)
    (hX : |X| ≤ (B : ℝ)) (hY : |Y| ≤ (B : ℝ))
    (huLo : (uLo : ℝ) ≤ (C : ℝ) * X + (S : ℝ) * Y)
    (huHi : (C : ℝ) * X + (S : ℝ) * Y ≤ (uHi : ℝ))
    (hvlo_chk : (decide (S * vLo ≤ C * uLo - D * D * B) ||
                 decide (C * vLo ≤ -(D * D * B) - S * uHi)) = true)
    (hvhi_chk : (decide (C * uHi + D * D * B ≤ S * vHi) ||
                 decide (D * D * B - S * uLo ≤ C * vHi)) = true) :
    (vLo : ℝ) ≤ -(S : ℝ) * X + (C : ℝ) * Y ∧ -(S : ℝ) * X + (C : ℝ) * Y ≤ (vHi : ℝ) := by
  have hCr : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hPr : (C : ℝ) ^ 2 + (S : ℝ) ^ 2 = (D : ℝ) ^ 2 := by
    have : ((C * C + S * S : Int) : ℝ) = ((D * D : Int) : ℝ) := by exact_mod_cast hPyth
    push_cast at this; linarith
  have hXa := abs_le.mp hX
  have hYa := abs_le.mp hY
  set Upt : ℝ := (C : ℝ) * X + (S : ℝ) * Y
  set Vpt : ℝ := -(S : ℝ) * X + (C : ℝ) * Y
  have hid1 : (C : ℝ) * Upt - (S : ℝ) * Vpt = (D : ℝ) ^ 2 * X := by
    dsimp only [Upt, Vpt]; nlinarith [hPr]
  have hid2 : (S : ℝ) * Upt + (C : ℝ) * Vpt = (D : ℝ) ^ 2 * Y := by
    dsimp only [Upt, Vpt]; nlinarith [hPr]
  have hD2_nn : 0 ≤ (D : ℝ) ^ 2 := sq_nonneg _
  constructor
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at hvlo_chk
    rcases hvlo_chk with h1 | h2
    · have h1r : (S : ℝ) * (vLo : ℝ) ≤ (C : ℝ) * (uLo : ℝ) - (D : ℝ) ^ 2 * (B : ℝ) := by
        have : ((S * vLo : Int) : ℝ) ≤ ((C * uLo - D * D * B : Int) : ℝ) := by exact_mod_cast h1
        push_cast at this; linarith
      have hSV : (C : ℝ) * (uLo : ℝ) - (D : ℝ) ^ 2 * (B : ℝ) ≤ (S : ℝ) * Vpt := by
        nlinarith [mul_le_mul_of_nonneg_left hXa.2 hD2_nn, mul_le_mul_of_nonneg_left huLo (le_of_lt hCr)]
      nlinarith
    · have h2r : (C : ℝ) * (vLo : ℝ) ≤ -(D : ℝ) ^ 2 * (B : ℝ) - (S : ℝ) * (uHi : ℝ) := by
        have : ((C * vLo : Int) : ℝ) ≤ ((-(D * D * B) - S * uHi : Int) : ℝ) := by exact_mod_cast h2
        push_cast at this; linarith
      have hCV : -(D : ℝ) ^ 2 * (B : ℝ) - (S : ℝ) * (uHi : ℝ) ≤ (C : ℝ) * Vpt := by
        nlinarith [mul_le_mul_of_nonneg_left hYa.1 hD2_nn, mul_le_mul_of_nonneg_left huHi (le_of_lt hSr)]
      nlinarith
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at hvhi_chk
    rcases hvhi_chk with h1 | h2
    · have h1r : (C : ℝ) * (uHi : ℝ) + (D : ℝ) ^ 2 * (B : ℝ) ≤ (S : ℝ) * (vHi : ℝ) := by
        have : ((C * uHi + D * D * B : Int) : ℝ) ≤ ((S * vHi : Int) : ℝ) := by exact_mod_cast h1
        push_cast at this; linarith
      have hSV : (S : ℝ) * Vpt ≤ (C : ℝ) * (uHi : ℝ) + (D : ℝ) ^ 2 * (B : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_left hXa.1 hD2_nn, mul_le_mul_of_nonneg_left huHi (le_of_lt hCr)]
      nlinarith
    · have h2r : (D : ℝ) ^ 2 * (B : ℝ) - (S : ℝ) * (uLo : ℝ) ≤ (C : ℝ) * (vHi : ℝ) := by
        have : ((D * D * B - S * uLo : Int) : ℝ) ≤ ((C * vHi : Int) : ℝ) := by exact_mod_cast h2
        push_cast at this; linarith
      have hCV : (C : ℝ) * Vpt ≤ (D : ℝ) ^ 2 * (B : ℝ) - (S : ℝ) * (uLo : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_left hYa.2 hD2_nn, mul_le_mul_of_nonneg_left huLo (le_of_lt hSr)]
      nlinarith

private lemma checkRotSlicesCont_sound {marks : List (Int × Int)} {C S D B rD curU uMax : Int}
    {X Y : ℝ} {slices : List RotSlice}
    (hC : 0 < C) (hS : 0 < S) (hPyth : C * C + S * S = D * D)
    (hX : |X| ≤ (B : ℝ)) (hY : |Y| ≤ (B : ℝ))
    (hchk : checkRotSlicesCont (BinTree.ofList (marks.map (fun p => (C * p.1 + S * p.2, -S * p.1 + C * p.2))))
      C S (D * D * B) rD curU uMax slices = true)
    (hcur : (curU : ℝ) < (C : ℝ) * X + (S : ℝ) * Y)
    (hmax : (C : ℝ) * X + (S : ℝ) * Y ≤ (uMax : ℝ)) :
    ∃ k : Fin marks.length,
      |(C : ℝ) * (marks[k].1 : ℝ) + (S : ℝ) * (marks[k].2 : ℝ) - ((C : ℝ) * X + (S : ℝ) * Y)| ≤ (rD : ℝ) ∧
      |-(S : ℝ) * (marks[k].1 : ℝ) + (C : ℝ) * (marks[k].2 : ℝ) - (-(S : ℝ) * X + (C : ℝ) * Y)| ≤ (rD : ℝ) := by
  induction slices generalizing curU with
  | nil =>
    simp only [checkRotSlicesCont, decide_eq_true_eq] at hchk
    exfalso
    have hle : (uMax : ℝ) ≤ (curU : ℝ) := by exact_mod_cast hchk
    linarith
  | cons sl rest ih =>
    simp only [checkRotSlicesCont, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨huLo_le, _⟩, hvlo⟩, hvhi⟩, hms⟩, hrest⟩
    rw [decide_eq_true_eq] at huLo_le
    by_cases hU : (C : ℝ) * X + (S : ℝ) * Y ≤ (sl.uHi : ℝ)
    · have huLo_r : (sl.uLo : ℝ) ≤ (C : ℝ) * X + (S : ℝ) * Y :=
        le_trans (by exact_mod_cast huLo_le) (le_of_lt hcur)
      have hvb := rotSlice_vbounds hC hS hPyth hX hY huLo_r hU hvlo hvhi
      exact checkRotMarks_sound hms huLo_r hU hvb.1 hvb.2
    · push Not at hU
      have hmax_lt : ((max curU sl.uHi : Int) : ℝ) < (C : ℝ) * X + (S : ℝ) * Y := by
        rw [Int.cast_max]; exact max_lt hcur hU
      exact ih hrest hmax_lt

private lemma checkRotOneInterval_sound {H U ownRad qT : Nat} {marks : List (Int × Int)}
    {iv : RotInterval} {s : UnitSquare}
    (hU : 0 < U) (hqT : 0 < qT)
    (hchk : checkRotOneInterval H U ownRad qT marks iv = true)
    (hcont : ContainedIn s ((2 * H : ℝ) / (U : ℝ)))
    (hc : 0 ≤ s.cos) (hs : 0 ≤ s.sin)
    (hlo : (iv.tLo : ℝ) / (qT : ℝ) ≤ s.sin / (1 + s.cos))
    (hhi : s.sin / (1 + s.cos) ≤ (iv.tHi : ℝ) / (qT : ℝ)) :
    ∃ k : Fin marks.length,
      sqLinfDist s (markWorldX H U marks[k]) (markWorldY H U marks[k]) ≤ (ownRad : ℝ) / (U : ℝ) := by
  unfold checkRotOneInterval at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht_lt, ht_le⟩, hC_pos⟩, hS_pos⟩, hrD_nn⟩, htau_le⟩, hr_chk⟩, hbA⟩, hbB⟩, hSls⟩
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU
  have hq_pos : (0 : ℝ) < (qT : ℝ) := Nat.cast_pos.mpr hqT
  set a : Int := (iv.tLo : Int)
  set b : Int := (iv.tHi : Int)
  set q : Int := (qT : Int)
  set m : Int := a + b
  set d : Int := 2 * q
  set C : Int := d * d - m * m
  set S : Int := 2 * m * d
  set D : Int := d * d + m * m
  have hPyth : C * C + S * S = D * D := by dsimp only [C, S, D]; ring
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have : (0 : Int) < D := by dsimp only [D, d, q]; nlinarith
    exact_mod_cast this
  set t : ℝ := s.sin / (1 + s.cos)
  have hW := weierstrass_cos_sin hc s.cos_sq_add_sin_sq
  have hcos_eq : s.cos = (1 - t ^ 2) / (1 + t ^ 2) := hW.1
  have hsin_eq : s.sin = 2 * t / (1 + t ^ 2) := hW.2
  -- Step 1: Center bound |X|, |Y| ≤ B
  set X : ℝ := (U : ℝ) * s.cx - (H : ℝ)
  set Y : ℝ := (U : ℝ) * s.cy - (H : ℝ)
  have hctr := (containedIn_iff_center s ((2 * H : ℝ) / (U : ℝ))).mp hcont
  rw [abs_of_nonneg hc, abs_of_nonneg hs] at hctr
  have hsum_ge : (2 * ((H : ℝ) - (iv.bound : ℝ))) / (U : ℝ) ≤ s.cos + s.sin := by
    have ht0_nn : (0 : ℝ) ≤ (iv.tLo : ℝ) / (qT : ℝ) := by positivity
    have ht1_le1 : (iv.tHi : ℝ) / (qT : ℝ) ≤ 1 := by
      rw [div_le_one hq_pos]; exact_mod_cast ht_le
    have hmin := weierstrass_sum_ge_endpoints ht0_nn hlo hhi ht1_le1
    have hcs_sum : s.cos + s.sin = (1 + 2 * t - t ^ 2) / (1 + t ^ 2) := by
      rw [hcos_eq, hsin_eq]; field_simp; ring
    rw [hcs_sum]
    refine le_trans ?_ hmin
    rw [le_min_iff]
    constructor
    · have hA_r : 2 * ((H : ℝ) - (iv.bound : ℝ)) * ((qT : ℝ) ^ 2 + (iv.tLo : ℝ) ^ 2) ≤
          (U : ℝ) * ((qT : ℝ) ^ 2 + 2 * (qT : ℝ) * (iv.tLo : ℝ) - (iv.tLo : ℝ) ^ 2) := by
        have : ((2 * ((H : Int) - iv.bound) * (q * q + a * a) : Int) : ℝ) ≤
            (((U : Int) * (q * q + 2 * q * a - a * a) : Int) : ℝ) := by exact_mod_cast hbA
        push_cast [q, a] at this; linarith
      have hdA : 0 < 1 + ((iv.tLo : ℝ) / (qT : ℝ)) ^ 2 := by positivity
      rw [div_le_div_iff₀ hU_pos hdA]
      have hq2 : (0 : ℝ) < (qT : ℝ) ^ 2 := sq_pos_of_pos hq_pos
      have hEq : 2 * ((H : ℝ) - (iv.bound : ℝ)) * (1 + ((iv.tLo : ℝ) / (qT : ℝ)) ^ 2) =
          (2 * ((H : ℝ) - (iv.bound : ℝ)) * ((qT : ℝ) ^ 2 + (iv.tLo : ℝ) ^ 2)) / (qT : ℝ) ^ 2 := by
        field_simp
      have hEq2 : (1 + 2 * ((iv.tLo : ℝ) / (qT : ℝ)) - ((iv.tLo : ℝ) / (qT : ℝ)) ^ 2) * (U : ℝ) =
          ((U : ℝ) * ((qT : ℝ) ^ 2 + 2 * (qT : ℝ) * (iv.tLo : ℝ) - (iv.tLo : ℝ) ^ 2)) / (qT : ℝ) ^ 2 := by
        field_simp
      rw [hEq, hEq2]
      exact div_le_div_of_nonneg_right hA_r (le_of_lt hq2)
    · have hB_r : 2 * ((H : ℝ) - (iv.bound : ℝ)) * ((qT : ℝ) ^ 2 + (iv.tHi : ℝ) ^ 2) ≤
          (U : ℝ) * ((qT : ℝ) ^ 2 + 2 * (qT : ℝ) * (iv.tHi : ℝ) - (iv.tHi : ℝ) ^ 2) := by
        have : ((2 * ((H : Int) - iv.bound) * (q * q + b * b) : Int) : ℝ) ≤
            (((U : Int) * (q * q + 2 * q * b - b * b) : Int) : ℝ) := by exact_mod_cast hbB
        push_cast [q, b] at this; linarith
      have hdB : 0 < 1 + ((iv.tHi : ℝ) / (qT : ℝ)) ^ 2 := by positivity
      rw [div_le_div_iff₀ hU_pos hdB]
      have hq2 : (0 : ℝ) < (qT : ℝ) ^ 2 := sq_pos_of_pos hq_pos
      have hEq : 2 * ((H : ℝ) - (iv.bound : ℝ)) * (1 + ((iv.tHi : ℝ) / (qT : ℝ)) ^ 2) =
          (2 * ((H : ℝ) - (iv.bound : ℝ)) * ((qT : ℝ) ^ 2 + (iv.tHi : ℝ) ^ 2)) / (qT : ℝ) ^ 2 := by
        field_simp
      have hEq2 : (1 + 2 * ((iv.tHi : ℝ) / (qT : ℝ)) - ((iv.tHi : ℝ) / (qT : ℝ)) ^ 2) * (U : ℝ) =
          ((U : ℝ) * ((qT : ℝ) ^ 2 + 2 * (qT : ℝ) * (iv.tHi : ℝ) - (iv.tHi : ℝ) ^ 2)) / (qT : ℝ) ^ 2 := by
        field_simp
      rw [hEq, hEq2]
      exact div_le_div_of_nonneg_right hB_r (le_of_lt hq2)
  have hXY_bd : |X| ≤ (iv.bound : ℝ) ∧ |Y| ≤ (iv.bound : ℝ) := by
    have hkey : 2 * ((H : ℝ) - (iv.bound : ℝ)) ≤ (U : ℝ) * (s.cos + s.sin) := by
      linarith [(div_le_iff₀ hU_pos).mp hsum_ge]
    have hmul : ∀ z : ℝ, (s.cos + s.sin) / 2 ≤ z →
        z ≤ (2 * H : ℝ) / (U : ℝ) - (s.cos + s.sin) / 2 → |(U : ℝ) * z - (H : ℝ)| ≤ (iv.bound : ℝ) := by
      intro z hz1 hz2
      have h1 := mul_le_mul_of_nonneg_left hz1 (le_of_lt hU_pos)
      have h2 := mul_le_mul_of_nonneg_left hz2 (le_of_lt hU_pos)
      have hsimp : (U : ℝ) * ((2 * H : ℝ) / (U : ℝ) - (s.cos + s.sin) / 2) =
          2 * (H : ℝ) - (U : ℝ) * (s.cos + s.sin) / 2 := by field_simp
      rw [hsimp] at h2
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    exact ⟨hmul s.cx hctr.1 hctr.2.1, hmul s.cy hctr.2.2.1 hctr.2.2.2⟩
  -- Step 2: Rotated strip sweep gives a mark k within rScaled in (Upt, Vpt)
  have hCr : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC_pos
  have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
  have hUpt_bd : |(C : ℝ) * X + (S : ℝ) * Y| ≤ (((C + S) * iv.bound : Int) : ℝ) := by
    push_cast
    calc |(C : ℝ) * X + (S : ℝ) * Y|
        ≤ |(C : ℝ) * X| + |(S : ℝ) * Y| := abs_add_le _ _
      _ = (C : ℝ) * |X| + (S : ℝ) * |Y| := by rw [abs_mul, abs_mul, abs_of_pos hCr, abs_of_pos hSr]
      _ ≤ (C : ℝ) * (iv.bound : ℝ) + (S : ℝ) * (iv.bound : ℝ) := by gcongr; exact hXY_bd.1; exact hXY_bd.2
      _ = ((C : ℝ) + (S : ℝ)) * (iv.bound : ℝ) := by ring
  have hUpt_lo := (abs_le.mp hUpt_bd).1
  have hUpt_hi := (abs_le.mp hUpt_bd).2
  have hmark : ∃ k : Fin marks.length,
      |(C : ℝ) * (marks[k].1 : ℝ) + (S : ℝ) * (marks[k].2 : ℝ) - ((C : ℝ) * X + (S : ℝ) * Y)| ≤ (iv.rScaled : ℝ) ∧
      |-(S : ℝ) * (marks[k].1 : ℝ) + (C : ℝ) * (marks[k].2 : ℝ) - (-(S : ℝ) * X + (C : ℝ) * Y)| ≤ (iv.rScaled : ℝ) := by
    cases hS : iv.slices with
    | nil => simp [hS, checkRotSlices] at hSls
    | cons sl rest =>
      rw [hS] at hSls
      simp only [checkRotSlices, Bool.and_eq_true] at hSls
      rcases hSls with ⟨⟨⟨⟨⟨huLo_le, _⟩, hvlo⟩, hvhi⟩, hms⟩, hrest⟩
      rw [decide_eq_true_eq] at huLo_le
      by_cases hU' : (C : ℝ) * X + (S : ℝ) * Y ≤ (sl.uHi : ℝ)
      · have huLo_r : (sl.uLo : ℝ) ≤ (C : ℝ) * X + (S : ℝ) * Y := by
          have : (sl.uLo : ℝ) ≤ ((-((C + S) * iv.bound) : Int) : ℝ) := by exact_mod_cast huLo_le
          push_cast at this hUpt_lo ⊢; linarith
        have hvb := rotSlice_vbounds hC_pos hS_pos hPyth hXY_bd.1 hXY_bd.2 huLo_r hU' hvlo hvhi
        exact checkRotMarks_sound hms huLo_r hU' hvb.1 hvb.2
      · push Not at hU'
        exact checkRotSlicesCont_sound hC_pos hS_pos hPyth hXY_bd.1 hXY_bd.2 hrest hU' hUpt_hi
  obtain ⟨k, hdu, hdv⟩ := hmark
  -- Step 3: Rotation-error shrinkage converts (Upt, Vpt) proximity into sqLinfDist ≤ ownRad / U
  set tm : ℝ := ((iv.tLo : ℝ) + (iv.tHi : ℝ)) / (2 * (qT : ℝ))
  set pNumR : ℝ := ((iv.tHi : ℝ) - (iv.tLo : ℝ)) * (qT : ℝ)
  set pDenR : ℝ := 2 * (qT : ℝ) * (qT : ℝ) + (iv.tLo : ℝ) * ((iv.tLo : ℝ) + (iv.tHi : ℝ))
  have hpDen_pos : 0 < pDenR := by dsimp only [pDenR]; positivity
  set tmax : ℝ := pNumR / pDenR
  have ht_nn : 0 ≤ t := le_trans (by positivity) hlo
  have htm_nn : 0 ≤ tm := by dsimp only [tm]; positivity
  have htmax_nn : 0 ≤ tmax := by
    dsimp only [tmax, pNumR]
    have hlt_r : (iv.tLo : ℝ) < (iv.tHi : ℝ) := by exact_mod_cast ht_lt
    exact div_nonneg (by nlinarith) (le_of_lt hpDen_pos)
  have htmax_le : tmax ≤ 2 / 5 := by
    have h5 : 5 * pNumR ≤ 2 * pDenR := by
      have : ((5 * ((b - a) * q) : Int) : ℝ) ≤ ((2 * (2 * q * q + a * m) : Int) : ℝ) := by exact_mod_cast htau_le
      push_cast [a, b, q, m] at this
      dsimp only [pNumR, pDenR]; linarith
    dsimp only [tmax]; rw [div_le_iff₀ hpDen_pos]; linarith
  have hdiff : |t - tm| ≤ tmax * (1 + t * tm) := by
    have hlo_m : -(((iv.tHi : ℝ) - (iv.tLo : ℝ)) / (2 * (qT : ℝ))) ≤ t - tm := by
      dsimp only [tm]
      have hid : (iv.tLo : ℝ) / (qT : ℝ) - ((iv.tLo : ℝ) + (iv.tHi : ℝ)) / (2 * (qT : ℝ)) =
          -(((iv.tHi : ℝ) - (iv.tLo : ℝ)) / (2 * (qT : ℝ))) := by field_simp; ring
      linarith
    have hhi_m : t - tm ≤ ((iv.tHi : ℝ) - (iv.tLo : ℝ)) / (2 * (qT : ℝ)) := by
      dsimp only [tm]
      have hid : (iv.tHi : ℝ) / (qT : ℝ) - ((iv.tLo : ℝ) + (iv.tHi : ℝ)) / (2 * (qT : ℝ)) =
          ((iv.tHi : ℝ) - (iv.tLo : ℝ)) / (2 * (qT : ℝ)) := by field_simp; ring
      linarith
    have habs_t : |t - tm| ≤ ((iv.tHi : ℝ) - (iv.tLo : ℝ)) / (2 * (qT : ℝ)) :=
      abs_le.mpr ⟨hlo_m, hhi_m⟩
    have hden_le : 1 + ((iv.tLo : ℝ) / (qT : ℝ)) * tm ≤ 1 + t * tm := by
      nlinarith
    have hEq_tm : tmax * (1 + ((iv.tLo : ℝ) / (qT : ℝ)) * tm) =
        ((iv.tHi : ℝ) - (iv.tLo : ℝ)) / (2 * (qT : ℝ)) := by
      dsimp only [tmax, pNumR, pDenR, tm]; field_simp
    have hmul : tmax * (1 + ((iv.tLo : ℝ) / (qT : ℝ)) * tm) ≤ tmax * (1 + t * tm) :=
      mul_le_mul_of_nonneg_left hden_le htmax_nn
    linarith
  have herr := rot_err_bound ht_nn htm_nn htmax_nn htmax_le hdiff
  have hcm_eq : (1 - tm ^ 2) / (1 + tm ^ 2) = (C : ℝ) / (D : ℝ) := by
    dsimp only [tm, C, D, d, m, a, b, q]; push_cast; field_simp
  have hsm_eq : 2 * tm / (1 + tm ^ 2) = (S : ℝ) / (D : ℝ) := by
    dsimp only [tm, S, D, d, m, a, b, q]; push_cast; field_simp
  rw [← hcos_eq, ← hsin_eq, hcm_eq, hsm_eq] at herr
  have hr_err : ((1 + 2 * tmax - tmax ^ 2) / (1 + tmax ^ 2)) * ((iv.rScaled : ℝ) / (D : ℝ)) ≤ (ownRad : ℝ) := by
    have h1tmax : 0 < 1 + tmax ^ 2 := by positivity
    have hchk_r : (iv.rScaled : ℝ) * (pDenR ^ 2 + 2 * pNumR * pDenR - pNumR ^ 2) ≤
        (ownRad : ℝ) * (D : ℝ) * (pDenR ^ 2 + pNumR ^ 2) := by
      have : ((iv.rScaled * ((2 * q * q + a * m) * (2 * q * q + a * m) +
            2 * ((b - a) * q) * (2 * q * q + a * m) - ((b - a) * q) * ((b - a) * q)) : Int) : ℝ) ≤
          (((ownRad : Int) * D * ((2 * q * q + a * m) * (2 * q * q + a * m) +
            ((b - a) * q) * ((b - a) * q)) : Int) : ℝ) := by exact_mod_cast hr_chk
      push_cast [a, b, q, m] at this
      dsimp only [pNumR, pDenR]; linarith
    have hEqL : (1 + 2 * tmax - tmax ^ 2) / (1 + tmax ^ 2) =
        (pDenR ^ 2 + 2 * pNumR * pDenR - pNumR ^ 2) / (pDenR ^ 2 + pNumR ^ 2) := by
      dsimp only [tmax]; field_simp
    rw [hEqL]
    have hp2 : 0 < pDenR ^ 2 + pNumR ^ 2 := by positivity
    have hden_p : 0 < (pDenR ^ 2 + pNumR ^ 2) * (D : ℝ) := mul_pos hp2 hD_pos
    rw [div_mul_div_comm, div_le_iff₀ hden_p]
    linarith
  -- Express rotated frame differences via (du, dv) / D
  set dx : ℝ := (marks[k].1 : ℝ) - X
  set dy : ℝ := (marks[k].2 : ℝ) - Y
  set du : ℝ := (C : ℝ) * dx + (S : ℝ) * dy
  set dv : ℝ := -(S : ℝ) * dx + (C : ℝ) * dy
  have hdu' : |du| ≤ (iv.rScaled : ℝ) := by
    convert hdu using 2; dsimp only [du, dx, dy]; ring
  have hdv' : |dv| ≤ (iv.rScaled : ℝ) := by
    convert hdv using 2; dsimp only [dv, dx, dy]; ring
  have hPr : (C : ℝ) ^ 2 + (S : ℝ) ^ 2 = (D : ℝ) ^ 2 := by
    have : ((C * C + S * S : Int) : ℝ) = ((D * D : Int) : ℝ) := by exact_mod_cast hPyth
    push_cast at this; linarith
  have hrot1 : s.cos * dx + s.sin * dy =
      (s.cos * ((C : ℝ) / (D : ℝ)) + s.sin * ((S : ℝ) / (D : ℝ))) * (du / (D : ℝ)) +
      (s.sin * ((C : ℝ) / (D : ℝ)) - s.cos * ((S : ℝ) / (D : ℝ))) * (dv / (D : ℝ)) := by
    dsimp only [du, dv]; field_simp; rw [← hPr]; ring
  have hrot2 : -s.sin * dx + s.cos * dy =
      -(s.sin * ((C : ℝ) / (D : ℝ)) - s.cos * ((S : ℝ) / (D : ℝ))) * (du / (D : ℝ)) +
      (s.cos * ((C : ℝ) / (D : ℝ)) + s.sin * ((S : ℝ) / (D : ℝ))) * (dv / (D : ℝ)) := by
    dsimp only [du, dv]; field_simp; rw [← hPr]; ring
  have hdu_D : |du / (D : ℝ)| ≤ (iv.rScaled : ℝ) / (D : ℝ) := by
    rw [abs_div, abs_of_pos hD_pos]; exact div_le_div_of_nonneg_right hdu' (le_of_lt hD_pos)
  have hdv_D : |dv / (D : ℝ)| ≤ (iv.rScaled : ℝ) / (D : ℝ) := by
    rw [abs_div, abs_of_pos hD_pos]; exact div_le_div_of_nonneg_right hdv' (le_of_lt hD_pos)
  have hrD_nonneg : 0 ≤ (iv.rScaled : ℝ) / (D : ℝ) :=
    div_nonneg (by exact_mod_cast hrD_nn) (le_of_lt hD_pos)
  have hdx_w : markWorldX H U marks[k] - s.cx = dx / (U : ℝ) := by
    unfold markWorldX; dsimp only [dx, X]; field_simp; ring
  have hdy_w : markWorldY H U marks[k] - s.cy = dy / (U : ℝ) := by
    unfold markWorldY; dsimp only [dy, Y]; field_simp; ring
  refine ⟨k, ?_⟩
  unfold sqLinfDist
  rw [max_le_iff, hdx_w, hdy_w]
  have hscale1 : s.cos * (dx / (U : ℝ)) + s.sin * (dy / (U : ℝ)) = (s.cos * dx + s.sin * dy) / (U : ℝ) := by
    field_simp
  have hscale2 : -s.sin * (dx / (U : ℝ)) + s.cos * (dy / (U : ℝ)) = (-s.sin * dx + s.cos * dy) / (U : ℝ) := by
    field_simp
  rw [hscale1, hscale2, abs_div, abs_div, abs_of_pos hU_pos]
  constructor
  · apply div_le_div_of_nonneg_right _ (le_of_lt hU_pos)
    rw [hrot1]
    calc |_| ≤ |(s.cos * ((C : ℝ) / (D : ℝ)) + s.sin * ((S : ℝ) / (D : ℝ))) * (du / (D : ℝ))| +
          |(s.sin * ((C : ℝ) / (D : ℝ)) - s.cos * ((S : ℝ) / (D : ℝ))) * (dv / (D : ℝ))| :=
            abs_add_le _ _
      _ = |s.cos * ((C : ℝ) / (D : ℝ)) + s.sin * ((S : ℝ) / (D : ℝ))| * |du / (D : ℝ)| +
          |s.sin * ((C : ℝ) / (D : ℝ)) - s.cos * ((S : ℝ) / (D : ℝ))| * |dv / (D : ℝ)| := by
            rw [abs_mul, abs_mul]
      _ ≤ (|s.cos * ((C : ℝ) / (D : ℝ)) + s.sin * ((S : ℝ) / (D : ℝ))| +
          |s.sin * ((C : ℝ) / (D : ℝ)) - s.cos * ((S : ℝ) / (D : ℝ))|) * ((iv.rScaled : ℝ) / (D : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hdu_D (abs_nonneg (s.cos * ((C : ℝ) / (D : ℝ)) + s.sin * ((S : ℝ) / (D : ℝ))))
            have := mul_le_mul_of_nonneg_left hdv_D (abs_nonneg (s.sin * ((C : ℝ) / (D : ℝ)) - s.cos * ((S : ℝ) / (D : ℝ))))
            linarith
      _ ≤ ((1 + 2 * tmax - tmax ^ 2) / (1 + tmax ^ 2)) * ((iv.rScaled : ℝ) / (D : ℝ)) :=
            mul_le_mul_of_nonneg_right herr hrD_nonneg
      _ ≤ (ownRad : ℝ) := hr_err
  · apply div_le_div_of_nonneg_right _ (le_of_lt hU_pos)
    rw [hrot2]
    calc |_| ≤ |-(s.sin * ((C : ℝ) / (D : ℝ)) - s.cos * ((S : ℝ) / (D : ℝ))) * (du / (D : ℝ))| +
          |(s.cos * ((C : ℝ) / (D : ℝ)) + s.sin * ((S : ℝ) / (D : ℝ))) * (dv / (D : ℝ))| :=
            abs_add_le _ _
      _ = |-(s.sin * ((C : ℝ) / (D : ℝ)) - s.cos * ((S : ℝ) / (D : ℝ)))| * |du / (D : ℝ)| +
          |s.cos * ((C : ℝ) / (D : ℝ)) + s.sin * ((S : ℝ) / (D : ℝ))| * |dv / (D : ℝ)| := by
            rw [abs_mul, abs_mul]
      _ = |s.sin * ((C : ℝ) / (D : ℝ)) - s.cos * ((S : ℝ) / (D : ℝ))| * |du / (D : ℝ)| +
          |s.cos * ((C : ℝ) / (D : ℝ)) + s.sin * ((S : ℝ) / (D : ℝ))| * |dv / (D : ℝ)| := by
            rw [abs_neg]
      _ ≤ (|s.cos * ((C : ℝ) / (D : ℝ)) + s.sin * ((S : ℝ) / (D : ℝ))| +
          |s.sin * ((C : ℝ) / (D : ℝ)) - s.cos * ((S : ℝ) / (D : ℝ))|) * ((iv.rScaled : ℝ) / (D : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hdu_D (abs_nonneg (s.sin * ((C : ℝ) / (D : ℝ)) - s.cos * ((S : ℝ) / (D : ℝ))))
            have := mul_le_mul_of_nonneg_left hdv_D (abs_nonneg (s.cos * ((C : ℝ) / (D : ℝ)) + s.sin * ((S : ℝ) / (D : ℝ))))
            linarith
      _ ≤ ((1 + 2 * tmax - tmax ^ 2) / (1 + tmax ^ 2)) * ((iv.rScaled : ℝ) / (D : ℝ)) :=
            mul_le_mul_of_nonneg_right herr hrD_nonneg
      _ ≤ (ownRad : ℝ) := hr_err

private lemma checkRotRangeCont_sound {H U ownRad qT cur hi : Nat} {marks : List (Int × Int)}
    {ivs : List RotInterval} {s : UnitSquare}
    (hU : 0 < U) (hqT : 0 < qT)
    (hchk : checkRotRangeCont H U ownRad qT marks cur hi ivs = true)
    (hcont : ContainedIn s ((2 * H : ℝ) / (U : ℝ)))
    (hc : 0 ≤ s.cos) (hs : 0 ≤ s.sin)
    (hcur : (cur : ℝ) / (qT : ℝ) < s.sin / (1 + s.cos))
    (hhi : s.sin / (1 + s.cos) ≤ (hi : ℝ) / (qT : ℝ)) :
    ∃ k : Fin marks.length,
      sqLinfDist s (markWorldX H U marks[k]) (markWorldY H U marks[k]) ≤ (ownRad : ℝ) / (U : ℝ) := by
  induction ivs generalizing cur with
  | nil =>
    simp only [checkRotRangeCont, decide_eq_true_eq] at hchk
    exfalso
    have hle : (hi : ℝ) / (qT : ℝ) ≤ (cur : ℝ) / (qT : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hchk) (le_of_lt (Nat.cast_pos.mpr hqT))
    linarith
  | cons iv rest ih =>
    simp only [checkRotRangeCont, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨htlo, hone⟩, hrest⟩
    by_cases hT : s.sin / (1 + s.cos) ≤ (iv.tHi : ℝ) / (qT : ℝ)
    · have hlo' : (iv.tLo : ℝ) / (qT : ℝ) ≤ s.sin / (1 + s.cos) :=
        le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr htlo) (le_of_lt (Nat.cast_pos.mpr hqT))) (le_of_lt hcur)
      exact checkRotOneInterval_sound hU hqT hone hcont hc hs hlo' hT
    · push Not at hT
      have hmax_lt : ((max cur iv.tHi : Nat) : ℝ) / (qT : ℝ) < s.sin / (1 + s.cos) := by
        rw [Nat.cast_max]
        rcases le_total (cur : ℝ) (iv.tHi : ℝ) with h | h
        · rw [max_eq_right h]; exact hT
        · rw [max_eq_left h]; exact hcur
      exact ih hrest hmax_lt

theorem checkRotRange_sound {H U ownRad qT lo hi : Nat} {marks : List (Int × Int)}
    {ivs : List RotInterval}
    (hU : 0 < U) (hqT : 0 < qT)
    (hchk : checkRotRange H U ownRad qT marks lo hi ivs = true) :
    RotRangeCovered H U ownRad qT marks lo hi := by
  intro s hcont hc hs hlo hhi
  cases ivs with
  | nil => simp [checkRotRange] at hchk
  | cons iv rest =>
    simp only [checkRotRange, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨htlo, hone⟩, hrest⟩
    by_cases hT : s.sin / (1 + s.cos) ≤ (iv.tHi : ℝ) / (qT : ℝ)
    · have hlo' : (iv.tLo : ℝ) / (qT : ℝ) ≤ s.sin / (1 + s.cos) :=
        le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr htlo) (le_of_lt (Nat.cast_pos.mpr hqT))) hlo
      exact checkRotOneInterval_sound hU hqT hone hcont hc hs hlo' hT
    · push Not at hT
      exact checkRotRangeCont_sound hU hqT hrest hcont hc hs hT hhi

"#;
