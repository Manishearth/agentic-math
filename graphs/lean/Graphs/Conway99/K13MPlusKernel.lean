import Graphs.Conway99.G8915SpectralKernel
import Graphs.Conway99.K13Spectral36
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway-99 `p = 2` `K_{1,3}` `M_+` Kernel Clauses (`90` Exact Equations) & `1`-Line `3 + 2 = 5 > 4` Proof of `36 / 36` `q₂ = 0`

Formalizes the Wave-29 pure-integer `M_+` kernel discovery
(`moore57/conway99/p2/runs/wave29_vplus/FINDINGS.md`, `verify_wave29.py`) and its universal
Conway-99 spectral foundation — **zero floating point, zero Cholesky, zero `√2`, zero `ℝ`, zero
`native_decide`, zero `M_{0L}` or `s12`/`s16` conditioning**:

> **Notation bridge (`G8915SpectralKernel` vs. Wave 29 `V_+`):**
> On the full `99`-vertex Conway-99 graph, `G8915SpectralKernel` writes
> `M₋ = 3 I - A + (11/99) J = 3 I - A + (1/9) J ⪰ 0` (upper eigenvalue `λ ≤ 3`) and
> `M₊ = 4 I + A - (18/99) J = 4 I + A - (2/11) J ⪰ 0` (lower eigenvalue `λ ≥ -4`).
> On the `50`-dimensional `t`-invariant subspace `V_+` of an involution frame `F`, Wave 29 writes
> `M_+^{hi} := M₋|_{V_+}` (`3 I - A_+ + (1/9) J`) and `M_+^{lo} := M₊|_{V_+}` (`4 I + A_+ - (2/11) J`).

Main theorems:
1. **Universal Spectral `9`-Vertex Edge Bound & Tight-Subgraph Kernel-Lift**
   (`conway99_subset9_edge_bound_and_kernel_lift`, `conway99_mminus_indicator_fourReg9`):
   For **ANY** Conway-99 graph `G` (no involution, no `L₂(3)` common-neighbor axioms) and **ANY**
   `9`-vertex subset `H : Finset V`, `conway99_mminus_psd_and_kernel_lift_int` yields
   `∑_{u ∈ H} |N(u) ∩ H| ≤ 36` (`|E(H)| ≤ 18`), with equality **iff**
   `∀ v : V, |N(v) ∩ H| = if v ∈ H then 4 else 1`. In particular, for **ANY** `4`-regular
   `9`-vertex subgraph `H` (including every induced `L₂(3)`), `1_H ∈ ker(M₋)` globally on all
   `99` vertices and `∀ w ∉ H, |N(w) ∩ H| = 1`.
2. **Universal Closed-Neighborhood `M₋` / `M₊` Global Kernels**
   (`conway99_closedNbhd_mminus_mplus_kernels`):
   For **ANY** vertex `v₀` of **ANY** Conway-99 graph, `4 e_{v₀} + 1_{N(v₀)} ∈ ker(M₋)` and
   `-3 e_{v₀} + 1_{N(v₀)} ∈ ker(M₊)` globally on all `99` vertices (matching Wave 29's
   `ker_hi[0] = [4, 1⁷, 0⁶]` and `ker_lo[0] = [-3, 1⁷, 0⁶]`).
3. **Exact `14`-Coordinate `K_{1,3}` `S₁₄` Quotient Kernel Classification & Global Lift**
   (`k13_s14_mhi_kernel_iff`, `k13_s14_mlo_kernel_iff`, `k13_s14_finrank_ker_mhi_and_mlo`,
   `k13_s14_global_kernel_lift`):
   On `K_{1,3}`'s fixed `14`-orbit (`27`-vertex) block `S₁₄ = {v₀, e₀..e₆, f₀..f₅}`, proves
   `dim ker(M_+^{hi}|_{S₁₄}) = 4` (spanned by `[4, 1⁷, 0⁶]` and `1_{H₁}, 1_{H₂}, 1_{H₃}`) and
   `dim ker(M_+^{lo}|_{S₁₄}) = 1` (spanned by `[-3, 1⁷, 0⁶]`), and lifts every `S₁₄` nullvector
   globally to all `99` vertices (and every outer `Γ₂`-orbit `w ∈ {6..41}`).
4. **Exact `90` Pure-`ℤ` `K_{1,3}` `M_+` Kernel Clauses (`60` Family 1 + `30` Family 2)**
   (`k13_spoke_orbitQ_eq`, `k13_family1_orbitQ_eq_one`, `k13_family2_orbitQ_sum_eq`,
   `k13_kernel_90_counts`):
   - **Family 1 (`60` exact-1 equations):** for each `i ∈ {1, 2, 3}` and `w ∈ {6..41}` disjoint
     from `{0, i}`, `Q(2i-2, w) + Q(2i-1, w) = 1` (and `= 0` when `w` touches `0` or `i`).
   - **Family 2 (`30` exact-`k` equations; `+81` independent linear rank `273 → 354` over `A_q`):**
     for every `v ∈ {12..41}`, `∑_{u=6}^{11} Q(u, v) = 4 - |{i ∈ {1,2,3} : i ∉ pairs(v)}|`
     with exact RHS histogram `{1: 6 (RR = {36..41}), 2: 18 (LR), 3: 6 (LL)}`.
5. **Strictly Stronger `RR` Unique-Neighbor Mutex & `1`-Line `3 + 2 = 5 > 4` Proof of All
   `36 / 36` `K_{1,3}`-Global `q₂ = 0` Exclusions**
   (`k13_rr_unique_0r_neighbor_and_no_q2`, `k13_mplus_kernel_no_q2_all36`,
   `k13_subgraph_kernel_mutex_and_no_q2_all36`):
   For every `RR` orbit `v ∈ {36..41}`, `∑_{u=6}^{11} Q(u, v) = 1` enforces a **unique** neighbor
   in `{6..11}` (full pairwise `s/o` mutex) and gives an immediate `1`-line `3 + 2 = 5 > 4` proof
   that `Q(u, v) ≤ 1` (`¬ IsOrbitQ2 F u v`) for **all `36 / 36`** pairs in `{6..11} × {36..41}`
   (and coordinate-freely for any `K_{1,3} ⊆ l23PairGraph F`, without `42 × 42` dual certificates
   or `36`-case transport).
-/

open scoped BigOperators Matrix
open Matrix SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: Universal Pure-`ℤ` Conway-99 Spectral Kernel Lifts (`9`-Vertex & Closed Neighborhood) -/

section UniversalSpectralKernels

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Universal Spectral `9`-Vertex Edge Bound & Tight-Subgraph Kernel-Lift:**
For **ANY** Conway-99 graph `G` (no involution, no `L₂(3)` common-neighbor hypotheses) and **ANY**
`9`-vertex subset `H : Finset V`, applying `conway99_mminus_psd_and_kernel_lift_int` to the
indicator `1_H` proves:
1. `∑ u ∈ H, |N(u) ∩ H| ≤ 36` (every `9`-vertex induced subgraph of Conway-99 has `≤ 18` edges);
2. Equality `∑ u ∈ H, |N(u) ∩ H| = 36` holds **if and only if** `H` is `4`-regular AND every
   external vertex `v ∉ H` has **exact degree `1`** into `H`. -/
theorem conway99_subset9_edge_bound_and_kernel_lift (hG : IsConway99 G)
    {H : Finset V} (hH : H.card = 9) :
    (∑ u ∈ H, (G.neighborFinset u ∩ H).card) ≤ 36 ∧
    ((∑ u ∈ H, (G.neighborFinset u ∩ H).card) = 36 ↔
      ∀ v : V, (G.neighborFinset v ∩ H).card = if v ∈ H then 4 else 1) := by
  let f : V → ℤ := fun v => if v ∈ H then 1 else 0
  have hf_sum : ∑ v : V, f v = 9 := by
    dsimp only [f]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hflt : Finset.univ.filter (fun v : V => v ∈ H) = H := by ext v; simp
    rw [hflt, hH]; norm_num
  have hf_sq : ∑ v : V, f v * f v = 9 := by
    have hpt : ∀ v : V, f v * f v = f v := fun v => by dsimp only [f]; split_ifs <;> norm_num
    simp_rw [hpt]; exact hf_sum
  have hf_nb : ∀ v : V, ∑ u ∈ G.neighborFinset v, f u = ((G.neighborFinset v ∩ H).card : ℤ) := by
    intro v
    dsimp only [f]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hflt : (G.neighborFinset v).filter (fun u => u ∈ H) = G.neighborFinset v ∩ H := by
      ext u; simp
    rw [hflt]
  have hf_quad : ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u =
      ((∑ u ∈ H, (G.neighborFinset u ∩ H).card : ℕ) : ℤ) := by
    have hrow : ∀ v : V, ∑ u ∈ G.neighborFinset v, f v * f u =
        if v ∈ H then ((G.neighborFinset v ∩ H).card : ℤ) else 0 := by
      intro v
      rw [← Finset.mul_sum, hf_nb v]
      dsimp only [f]
      split_ifs <;> simp
    simp_rw [hrow]
    rw [← Finset.sum_filter]
    have hflt : Finset.univ.filter (fun v : V => v ∈ H) = H := by ext v; simp
    rw [hflt, Nat.cast_sum]
  obtain ⟨hpsd, hiff, _⟩ := conway99_mminus_psd_and_kernel_lift_int hG f
  rw [hf_sum, hf_sq, hf_quad] at hpsd hiff
  refine ⟨?_, ?_⟩
  · have hle : ((∑ u ∈ H, (G.neighborFinset u ∩ H).card : ℕ) : ℤ) ≤ 36 := by linarith
    exact_mod_cast hle
  · constructor
    · intro heq v
      have h0 : 9 * (3 * (9 : ℤ) - ((∑ u ∈ H, (G.neighborFinset u ∩ H).card : ℕ) : ℤ)) +
          9 * 9 = 0 := by
        rw [heq]; norm_num
      have hrow := hiff.mp h0 v
      rw [hf_nb v] at hrow
      dsimp only [f] at hrow
      by_cases hv : v ∈ H
      · simp only [hv, ↓reduceIte] at hrow ⊢
        have h4 : ((G.neighborFinset v ∩ H).card : ℤ) = 4 := by linarith
        exact_mod_cast h4
      · simp only [hv, ↓reduceIte] at hrow ⊢
        have h1 : ((G.neighborFinset v ∩ H).card : ℤ) = 1 := by linarith
        exact_mod_cast h1
    · intro hall
      have hsum : ∑ u ∈ H, (G.neighborFinset u ∩ H).card = ∑ _u ∈ H, 4 :=
        Finset.sum_congr rfl fun u hu => by simpa [hu] using hall u
      rw [hsum, Finset.sum_const, smul_eq_mul, hH]

/-- **Pure-`ℤ` Spectral `1_H ∈ ker(M₋)` Theorem for ANY `4`-Regular `9`-Vertex Subgraph:**
For **ANY** `4`-regular `9`-vertex subset `H` of **ANY** Conway-99 graph `G` (in particular any
induced `L₂(3)` subgraph), the indicator `1_H` satisfies `M₋ 1_H = 0` globally on all `99`
vertices and every external vertex `v ∉ H` has exact degree `1` into `H`. -/
theorem conway99_mminus_indicator_fourReg9 (hG : IsConway99 G)
    {H : Finset V} (hcard : H.card = 9)
    (hdeg : ∀ u ∈ H, (G.neighborFinset u ∩ H).card = 4) :
    let f : V → ℤ := fun v => if v ∈ H then 1 else 0
    (∑ v : V, f v = 9) ∧
    (∀ v : V, 9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + 9 = 0) ∧
    (∀ v : V, v ∉ H → (G.neighborFinset v ∩ H).card = 1) := by
  intro f
  have hE36 : ∑ u ∈ H, (G.neighborFinset u ∩ H).card = 36 := by
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, hcard]
  have hall := (conway99_subset9_edge_bound_and_kernel_lift hG hcard).2.mp hE36
  have hf_sum : ∑ v : V, f v = 9 := by
    dsimp only [f]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hflt : Finset.univ.filter (fun v : V => v ∈ H) = H := by ext v; simp
    rw [hflt, hcard]; norm_num
  have hf_nb : ∀ v : V, ∑ u ∈ G.neighborFinset v, f u = ((G.neighborFinset v ∩ H).card : ℤ) := by
    intro v
    dsimp only [f]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hflt : (G.neighborFinset v).filter (fun u => u ∈ H) = G.neighborFinset v ∩ H := by
      ext u; simp
    rw [hflt]
  refine ⟨hf_sum, fun v => ?_, fun v hv => by simpa [hv] using hall v⟩
  rw [hf_nb v, hall v]
  dsimp only [f]
  split_ifs <;> norm_num

/-- **Universal Closed-Neighborhood `M₋` and `M₊` Global Kernel Vectors:**
For **ANY** vertex `v₀` of **ANY** Conway-99 graph `G`:
- `fHi = 4 e_{v₀} + 1_{N(v₀)}` (`∑ fHi = 18`, Wave 29's `ker_hi[0]`) lies in `ker(M₋)` globally on
  all `99` vertices (`9 (3 fHi_v - (A fHi)_v) + 18 = 0`), and
- `fLo = -3 e_{v₀} + 1_{N(v₀)}` (`∑ fLo = 11`, Wave 29's `ker_lo[0]`) lies in `ker(M₊)` globally on
  all `99` vertices (`11 (4 fLo_v + (A fLo)_v) = 22`). -/
theorem conway99_closedNbhd_mminus_mplus_kernels (hG : IsConway99 G) (v₀ : V) :
    let fHi : V → ℤ := fun v => if v = v₀ then 4 else if G.Adj v₀ v then 1 else 0
    let fLo : V → ℤ := fun v => if v = v₀ then -3 else if G.Adj v₀ v then 1 else 0
    (∑ v : V, fHi v = 18) ∧
    (∀ v : V, 9 * (3 * fHi v - ∑ u ∈ G.neighborFinset v, fHi u) + 18 = 0) ∧
    (∑ v : V, fLo v = 11) ∧
    (∀ v : V, 11 * (4 * fLo v + ∑ u ∈ G.neighborFinset v, fLo u) = 22) := by
  intro fHi fLo
  have hv0_not_N : v₀ ∉ G.neighborFinset v₀ := by simp [SimpleGraph.mem_neighborFinset]
  -- Evaluate sums for a general closed-neighborhood vector `g(c) = c e_{v₀} + 1_{N(v₀)}`
  have hgen : ∀ c : ℤ,
      let g : V → ℤ := fun v => if v = v₀ then c else if G.Adj v₀ v then 1 else 0
      (∑ v : V, g v = c + 14) ∧
      (∑ v : V, g v * g v = c * c + 14) ∧
      (∑ v : V, ∑ u ∈ G.neighborFinset v, g v * g u = 28 * c + 14) := by
    intro c g
    have hsplit_g : ∀ h : V → ℤ, (∀ w, w ≠ v₀ → ¬ G.Adj v₀ w → h w = 0) →
        ∑ v : V, h v = h v₀ + ∑ u ∈ G.neighborFinset v₀, h u := by
      intro h hzero
      have hsub : Finset.univ.filter (fun v : V => h v ≠ 0) ⊆ insert v₀ (G.neighborFinset v₀) := by
        intro v hv
        have hne0 := (Finset.mem_filter.mp hv).2
        by_cases hv0 : v = v₀
        · exact Finset.mem_insert.mpr (Or.inl hv0)
        · by_cases hadj : G.Adj v₀ v
          · exact Finset.mem_insert.mpr (Or.inr ((SimpleGraph.mem_neighborFinset G _ _).mpr hadj))
          · exact (hne0 (hzero v hv0 hadj)).elim
      rw [← Finset.sum_filter_ne_zero]
      rw [Finset.sum_subset hsub (fun v _ hnot => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot; exact hnot)]
      exact Finset.sum_insert hv0_not_N
    have hg_v0 : g v₀ = c := by simp [g]
    have hg_N : ∀ u ∈ G.neighborFinset v₀, g u = 1 := by
      intro u hu
      have hadj : G.Adj v₀ u := (SimpleGraph.mem_neighborFinset G _ _).mp hu
      have hne : u ≠ v₀ := (G.ne_of_adj hadj).symm
      simp [g, hne, hadj]
    have hg_sum : ∑ v : V, g v = c + 14 := by
      rw [hsplit_g g (fun w h1 h2 => by simp [g, h1, h2]), hg_v0,
        Finset.sum_congr rfl hg_N, Finset.sum_const, nsmul_eq_mul, mul_one, hG.srg.deg v₀]
      norm_num
    have hg_sq : ∑ v : V, g v * g v = c * c + 14 := by
      rw [hsplit_g (fun v => g v * g v) (fun w h1 h2 => by simp [g, h1, h2]), hg_v0]
      have hNsq : ∑ u ∈ G.neighborFinset v₀, g u * g u = ∑ _u ∈ G.neighborFinset v₀, (1 : ℤ) :=
        Finset.sum_congr rfl fun u hu => by rw [hg_N u hu]; norm_num
      rw [hNsq, Finset.sum_const, nsmul_eq_mul, mul_one, hG.srg.deg v₀]
      norm_num
    have hnb_v0 : ∑ u ∈ G.neighborFinset v₀, g u = 14 := by
      rw [Finset.sum_congr rfl hg_N, Finset.sum_const, nsmul_eq_mul, mul_one, hG.srg.deg v₀]
      norm_num
    have hnb_N : ∀ u ∈ G.neighborFinset v₀, ∑ w ∈ G.neighborFinset u, g w = c + 1 := by
      intro u hu
      have hadj : G.Adj v₀ u := (SimpleGraph.mem_neighborFinset G _ _).mp hu
      have hv0_in : v₀ ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G _ _).mpr hadj.symm
      rw [← Finset.add_sum_erase _ _ hv0_in, hg_v0]
      have her : ∑ w ∈ (G.neighborFinset u).erase v₀, g w =
          ((G.neighborFinset v₀ ∩ G.neighborFinset u).card : ℤ) := by
        have hpt : ∀ w ∈ (G.neighborFinset u).erase v₀,
            g w = if G.Adj v₀ w then (1 : ℤ) else 0 := by
          intro w hw
          have hne : w ≠ v₀ := (Finset.mem_erase.mp hw).1
          simp [g, hne]
        rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        have hflt : ((G.neighborFinset u).erase v₀).filter (fun w => G.Adj v₀ w) =
            G.neighborFinset v₀ ∩ G.neighborFinset u := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter,
            SimpleGraph.mem_neighborFinset]
          exact ⟨fun ⟨⟨_, huw⟩, hv0w⟩ => ⟨hv0w, huw⟩,
            fun ⟨hv0w, huw⟩ => ⟨⟨(G.ne_of_adj hv0w).symm, huw⟩, hv0w⟩⟩
        rw [hflt]
      rw [her, hG.srg.adj_common hadj]; norm_num
    have hg_quad : ∑ v : V, ∑ u ∈ G.neighborFinset v, g v * g u = 28 * c + 14 := by
      rw [hsplit_g (fun v => ∑ u ∈ G.neighborFinset v, g v * g u) (fun w h1 h2 => by
        simp [g, h1, h2])]
      rw [← Finset.mul_sum, hg_v0, hnb_v0]
      have hNq : ∑ u ∈ G.neighborFinset v₀, ∑ w ∈ G.neighborFinset u, g u * g w =
          ∑ _u ∈ G.neighborFinset v₀, (c + 1) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [← Finset.mul_sum, hg_N u hu, one_mul, hnb_N u hu]
      rw [hNq, Finset.sum_const, nsmul_eq_mul, hG.srg.deg v₀]
      ring
    exact ⟨hg_sum, hg_sq, hg_quad⟩
  obtain ⟨hHi_sum, hHi_sq, hHi_quad⟩ := hgen 4
  obtain ⟨hLo_sum, hLo_sq, hLo_quad⟩ := hgen (-3)
  dsimp only at hHi_sum hHi_sq hHi_quad hLo_sum hLo_sq hLo_quad
  have hHi_s : ∑ v : V, fHi v = 18 := by linarith
  have hLo_s : ∑ v : V, fLo v = 11 := by linarith
  have hHi_lift := (conway99_mminus_psd_and_kernel_lift_int hG fHi).2.1
  have hLo_lift := (conway99_mplus_psd_and_kernel_lift_int hG fLo).2
  rw [hHi_s, hHi_sq, hHi_quad] at hHi_lift
  rw [hLo_s, hLo_sq, hLo_quad] at hLo_lift
  refine ⟨hHi_s, hHi_lift.mp (by norm_num), hLo_s, ?_⟩
  intro v
  have hv := hLo_lift.mp (by norm_num) v
  linarith

end UniversalSpectralKernels

/-! ### Section 2: Exact `14`-Coordinate `K_{1,3}` `S₁₄` Quotient Matrix & Kernel Classification -/

section K13S14Kernel

/-- Exact `14 × 14` rationalized `V_+` quotient adjacency matrix `Ap_y` on `K_{1,3}`'s fixed
`14`-orbit (`27`-vertex) subgraph `S₁₄ = {v₀, e₀..e₆, f₀..f₅}` (`verify_wave29.py`):
- `0` = `{v₀}` (size `1`)
- `1..7` = `N(v₀)` edges `e₀..e₆` (size `2` each)
- `8..13` = `Γ₂` orbits `0..5` (`(0,1), (0,2), (0,3)` same/opp pairs, size `2` each). -/
def k13S14Adj (r c : Fin 14) : ℤ :=
  if r.val = 0 then
    if 1 ≤ c.val ∧ c.val ≤ 7 then 2 else 0
  else if r.val ≤ 7 then
    if c.val = 0 ∨ c.val = r.val then 1
    else if (r.val = 1 ∧ 8 ≤ c.val) ∨
            (r.val = 2 ∧ (c.val = 8 ∨ c.val = 9)) ∨
            (r.val = 3 ∧ (c.val = 10 ∨ c.val = 11)) ∨
            (r.val = 4 ∧ (c.val = 12 ∨ c.val = 13)) then 1
    else 0
  else
    if (c.val = 1) ∨
       (c.val = 2 ∧ (r.val = 8 ∨ r.val = 9)) ∨
       (c.val = 3 ∧ (r.val = 10 ∨ r.val = 11)) ∨
       (c.val = 4 ∧ (r.val = 12 ∨ r.val = 13)) then 1
    else if (r.val = 8 ∧ c.val = 9) ∨ (r.val = 9 ∧ c.val = 8) ∨
            (r.val = 10 ∧ c.val = 11) ∨ (r.val = 11 ∧ c.val = 10) ∨
            (r.val = 12 ∧ c.val = 13) ∨ (r.val = 13 ∧ c.val = 12) then 2
    else 0

private lemma k13S14Adj_matches_orbitTouch (i : Fin 7) (u : Fin 6) :
    k13S14Adj ⟨1 + i.val, by omega⟩ ⟨8 + u.val, by omega⟩ =
      if orbitTouch i ⟨u.val, by omega⟩ then 1 else 0 := by
  revert i u; decide

/-- Vertex-weighted coordinate sum `es(y) = y₀ + 2 ∑_{r=1}^{13} y_r` of an `S₁₄` vector. -/
def k13S14Sum {R : Type*} [CommRing R] (y : Fin 14 → R) : R :=
  ∑ r : Fin 14, (if r = 0 then (1 : R) else 2) * y r

/-- Row `r` of `9 · M_+^{hi}|_{S₁₄} · y = 9 (3 y_r - (Ap_y y)_r) + es(y)` over `ℤ`. -/
def k13S14MHiRow (y : Fin 14 → ℤ) (r : Fin 14) : ℤ :=
  9 * (3 * y r - ∑ c : Fin 14, k13S14Adj r c * y c) + k13S14Sum y

/-- Row `r` of `11 · M_+^{lo}|_{S₁₄} · y = 11 (4 y_r + (Ap_y y)_r) - 2 es(y)` over `ℤ`. -/
def k13S14MLoRow (y : Fin 14 → ℤ) (r : Fin 14) : ℤ :=
  11 * (4 * y r + ∑ c : Fin 14, k13S14Adj r c * y c) - 2 * k13S14Sum y

/-- Explicit `14 × 14` matrix `9 · M_+^{hi}|_{S₁₄}` over `ℚ`. -/
def k13S14MHiMat : Matrix (Fin 14) (Fin 14) ℚ :=
  fun r c => 9 * (if r = c then (3 : ℚ) else 0) - 9 * (k13S14Adj r c : ℚ) +
    (if c = 0 then (1 : ℚ) else 2)

/-- Explicit `14 × 14` matrix `11 · M_+^{lo}|_{S₁₄}` over `ℚ`. -/
def k13S14MLoMat : Matrix (Fin 14) (Fin 14) ℚ :=
  fun r c => 11 * (if r = c then (4 : ℚ) else 0) + 11 * (k13S14Adj r c : ℚ) -
    2 * (if c = 0 then (1 : ℚ) else 2)

/-- Basis vector `0` of `ker(M_+^{hi}|_{S₁₄})`: `[4, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]`. -/
def k13KerHi0 (r : Fin 14) : ℤ :=
  if r.val = 0 then 4 else if r.val ≤ 7 then 1 else 0

/-- Basis vector `1` of `ker(M_+^{hi}|_{S₁₄})`: `1_{H₁}` (`[1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]`). -/
def k13KerHi1 (r : Fin 14) : ℤ :=
  if r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 8 ∨ r.val = 9 then 1 else 0

/-- Basis vector `2` of `ker(M_+^{hi}|_{S₁₄})`: `1_{H₂}` (`[1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0]`). -/
def k13KerHi2 (r : Fin 14) : ℤ :=
  if r.val = 0 ∨ r.val = 1 ∨ r.val = 3 ∨ r.val = 10 ∨ r.val = 11 then 1 else 0

/-- Basis vector `3` of `ker(M_+^{hi}|_{S₁₄})`: `1_{H₃}` (`[1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]`). -/
def k13KerHi3 (r : Fin 14) : ℤ :=
  if r.val = 0 ∨ r.val = 1 ∨ r.val = 4 ∨ r.val = 12 ∨ r.val = 13 then 1 else 0

/-- Basis vector of `ker(M_+^{lo}|_{S₁₄})`: `[-3, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]`. -/
def k13KerLo0 (r : Fin 14) : ℤ :=
  if r.val = 0 then -3 else if r.val ≤ 7 then 1 else 0

/-- Integer entry `(r, c)` of `9 · M_+^{hi}|_{S₁₄}`. -/
private def k13S14MHiInt (r c : Fin 14) : ℤ :=
  9 * (if r = c then 3 else 0) - 9 * k13S14Adj r c + (if c = 0 then 1 else 2)

/-- Integer entry `(r, c)` of `11 · M_+^{lo}|_{S₁₄}`. -/
private def k13S14MLoInt (r c : Fin 14) : ℤ :=
  11 * (if r = c then 4 else 0) + 11 * k13S14Adj r c - 2 * (if c = 0 then 1 else 2)

/-- Integer projection `P_hi` onto `span{k0, 1_{H₁}, 1_{H₂}, 1_{H₃}}` via coordinates `(5, 8, 10, 12)`. -/
private def k13PHiInt (r c : Fin 14) : ℤ :=
  (if c = 5 then k13KerHi0 r else 0) + (if c = 8 then k13KerHi1 r else 0) +
  (if c = 10 then k13KerHi2 r else 0) + (if c = 12 then k13KerHi3 r else 0)

/-- Integer projection `P_lo` onto `span{[-3, 1⁷, 0⁶]}` via coordinate `5`. -/
private def k13PLoInt (r c : Fin 14) : ℤ :=
  if c = 5 then k13KerLo0 r else 0

/-- Exact integer left-inverse `L_hi` satisfying `L_hi · (9 M_+^{hi}) = 180 (I - P_hi)`. -/
private def k13LHiInt (r c : Fin 14) : ℤ :=
  let row : Array ℤ := match r.val with
    | 0  => #[78, 46, 42, 42, 42, 0, 40, 40, 0, 4, 0, 4, 0, 4]
    | 1  => #[23, 26, 12, 12, 12, 0, 10, 10, 0, 4, 0, 4, 0, 4]
    | 2  => #[21, 12, 22, 10, 10, 0, 10, 10, 0, 4, 0, 0, 0, 0]
    | 3  => #[21, 12, 10, 22, 10, 0, 10, 10, 0, 0, 0, 4, 0, 0]
    | 4  => #[21, 12, 10, 10, 22, 0, 10, 10, 0, 0, 0, 0, 0, 4]
    | 5  => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    | 6  => #[20, 10, 10, 10, 10, 0, 20, 10, 0, 0, 0, 0, 0, 0]
    | 7  => #[20, 10, 10, 10, 10, 0, 10, 20, 0, 0, 0, 0, 0, 0]
    | 8  => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    | 9  => #[2, 4, 4, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]
    | 10 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    | 11 => #[2, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0]
    | 12 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    | _  => #[2, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 8]
  row.getD c.val 0

/-- Exact integer left-inverse `L_lo` satisfying `L_lo · (11 M_+^{lo}) = 9240 (I - P_lo)`. -/
private def k13LLoInt (r c : Fin 14) : ℤ :=
  let row : Array ℤ := match r.val with
    | 0  => #[932, -600, -536, -536, -536, 0, -504, -504, 80, 80, 80, 80, 80, 80]
    | 1  => #[-300, 408, 192, 192, 192, 0, 168, 168, -60, -60, -60, -60, -60, -60]
    | 2  => #[-268, 192, 352, 172, 172, 0, 168, 168, -40, -40, -10, -10, -10, -10]
    | 3  => #[-268, 192, 172, 352, 172, 0, 168, 168, -10, -10, -40, -40, -10, -10]
    | 4  => #[-268, 192, 172, 172, 352, 0, 168, 168, -10, -10, -10, -10, -40, -40]
    | 5  => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    | 6  => #[-252, 168, 168, 168, 168, 0, 336, 168, 0, 0, 0, 0, 0, 0]
    | 7  => #[-252, 168, 168, 168, 168, 0, 168, 336, 0, 0, 0, 0, 0, 0]
    | 8  => #[40, -60, -40, -10, -10, 0, 0, 0, 310, -110, 25, 25, 25, 25]
    | 9  => #[40, -60, -40, -10, -10, 0, 0, 0, -110, 310, 25, 25, 25, 25]
    | 10 => #[40, -60, -10, -40, -10, 0, 0, 0, 25, 25, 310, -110, 25, 25]
    | 11 => #[40, -60, -10, -40, -10, 0, 0, 0, 25, 25, -110, 310, 25, 25]
    | 12 => #[40, -60, -10, -10, -40, 0, 0, 0, 25, 25, 25, 25, 310, -110]
    | _  => #[40, -60, -10, -10, -40, 0, 0, 0, 25, 25, 25, 25, -110, 310]
  row.getD c.val 0

private lemma k13S14MHiMat_eq_cast (r c : Fin 14) :
    k13S14MHiMat r c = (k13S14MHiInt r c : ℚ) := by
  dsimp only [k13S14MHiMat, k13S14MHiInt]
  split_ifs <;> push_cast <;> ring

private lemma k13S14MLoMat_eq_cast (r c : Fin 14) :
    k13S14MLoMat r c = (k13S14MLoInt r c : ℚ) := by
  dsimp only [k13S14MLoMat, k13S14MLoInt]
  split_ifs <;> push_cast <;> ring

private lemma k13LHi_mul_MHi : ∀ r c : Fin 14,
    ∑ k : Fin 14, k13LHiInt r k * k13S14MHiInt k c =
      180 * ((if r = c then (1 : ℤ) else 0) - k13PHiInt r c) := by
  decide

private lemma k13LLo_mul_MLo : ∀ r c : Fin 14,
    ∑ k : Fin 14, k13LLoInt r k * k13S14MLoInt k c =
      9240 * ((if r = c then (1 : ℤ) else 0) - k13PLoInt r c) := by
  decide

private lemma k13MHiInt_vec0 : ∀ r : Fin 14, ∑ c : Fin 14, k13S14MHiInt r c * k13KerHi0 c = 0 := by decide
private lemma k13MHiInt_vec1 : ∀ r : Fin 14, ∑ c : Fin 14, k13S14MHiInt r c * k13KerHi1 c = 0 := by decide
private lemma k13MHiInt_vec2 : ∀ r : Fin 14, ∑ c : Fin 14, k13S14MHiInt r c * k13KerHi2 c = 0 := by decide
private lemma k13MHiInt_vec3 : ∀ r : Fin 14, ∑ c : Fin 14, k13S14MHiInt r c * k13KerHi3 c = 0 := by decide
private lemma k13MLoInt_vec0 : ∀ r : Fin 14, ∑ c : Fin 14, k13S14MLoInt r c * k13KerLo0 c = 0 := by decide

private lemma k13S14MHiMat_mulVec_eq (y : Fin 14 → ℚ) (r : Fin 14) :
    (k13S14MHiMat *ᵥ y) r =
      9 * (3 * y r - ∑ c : Fin 14, (k13S14Adj r c : ℚ) * y c) + k13S14Sum y := by
  simp only [Matrix.mulVec, dotProduct, k13S14MHiMat, k13S14Sum]
  simp_rw [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum]
  have hdiag : (∑ c : Fin 14, (if r = c then (3 : ℚ) else 0) * y c) = 3 * y r := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro c _ hcr; simp [hcr.symm]
    · intro hr; exact (hr (Finset.mem_univ _)).elim
  rw [hdiag]; ring

private lemma k13S14MLoMat_mulVec_eq (y : Fin 14 → ℚ) (r : Fin 14) :
    (k13S14MLoMat *ᵥ y) r =
      11 * (4 * y r + ∑ c : Fin 14, (k13S14Adj r c : ℚ) * y c) - 2 * k13S14Sum y := by
  simp only [Matrix.mulVec, dotProduct, k13S14MLoMat, k13S14Sum]
  simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]
  have hdiag : (∑ c : Fin 14, (if r = c then (4 : ℚ) else 0) * y c) = 4 * y r := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro c _ hcr; simp [hcr.symm]
    · intro hr; exact (hr (Finset.mem_univ _)).elim
  rw [hdiag]; ring

private lemma k13_s14_mhi_kernel_rat_iff (y : Fin 14 → ℚ) :
    k13S14MHiMat *ᵥ y = 0 ↔
      y = fun r => y 5 * (k13KerHi0 r : ℚ) + y 8 * (k13KerHi1 r : ℚ) +
                   y 10 * (k13KerHi2 r : ℚ) + y 12 * (k13KerHi3 r : ℚ) := by
  constructor
  · intro h
    funext r
    have hL : ∑ k : Fin 14, (k13LHiInt r k : ℚ) * (k13S14MHiMat *ᵥ y) k = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [congrFun h k, Pi.zero_apply, mul_zero]
    have hswap : ∑ k : Fin 14, (k13LHiInt r k : ℚ) * (k13S14MHiMat *ᵥ y) k =
        ∑ c : Fin 14, (∑ k : Fin 14, (k13LHiInt r k : ℚ) * k13S14MHiMat k c) * y c := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hswap] at hL
    have hcoef : ∀ c : Fin 14, (∑ k : Fin 14, (k13LHiInt r k : ℚ) * k13S14MHiMat k c) =
        180 * ((if r = c then (1 : ℚ) else 0) - (k13PHiInt r c : ℚ)) := by
      intro c
      have hq : ((∑ k : Fin 14, k13LHiInt r k * k13S14MHiInt k c : ℤ) : ℚ) =
          ((180 * ((if r = c then (1 : ℤ) else 0) - k13PHiInt r c) : ℤ) : ℚ) :=
        congrArg (Int.cast : ℤ → ℚ) (k13LHi_mul_MHi r c)
      simpa [k13S14MHiMat_eq_cast, Int.cast_sum, Int.cast_mul, Int.cast_sub, apply_ite] using hq
    simp_rw [hcoef] at hL
    have hproj : (∑ c : Fin 14, 180 * ((if r = c then (1 : ℚ) else 0) - (k13PHiInt r c : ℚ)) * y c) =
        180 * (y r - (y 5 * (k13KerHi0 r : ℚ) + y 8 * (k13KerHi1 r : ℚ) +
                      y 10 * (k13KerHi2 r : ℚ) + y 12 * (k13KerHi3 r : ℚ))) := by
      have hpt : ∀ c : Fin 14,
          180 * ((if r = c then (1 : ℚ) else 0) - (k13PHiInt r c : ℚ)) * y c =
          180 * ((if r = c then y c else 0) -
            ((if c = 5 then (k13KerHi0 r : ℚ) * y c else 0) +
             (if c = 8 then (k13KerHi1 r : ℚ) * y c else 0) +
             (if c = 10 then (k13KerHi2 r : ℚ) * y c else 0) +
             (if c = 12 then (k13KerHi3 r : ℚ) * y c else 0))) := by
        intro c
        dsimp only [k13PHiInt]
        split_ifs <;> push_cast <;> ring
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hI : (∑ c : Fin 14, if r = c then y c else 0) = y r := by simp
      have h5 : (∑ c : Fin 14, if c = 5 then (k13KerHi0 r : ℚ) * y c else 0) =
          (k13KerHi0 r : ℚ) * y 5 := by simp
      have h8 : (∑ c : Fin 14, if c = 8 then (k13KerHi1 r : ℚ) * y c else 0) =
          (k13KerHi1 r : ℚ) * y 8 := by simp
      have h10 : (∑ c : Fin 14, if c = 10 then (k13KerHi2 r : ℚ) * y c else 0) =
          (k13KerHi2 r : ℚ) * y 10 := by simp
      have h12 : (∑ c : Fin 14, if c = 12 then (k13KerHi3 r : ℚ) * y c else 0) =
          (k13KerHi3 r : ℚ) * y 12 := by simp
      rw [hI, h5, h8, h10, h12]; ring
    rw [hproj] at hL
    linarith
  · intro hy
    funext r
    rw [hy]
    simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    have hv : ∀ (k : Fin 14 → ℤ), (∑ c : Fin 14, k13S14MHiInt r c * k c = 0) →
        ∀ s : ℚ, ∑ c : Fin 14, k13S14MHiMat r c * (s * (k c : ℚ)) = 0 := by
      intro k hk s
      have h1 : ∑ c : Fin 14, k13S14MHiMat r c * (s * (k c : ℚ)) =
          s * ∑ c : Fin 14, (k13S14MHiInt r c : ℚ) * (k c : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by rw [k13S14MHiMat_eq_cast]; ring
      have h2 : ∑ c : Fin 14, (k13S14MHiInt r c : ℚ) * (k c : ℚ) = 0 := by
        have hq : ((∑ c : Fin 14, k13S14MHiInt r c * k c : ℤ) : ℚ) = 0 := by rw [hk]; norm_num
        simpa [Int.cast_sum, Int.cast_mul] using hq
      rw [h1, h2, mul_zero]
    rw [hv k13KerHi0 (k13MHiInt_vec0 r), hv k13KerHi1 (k13MHiInt_vec1 r),
        hv k13KerHi2 (k13MHiInt_vec2 r), hv k13KerHi3 (k13MHiInt_vec3 r)]
    norm_num

private lemma k13_s14_mlo_kernel_rat_iff (y : Fin 14 → ℚ) :
    k13S14MLoMat *ᵥ y = 0 ↔ y = fun r => y 5 * (k13KerLo0 r : ℚ) := by
  constructor
  · intro h
    funext r
    have hL : ∑ k : Fin 14, (k13LLoInt r k : ℚ) * (k13S14MLoMat *ᵥ y) k = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [congrFun h k, Pi.zero_apply, mul_zero]
    have hswap : ∑ k : Fin 14, (k13LLoInt r k : ℚ) * (k13S14MLoMat *ᵥ y) k =
        ∑ c : Fin 14, (∑ k : Fin 14, (k13LLoInt r k : ℚ) * k13S14MLoMat k c) * y c := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hswap] at hL
    have hcoef : ∀ c : Fin 14, (∑ k : Fin 14, (k13LLoInt r k : ℚ) * k13S14MLoMat k c) =
        9240 * ((if r = c then (1 : ℚ) else 0) - (k13PLoInt r c : ℚ)) := by
      intro c
      have hq : ((∑ k : Fin 14, k13LLoInt r k * k13S14MLoInt k c : ℤ) : ℚ) =
          ((9240 * ((if r = c then (1 : ℤ) else 0) - k13PLoInt r c) : ℤ) : ℚ) :=
        congrArg (Int.cast : ℤ → ℚ) (k13LLo_mul_MLo r c)
      simpa [k13S14MLoMat_eq_cast, Int.cast_sum, Int.cast_mul, Int.cast_sub, apply_ite] using hq
    simp_rw [hcoef] at hL
    have hproj : (∑ c : Fin 14, 9240 * ((if r = c then (1 : ℚ) else 0) - (k13PLoInt r c : ℚ)) * y c) =
        9240 * (y r - y 5 * (k13KerLo0 r : ℚ)) := by
      have hpt : ∀ c : Fin 14,
          9240 * ((if r = c then (1 : ℚ) else 0) - (k13PLoInt r c : ℚ)) * y c =
          9240 * ((if r = c then y c else 0) -
            (if c = 5 then (k13KerLo0 r : ℚ) * y c else 0)) := by
        intro c
        dsimp only [k13PLoInt]
        split_ifs <;> push_cast <;> ring
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hI : (∑ c : Fin 14, if r = c then y c else 0) = y r := by simp
      have h5 : (∑ c : Fin 14, if c = 5 then (k13KerLo0 r : ℚ) * y c else 0) =
          (k13KerLo0 r : ℚ) * y 5 := by simp
      rw [hI, h5]; ring
    rw [hproj] at hL
    linarith
  · intro hy
    funext r
    rw [hy]
    simp only [Matrix.mulVec, dotProduct]
    have h1 : ∑ c : Fin 14, k13S14MLoMat r c * (y 5 * (k13KerLo0 c : ℚ)) =
        y 5 * ∑ c : Fin 14, (k13S14MLoInt r c : ℚ) * (k13KerLo0 c : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by rw [k13S14MLoMat_eq_cast]; ring
    have h2 : ∑ c : Fin 14, (k13S14MLoInt r c : ℚ) * (k13KerLo0 c : ℚ) = 0 := by
      have hq : ((∑ c : Fin 14, k13S14MLoInt r c * k13KerLo0 c : ℤ) : ℚ) = 0 := by
        rw [k13MLoInt_vec0 r]; norm_num
      simpa [Int.cast_sum, Int.cast_mul] using hq
    rw [h1, h2, mul_zero]; rfl

/-- **Pure-`ℤ` Exact Kernel Classification of `M_+^{hi}|_{S₁₄}` (`4`-Basis Decomposition):**
An integer vector `y : Fin 14 → ℤ` lies in `ker(M_+^{hi}|_{S₁₄})` iff it is the exact integer
linear combination `y 5 · k0 + y 8 · 1_{H₁} + y 10 · 1_{H₂} + y 12 · 1_{H₃}`. -/
theorem k13_s14_mhi_kernel_iff (y : Fin 14 → ℤ) :
    (∀ r : Fin 14, k13S14MHiRow y r = 0) ↔
      y = fun r => y 5 * k13KerHi0 r + y 8 * k13KerHi1 r +
                   y 10 * k13KerHi2 r + y 12 * k13KerHi3 r := by
  let yq : Fin 14 → ℚ := fun r => (y r : ℚ)
  have hcast : (∀ r : Fin 14, k13S14MHiRow y r = 0) ↔ k13S14MHiMat *ᵥ yq = 0 := by
    constructor
    · intro h
      funext r
      rw [k13S14MHiMat_mulVec_eq]
      have h0 : ((k13S14MHiRow y r : ℤ) : ℚ) = 0 := by rw [h r]; norm_num
      simpa [k13S14MHiRow, k13S14Sum, yq] using h0
    · intro h r
      have hr : (k13S14MHiMat *ᵥ yq) r = 0 := congrFun h r
      rw [k13S14MHiMat_mulVec_eq] at hr
      have hcast_eq : ((k13S14MHiRow y r : ℤ) : ℚ) = (0 : ℤ) := by
        simpa [k13S14MHiRow, k13S14Sum, yq] using hr
      exact Int.cast_injective hcast_eq
  rw [hcast, k13_s14_mhi_kernel_rat_iff yq]
  constructor
  · intro h
    funext r
    have hr := congrFun h r
    refine Int.cast_injective (α := ℚ) ?_
    push_cast
    exact hr
  · intro h
    funext r
    have hr := congrFun h r
    have hq : ((y r : ℤ) : ℚ) =
        ((y 5 * k13KerHi0 r + y 8 * k13KerHi1 r + y 10 * k13KerHi2 r + y 12 * k13KerHi3 r : ℤ) : ℚ) :=
      congrArg (Int.cast : ℤ → ℚ) hr
    simpa [yq] using hq

/-- **Pure-`ℤ` Exact Kernel Classification of `M_+^{lo}|_{S₁₄}` (`1`-Basis Decomposition):**
An integer vector `y : Fin 14 → ℤ` lies in `ker(M_+^{lo}|_{S₁₄})` iff `y = y 5 · [-3, 1⁷, 0⁶]`. -/
theorem k13_s14_mlo_kernel_iff (y : Fin 14 → ℤ) :
    (∀ r : Fin 14, k13S14MLoRow y r = 0) ↔ y = fun r => y 5 * k13KerLo0 r := by
  let yq : Fin 14 → ℚ := fun r => (y r : ℚ)
  have hcast : (∀ r : Fin 14, k13S14MLoRow y r = 0) ↔ k13S14MLoMat *ᵥ yq = 0 := by
    constructor
    · intro h
      funext r
      rw [k13S14MLoMat_mulVec_eq]
      have h0 : ((k13S14MLoRow y r : ℤ) : ℚ) = 0 := by rw [h r]; norm_num
      simpa [k13S14MLoRow, k13S14Sum, yq] using h0
    · intro h r
      have hr : (k13S14MLoMat *ᵥ yq) r = 0 := congrFun h r
      rw [k13S14MLoMat_mulVec_eq] at hr
      have hcast_eq : ((k13S14MLoRow y r : ℤ) : ℚ) = (0 : ℤ) := by
        simpa [k13S14MLoRow, k13S14Sum, yq] using hr
      exact Int.cast_injective hcast_eq
  rw [hcast, k13_s14_mlo_kernel_rat_iff yq]
  constructor
  · intro h
    funext r
    have hr := congrFun h r
    refine Int.cast_injective (α := ℚ) ?_
    push_cast
    exact hr
  · intro h
    funext r
    have hr := congrFun h r
    have hq : ((y r : ℤ) : ℚ) = ((y 5 * k13KerLo0 r : ℤ) : ℚ) := congrArg (Int.cast : ℤ → ℚ) hr
    simpa [yq] using hq

/-- **Exact `ℚ`-Kernel Dimensions on `K_{1,3}` `S₁₄` (`dim ker(M_+^{hi}) = 4`, `dim ker(M_+^{lo}) = 1`):**
Matches `verify_wave29.py` (`rank = 10, nullity = 4` and `rank = 13, nullity = 1`). -/
theorem k13_s14_finrank_ker_mhi_and_mlo :
    Module.finrank ℚ (LinearMap.ker k13S14MHiMat.mulVecLin) = 4 ∧
    Module.finrank ℚ (LinearMap.ker k13S14MLoMat.mulVecLin) = 1 := by
  let eHi : (Fin 4 → ℚ) ≃ₗ[ℚ] LinearMap.ker k13S14MHiMat.mulVecLin :=
    { toFun := fun c =>
        ⟨fun r => c 0 * (k13KerHi0 r : ℚ) + c 1 * (k13KerHi1 r : ℚ) +
                  c 2 * (k13KerHi2 r : ℚ) + c 3 * (k13KerHi3 r : ℚ), by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, k13_s14_mhi_kernel_rat_iff]
          funext r
          simp [k13KerHi0, k13KerHi1, k13KerHi2, k13KerHi3]⟩
      map_add' := fun a b => by ext r; dsimp; ring
      map_smul' := fun s a => by ext r; dsimp; ring
      invFun := fun y => ![y.1 5, y.1 8, y.1 10, y.1 12]
      left_inv := fun c => by
        funext i
        fin_cases i <;> simp [k13KerHi0, k13KerHi1, k13KerHi2, k13KerHi3]
      right_inv := fun y => by
        apply Subtype.ext
        have hy : k13S14MHiMat *ᵥ y.1 = 0 := y.2
        exact ((k13_s14_mhi_kernel_rat_iff y.1).mp hy).symm }
  let eLo : (Fin 1 → ℚ) ≃ₗ[ℚ] LinearMap.ker k13S14MLoMat.mulVecLin :=
    { toFun := fun c =>
        ⟨fun r => c 0 * (k13KerLo0 r : ℚ), by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, k13_s14_mlo_kernel_rat_iff]
          funext r
          simp [k13KerLo0]⟩
      map_add' := fun a b => by ext r; dsimp; ring
      map_smul' := fun s a => by ext r; dsimp; ring
      invFun := fun y => ![y.1 5]
      left_inv := fun c => by
        funext i
        fin_cases i; simp [k13KerLo0]
      right_inv := fun y => by
        apply Subtype.ext
        have hy : k13S14MLoMat *ᵥ y.1 = 0 := y.2
        exact ((k13_s14_mlo_kernel_rat_iff y.1).mp hy).symm }
  exact ⟨by simp [← eHi.finrank_eq],
         by simp [← eLo.finrank_eq]⟩

end K13S14Kernel

/-! ### Section 3: `S₁₄` Embedding, Global `99`-Vertex Kernel Lift, and Single-Spoke `orbitQ` Law -/

section S14LiftAndSpoke

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

/-- Lift a `14`-coordinate `S₁₄` vector `y : Fin 14 → ℤ` to a `t`-invariant `99`-vertex function
supported on `{v₀} ∪ N(v₀) ∪ SO_{01} ∪ SO_{02} ∪ SO_{03}`. -/
noncomputable def k13S14Lift (F : InvolutionFrame G t) (y : Fin 14 → ℤ) (v : V) : ℤ :=
  (if v = F.v₀ then y 0 else 0) +
  (∑ i : Fin 7, if v = F.edge i false ∨ v = F.edge i true then y ⟨1 + i.val, by omega⟩ else 0) +
  (∑ u : Fin 6, if v ∈ orbitSet F ⟨u.val, by omega⟩ then y ⟨8 + u.val, by omega⟩ else 0)

private lemma k13S14Lift_linear (F : InvolutionFrame G t) (a b : ℤ) (y₁ y₂ : Fin 14 → ℤ) (v : V) :
    k13S14Lift F (fun r => a * y₁ r + b * y₂ r) v =
      a * k13S14Lift F y₁ v + b * k13S14Lift F y₂ v := by
  dsimp only [k13S14Lift]
  have h0 : (if v = F.v₀ then a * y₁ 0 + b * y₂ 0 else 0) =
      a * (if v = F.v₀ then y₁ 0 else 0) + b * (if v = F.v₀ then y₂ 0 else 0) := by
    split_ifs <;> ring
  have h1 : (∑ i : Fin 7, if v = F.edge i false ∨ v = F.edge i true
        then a * y₁ ⟨1 + i.val, by omega⟩ + b * y₂ ⟨1 + i.val, by omega⟩ else 0) =
      a * (∑ i : Fin 7, if v = F.edge i false ∨ v = F.edge i true
        then y₁ ⟨1 + i.val, by omega⟩ else 0) +
      b * (∑ i : Fin 7, if v = F.edge i false ∨ v = F.edge i true
        then y₂ ⟨1 + i.val, by omega⟩ else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> ring
  have h2 : (∑ u : Fin 6, if v ∈ orbitSet F ⟨u.val, by omega⟩
        then a * y₁ ⟨8 + u.val, by omega⟩ + b * y₂ ⟨8 + u.val, by omega⟩ else 0) =
      a * (∑ u : Fin 6, if v ∈ orbitSet F ⟨u.val, by omega⟩
        then y₁ ⟨8 + u.val, by omega⟩ else 0) +
      b * (∑ u : Fin 6, if v ∈ orbitSet F ⟨u.val, by omega⟩
        then y₂ ⟨8 + u.val, by omega⟩ else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_; split_ifs <;> ring
  rw [h0, h1, h2]; ring

private lemma k13S14Lift_v0 (F : InvolutionFrame G t) (y : Fin 14 → ℤ) :
    k13S14Lift F y F.v₀ = y 0 := by
  dsimp only [k13S14Lift]
  have h1 : (∑ i : Fin 7, if F.v₀ = F.edge i false ∨ F.v₀ = F.edge i true
      then y ⟨1 + i.val, by omega⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [(F.edge_ne_v0 i false).symm, (F.edge_ne_v0 i true).symm]
  have h2 : (∑ u : Fin 6, if F.v₀ ∈ orbitSet F ⟨u.val, by omega⟩
      then y ⟨8 + u.val, by omega⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun u _ => by
      have hnot : F.v₀ ∉ orbitSet F ⟨u.val, by omega⟩ := fun hm => by
        have hg2 : F.v₀ ∈ gamma2 G F.v₀ := by
          rw [gamma2_eq_biUnion_orbitSet]; exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hm⟩
        simp [gamma2] at hg2
      simp [hnot]
  simp [h1, h2]

private lemma k13S14Lift_edge (F : InvolutionFrame G t) (y : Fin 14 → ℤ) (i : Fin 7) (s : Bool) :
    k13S14Lift F y (F.edge i s) = y ⟨1 + i.val, by omega⟩ := by
  dsimp only [k13S14Lift]
  have h0 : F.edge i s ≠ F.v₀ := F.edge_ne_v0 i s
  have h1 : (∑ k : Fin 7, if F.edge i s = F.edge k false ∨ F.edge i s = F.edge k true
      then y ⟨1 + k.val, by omega⟩ else 0) = y ⟨1 + i.val, by omega⟩ := by
    rw [Finset.sum_eq_single i]
    · cases s <;> simp
    · intro k _ hki
      have hneF : F.edge i s ≠ F.edge k false :=
        F.edge_ne_of_ne (fun h => hki (Prod.mk.inj h).1.symm)
      have hneT : F.edge i s ≠ F.edge k true :=
        F.edge_ne_of_ne (fun h => hki (Prod.mk.inj h).1.symm)
      simp [hneF, hneT]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have h2 : (∑ u : Fin 6, if F.edge i s ∈ orbitSet F ⟨u.val, by omega⟩
      then y ⟨8 + u.val, by omega⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun u _ => by
      have hnot : F.edge i s ∉ orbitSet F ⟨u.val, by omega⟩ := fun hm => by
        have hg2 : F.edge i s ∈ gamma2 G F.v₀ := by
          rw [gamma2_eq_biUnion_orbitSet]; exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hm⟩
        simp [gamma2, SimpleGraph.mem_neighborFinset, F.edge_adj i s] at hg2
      simp [hnot]
  simp [h0, h1, h2]

private lemma k13S14Lift_orb (F : InvolutionFrame G t) (y : Fin 14 → ℤ)
    (w : Fin 42) {x : V} (hx : x ∈ orbitSet F w) :
    k13S14Lift F y x = if hw : w.val < 6 then y ⟨8 + w.val, by omega⟩ else 0 := by
  have hxg2 : x ∈ gamma2 G F.v₀ := by
    rw [gamma2_eq_biUnion_orbitSet]; exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, hx⟩
  simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
    SimpleGraph.mem_neighborFinset, true_and] at hxg2
  push Not at hxg2
  dsimp only [k13S14Lift]
  have h1 : (∑ k : Fin 7, if x = F.edge k false ∨ x = F.edge k true
      then y ⟨1 + k.val, by omega⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      have hneF : x ≠ F.edge k false := fun h => hxg2.2 (h ▸ F.edge_adj k false)
      have hneT : x ≠ F.edge k true := fun h => hxg2.2 (h ▸ F.edge_adj k true)
      simp [hneF, hneT]
  simp only [hxg2.1, ↓reduceIte, h1, add_zero, zero_add]
  by_cases hw : w.val < 6
  · simp only [hw, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨w.val, hw⟩ : Fin 6)]
    · simp [hx]
    · intro u _ hu
      have hne : (⟨u.val, by omega⟩ : Fin 42) ≠ w := fun heq => by
        apply hu
        apply Fin.ext
        exact congrArg (Fin.val : Fin 42 → ℕ) heq
      have hnot : x ∉ orbitSet F ⟨u.val, by omega⟩ :=
        Finset.disjoint_left.mp (orbitSet_pairwiseDisjoint F
          (Finset.mem_coe.mpr (Finset.mem_univ w))
          (Finset.mem_coe.mpr (Finset.mem_univ _)) hne.symm) hx
      simp [hnot]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simp only [hw, ↓reduceDIte]
    refine Finset.sum_eq_zero fun u _ => ?_
    have hne : (⟨u.val, by omega⟩ : Fin 42) ≠ w := fun heq => by
      have hval : u.val = w.val := congrArg Fin.val heq
      have hult : u.val < 6 := u.isLt
      omega
    have hnot : x ∉ orbitSet F ⟨u.val, by omega⟩ :=
      Finset.disjoint_left.mp (orbitSet_pairwiseDisjoint F
        (Finset.mem_coe.mpr (Finset.mem_univ w))
        (Finset.mem_coe.mpr (Finset.mem_univ _)) hne.symm) hx
    simp [hnot]

private lemma k13S14Lift_kerHi0 (F : InvolutionFrame G t) (v : V) :
    k13S14Lift F k13KerHi0 v = if v = F.v₀ then 4 else if G.Adj F.v₀ v then 1 else 0 := by
  by_cases hv0 : v = F.v₀
  · subst hv0; rw [k13S14Lift_v0]; simp [k13KerHi0]
  · by_cases hadj : G.Adj F.v₀ v
    · have hv_mem : v ∈ Finset.univ.image (Function.uncurry F.edge) := by
        rw [← F.neighborFinset_v0_eq]; exact (SimpleGraph.mem_neighborFinset G _ _).mpr hadj
      obtain ⟨⟨i, s⟩, _, rfl⟩ := Finset.mem_image.mp hv_mem
      dsimp only [Function.uncurry] at hv0 hadj ⊢
      rw [k13S14Lift_edge]; simp [hv0, hadj, k13KerHi0]; omega
    · have hvg2 : v ∈ gamma2 G F.v₀ := by
        simp [gamma2, SimpleGraph.mem_neighborFinset, hv0, hadj]
      rw [gamma2_eq_biUnion_orbitSet, Finset.mem_biUnion] at hvg2
      obtain ⟨w, _, hvw⟩ := hvg2
      rw [k13S14Lift_orb F k13KerHi0 w hvw]
      simp only [hv0, hadj, ↓reduceIte]
      split_ifs with hw
      · dsimp only [k13KerHi0]; split_ifs <;> omega
      · rfl

private lemma k13S14Lift_kerLo0 (F : InvolutionFrame G t) (v : V) :
    k13S14Lift F k13KerLo0 v = if v = F.v₀ then -3 else if G.Adj F.v₀ v then 1 else 0 := by
  by_cases hv0 : v = F.v₀
  · subst hv0; rw [k13S14Lift_v0]; simp [k13KerLo0]
  · by_cases hadj : G.Adj F.v₀ v
    · have hv_mem : v ∈ Finset.univ.image (Function.uncurry F.edge) := by
        rw [← F.neighborFinset_v0_eq]; exact (SimpleGraph.mem_neighborFinset G _ _).mpr hadj
      obtain ⟨⟨i, s⟩, _, rfl⟩ := Finset.mem_image.mp hv_mem
      dsimp only [Function.uncurry] at hv0 hadj ⊢
      rw [k13S14Lift_edge]; simp [hv0, hadj, k13KerLo0]; omega
    · have hvg2 : v ∈ gamma2 G F.v₀ := by
        simp [gamma2, SimpleGraph.mem_neighborFinset, hv0, hadj]
      rw [gamma2_eq_biUnion_orbitSet, Finset.mem_biUnion] at hvg2
      obtain ⟨w, _, hvw⟩ := hvg2
      rw [k13S14Lift_orb F k13KerLo0 w hvw]
      simp only [hv0, hadj, ↓reduceIte]
      split_ifs with hw
      · dsimp only [k13KerLo0]; split_ifs <;> omega
      · rfl

private lemma k13KerHi_spoke_edge_eq (k : Fin 3) (i : Fin 7) :
    (match k.val with | 0 => k13KerHi1 | 1 => k13KerHi2 | _ => k13KerHi3) ⟨1 + i.val, by omega⟩ =
      if i = 0 ∨ i = ⟨k.val + 1, by omega⟩ then 1 else 0 := by
  revert k i; decide

private lemma k13KerHi_spoke_orb_eq (k : Fin 3) (w : Fin 6) :
    (match k.val with | 0 => k13KerHi1 | 1 => k13KerHi2 | _ => k13KerHi3) ⟨8 + w.val, by omega⟩ =
      if (⟨w.val, by omega⟩ : Fin 42) = ⟨2 * k.val, by omega⟩ ∨
         (⟨w.val, by omega⟩ : Fin 42) = ⟨2 * k.val + 1, by omega⟩ then 1 else 0 := by
  revert k w; decide

private lemma k13S14Lift_kerHi_spoke (F : InvolutionFrame G t) (k : Fin 3) (v : V) :
    let y : Fin 14 → ℤ := match k.val with | 0 => k13KerHi1 | 1 => k13KerHi2 | _ => k13KerHi3
    k13S14Lift F y v = if v ∈ candH F 0 ⟨k.val + 1, by omega⟩ then 1 else 0 := by
  intro y
  let l : Fin 7 := ⟨k.val + 1, by omega⟩
  change k13S14Lift F y v = if v ∈ candH F 0 l then 1 else 0
  have h0l : (0 : Fin 7) ≠ l := by dsimp only [l]; fin_cases k <;> decide
  have hSO_eq : sameOrbit F 0 l ∪ oppOrbit F 0 l =
      orbitSet F ⟨2 * k.val, by omega⟩ ∪ orbitSet F ⟨2 * k.val + 1, by omega⟩ := by
    have h0 : orbitSet F ⟨2 * k.val, by omega⟩ = sameOrbit F 0 l := by
      rw [orbitSet_eq_orbitSetPair]
      fin_cases k <;> rfl
    have h1 : orbitSet F ⟨2 * k.val + 1, by omega⟩ = oppOrbit F 0 l := by
      rw [orbitSet_eq_orbitSetPair]
      fin_cases k <;> rfl
    rw [h0, h1]
  by_cases hv0 : v = F.v₀
  · subst hv0; rw [k13S14Lift_v0]
    have hmem : F.v₀ ∈ candH F 0 l := by simp [candH]
    simp only [hmem, ↓reduceIte]
    dsimp only [y]; fin_cases k <;> decide
  · by_cases hadj : G.Adj F.v₀ v
    · have hv_mem : v ∈ Finset.univ.image (Function.uncurry F.edge) := by
        rw [← F.neighborFinset_v0_eq]; exact (SimpleGraph.mem_neighborFinset G _ _).mpr hadj
      obtain ⟨⟨i, s⟩, _, rfl⟩ := Finset.mem_image.mp hv_mem
      dsimp only [Function.uncurry] at hv0 hadj ⊢
      rw [k13S14Lift_edge]
      have hmem_iff : F.edge i s ∈ candH F 0 l ↔ i = 0 ∨ i = l := by
        simp only [candH, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (((h | h | h | h | h) | hS) | hO)
          · exact (F.edge_ne_v0 i s h).elim
          · exact Or.inl (Prod.mk.inj (F.edge_inj h)).1
          · exact Or.inl (Prod.mk.inj (F.edge_inj h)).1
          · exact Or.inr (Prod.mk.inj (F.edge_inj h)).1
          · exact Or.inr (Prod.mk.inj (F.edge_inj h)).1
          · exfalso
            have hg2 : F.edge i s ∈ gamma2 G F.v₀ := by
              simp only [sameOrbit, Finset.mem_insert, Finset.mem_singleton] at hS
              rcases hS with h | h <;> rw [h] <;> exact zVert_mem_gamma2 F h0l _ _
            simp [gamma2, SimpleGraph.mem_neighborFinset, hadj] at hg2
          · exfalso
            have hg2 : F.edge i s ∈ gamma2 G F.v₀ := by
              simp only [oppOrbit, Finset.mem_insert, Finset.mem_singleton] at hO
              rcases hO with h | h <;> rw [h] <;> exact zVert_mem_gamma2 F h0l _ _
            simp [gamma2, SimpleGraph.mem_neighborFinset, hadj] at hg2
        · rintro (rfl | rfl) <;> cases s <;> simp
      simp only [hmem_iff]
      exact k13KerHi_spoke_edge_eq k i
    · have hvg2 : v ∈ gamma2 G F.v₀ := by
        simp [gamma2, SimpleGraph.mem_neighborFinset, hv0, hadj]
      rw [gamma2_eq_biUnion_orbitSet, Finset.mem_biUnion] at hvg2
      obtain ⟨w, _, hvw⟩ := hvg2
      rw [k13S14Lift_orb F y w hvw]
      have hmem_iff : v ∈ candH F 0 l ↔
          w = ⟨2 * k.val, by omega⟩ ∨ w = ⟨2 * k.val + 1, by omega⟩ := by
        have hcand : candH F 0 l =
            {F.v₀, F.edge 0 false, F.edge 0 true, F.edge l false, F.edge l true} ∪
              (sameOrbit F 0 l ∪ oppOrbit F 0 l) := by
          ext z; simp [candH, Finset.mem_union]
        rw [hcand, hSO_eq, Finset.mem_union, Finset.mem_union]
        have hnotB : v ∉ ({F.v₀, F.edge 0 false, F.edge 0 true, F.edge l false, F.edge l true} :
            Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hv0, fun h => hadj (h ▸ F.edge_adj 0 false), fun h => hadj (h ▸ F.edge_adj 0 true),
            fun h => hadj (h ▸ F.edge_adj l false), fun h => hadj (h ▸ F.edge_adj l true)⟩
        simp only [hnotB, false_or]
        constructor
        · rintro (h | h)
          · left
            by_contra hne
            exact Finset.disjoint_left.mp (orbitSet_pairwiseDisjoint F
              (Finset.mem_coe.mpr (Finset.mem_univ w))
              (Finset.mem_coe.mpr (Finset.mem_univ _)) hne) hvw h
          · right
            by_contra hne
            exact Finset.disjoint_left.mp (orbitSet_pairwiseDisjoint F
              (Finset.mem_coe.mpr (Finset.mem_univ w))
              (Finset.mem_coe.mpr (Finset.mem_univ _)) hne) hvw h
        · rintro (rfl | rfl)
          · exact Or.inl hvw
          · exact Or.inr hvw
      simp only [hmem_iff]
      by_cases hw : w.val < 6
      · simp only [hw, ↓reduceDIte]
        exact k13KerHi_spoke_orb_eq k ⟨w.val, hw⟩
      · simp only [hw, ↓reduceDIte]
        have hne0 : w ≠ ⟨2 * k.val, by omega⟩ := fun h => hw (by rw [h]; dsimp; omega)
        have hne1 : w ≠ ⟨2 * k.val + 1, by omega⟩ := fun h => hw (by rw [h]; dsimp; omega)
        simp [hne0, hne1]

private lemma k13S14Lift_neighborSum_outer (F : InvolutionFrame G t) (y : Fin 14 → ℤ)
    (w : Fin 42) :
    ∑ u ∈ G.neighborFinset (orbitRep F w), k13S14Lift F y u =
      y ⟨1 + (orbitI w).val, by omega⟩ + y ⟨1 + (orbitJ w).val, by omega⟩ +
      ∑ u : Fin 6, orbitQ F ⟨u.val, by omega⟩ w * y ⟨8 + u.val, by omega⟩ := by
  set x := orbitRep F w
  have hx_g2 : x ∈ gamma2 G F.v₀ := orbitRep_mem_gamma2 F w
  have hx_not_v0 : ¬ G.Adj x F.v₀ := by
    simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset, true_and] at hx_g2
    push Not at hx_g2; exact fun h => hx_g2.2 h.symm
  have huniv : (Finset.univ : Finset V) = insert F.v₀ (G.neighborFinset F.v₀) ∪ gamma2 G F.v₀ := by
    ext z; simp [gamma2]
  have hpart : G.neighborFinset x =
      (G.neighborFinset x ∩ G.neighborFinset F.v₀) ∪ (G.neighborFinset x ∩ gamma2 G F.v₀) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    constructor
    · intro hxz
      by_cases hzv0 : G.Adj F.v₀ z
      · exact Or.inl ⟨hxz, hzv0⟩
      · right; refine ⟨hxz, ?_⟩
        simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset, true_and, not_or]
        exact ⟨fun h => hx_not_v0 (h ▸ hxz), hzv0⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint (G.neighborFinset x ∩ G.neighborFinset F.v₀)
      (G.neighborFinset x ∩ gamma2 G F.v₀) := by
    refine Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right ?_
    rw [Finset.disjoint_left]
    intro z hzN hzg2
    simp [gamma2, hzN] at hzg2
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj]
  -- Part 1: neighbors in `N(v₀)` are `{edge (orbitI w) false, edge (orbitJ w) (orbitSide w)}`
  have hN0_eq : G.neighborFinset x ∩ G.neighborFinset F.v₀ =
      {F.edge (orbitI w) false, F.edge (orbitJ w) (orbitSide w)} :=
    zVert_neighbors_in_N0 F (orbitI_ne_orbitJ w) false (orbitSide w)
  have hpart1 : ∑ u ∈ G.neighborFinset x ∩ G.neighborFinset F.v₀, k13S14Lift F y u =
      y ⟨1 + (orbitI w).val, by omega⟩ + y ⟨1 + (orbitJ w).val, by omega⟩ := by
    rw [hN0_eq, Finset.sum_pair
      (F.edge_ne_of_ne (fun h => orbitI_ne_orbitJ w (Prod.mk.inj h).1)),
      k13S14Lift_edge, k13S14Lift_edge]
  -- Part 2: neighbors in `Γ₂(v₀)` grouped by `orbitSet F v` (`v : Fin 42`), nonzero only for `v < 6`
  have hpart2 : ∑ u ∈ G.neighborFinset x ∩ gamma2 G F.v₀, k13S14Lift F y u =
      ∑ u : Fin 6, orbitQ F ⟨u.val, by omega⟩ w * y ⟨8 + u.val, by omega⟩ := by
    rw [gamma2_eq_biUnion_orbitSet, Finset.inter_biUnion]
    have hdisj_v : ((Finset.univ : Finset (Fin 42)) : Set (Fin 42)).PairwiseDisjoint
        (fun v => G.neighborFinset x ∩ orbitSet F v) := fun a _ b _ hab =>
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
        (orbitSet_pairwiseDisjoint F (Finset.mem_coe.mpr (Finset.mem_univ a))
          (Finset.mem_coe.mpr (Finset.mem_univ b)) hab)
    rw [Finset.sum_biUnion hdisj_v]
    have hterm : ∀ v : Fin 42, ∑ z ∈ G.neighborFinset x ∩ orbitSet F v, k13S14Lift F y z =
        if hv : v.val < 6 then orbitQ F v w * y ⟨8 + v.val, by omega⟩ else 0 := by
      intro v
      have hconst : ∑ z ∈ G.neighborFinset x ∩ orbitSet F v, k13S14Lift F y z =
          ∑ _z ∈ G.neighborFinset x ∩ orbitSet F v,
            (if hv : v.val < 6 then y ⟨8 + v.val, by omega⟩ else 0) :=
        Finset.sum_congr rfl fun z hz => k13S14Lift_orb F y v (Finset.mem_inter.mp hz).2
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      by_cases hv : v.val < 6
      · simp only [hv, ↓reduceDIte]
        have hq : ((G.neighborFinset x ∩ orbitSet F v).card : ℤ) = orbitQ F v w := by
          rw [orbitQ_symm]; rfl
        rw [hq]
      · simp [hv]
    simp_rw [hterm]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun v : Fin 42 => v.val < 6))
      (fun v _ hv => by
        have hnot : ¬ v.val < 6 := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hnot])]
    refine Finset.sum_bij (fun (v : Fin 42) hv => ⟨v.val, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) h)
    · intro u _
      exact ⟨⟨u.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩, rfl⟩
    · intro v hv
      have hlt : v.val < 6 := (Finset.mem_filter.mp hv).2
      simp [hlt]
  rw [hpart1, hpart2]

/-- **Exact `S₁₄ → 99v` Global Kernel-Lift Theorem on ANY `K_{1,3}` Involution Frame:**
For ANY Conway-99 involution frame `F` carrying `K_{1,3}` (`IsQ2Pair F 0 1`, `IsQ2Pair F 0 2`,
`IsQ2Pair F 0 3`) and ANY `y : Fin 14 → ℤ`:
1. If `y ∈ ker(M_+^{hi}|_{S₁₄})`, then `f = k13S14Lift F y` satisfies `M₋ f = 0` on **ALL `99`
   vertices**, and at every outer `Γ₂`-orbit `w : Fin 42` (`6 ≤ w.val`):
   `9 * (y (1 + orbitI w) + y (1 + orbitJ w) + ∑_{u < 6} Q(u, w) * y (8 + u)) = k13S14Sum y`.
2. If `y ∈ ker(M_+^{lo}|_{S₁₄})`, then `f = k13S14Lift F y` satisfies `M₊ f = 0` on **ALL `99`
   vertices**, and at every outer `Γ₂`-orbit `w : Fin 42` (`6 ≤ w.val`):
   `11 * (y (1 + orbitI w) + y (1 + orbitJ w) + ∑_{u < 6} Q(u, w) * y (8 + u)) = 2 * k13S14Sum y`. -/
theorem k13_s14_global_kernel_lift (F : InvolutionFrame G t)
    (h01 : IsQ2Pair F 0 1) (h02 : IsQ2Pair F 0 2) (h03 : IsQ2Pair F 0 3) (y : Fin 14 → ℤ) :
    ((∀ r : Fin 14, k13S14MHiRow y r = 0) →
      (∀ v : V, 9 * (3 * k13S14Lift F y v - ∑ u ∈ G.neighborFinset v, k13S14Lift F y u) +
        k13S14Sum y = 0) ∧
      (∀ w : Fin 42, 6 ≤ w.val →
        9 * (y ⟨1 + (orbitI w).val, by omega⟩ + y ⟨1 + (orbitJ w).val, by omega⟩ +
          ∑ u : Fin 6, orbitQ F ⟨u.val, by omega⟩ w * y ⟨8 + u.val, by omega⟩) =
        k13S14Sum y)) ∧
    ((∀ r : Fin 14, k13S14MLoRow y r = 0) →
      (∀ v : V, 11 * (4 * k13S14Lift F y v + ∑ u ∈ G.neighborFinset v, k13S14Lift F y u) =
        2 * k13S14Sum y) ∧
      (∀ w : Fin 42, 6 ≤ w.val →
        11 * (y ⟨1 + (orbitI w).val, by omega⟩ + y ⟨1 + (orbitJ w).val, by omega⟩ +
          ∑ u : Fin 6, orbitQ F ⟨u.val, by omega⟩ w * y ⟨8 + u.val, by omega⟩) =
        2 * k13S14Sum y)) := by
  have hL23_1 : IsInducedL23 G (candH F 0 1) := (isInducedL23_candH_of_q2 F (by decide) h01).1
  have hL23_2 : IsInducedL23 G (candH F 0 2) := (isInducedL23_candH_of_q2 F (by decide) h02).1
  have hL23_3 : IsInducedL23 G (candH F 0 3) := (isInducedL23_candH_of_q2 F (by decide) h03).1
  have hK0 := conway99_closedNbhd_mminus_mplus_kernels F.hG F.v₀
  have hK1 := conway99_mminus_indicator_fourReg9 F.hG hL23_1.card_eq hL23_1.deg
  have hK2 := conway99_mminus_indicator_fourReg9 F.hG hL23_2.card_eq hL23_2.deg
  have hK3 := conway99_mminus_indicator_fourReg9 F.hG hL23_3.card_eq hL23_3.deg
  -- Basis-vector lift equations
  have heq0 : ∀ v : V, 9 * (3 * k13S14Lift F k13KerHi0 v -
      ∑ u ∈ G.neighborFinset v, k13S14Lift F k13KerHi0 u) + 18 = 0 := fun v => by
    simp_rw [k13S14Lift_kerHi0]; exact hK0.2.1 v
  have heq1 : ∀ v : V, 9 * (3 * k13S14Lift F k13KerHi1 v -
      ∑ u ∈ G.neighborFinset v, k13S14Lift F k13KerHi1 u) + 9 = 0 := fun v => by
    simp_rw [show ∀ z, k13S14Lift F k13KerHi1 z = if z ∈ candH F 0 1 then 1 else 0 from
      fun z => k13S14Lift_kerHi_spoke F 0 z]
    exact hK1.2.1 v
  have heq2 : ∀ v : V, 9 * (3 * k13S14Lift F k13KerHi2 v -
      ∑ u ∈ G.neighborFinset v, k13S14Lift F k13KerHi2 u) + 9 = 0 := fun v => by
    simp_rw [show ∀ z, k13S14Lift F k13KerHi2 z = if z ∈ candH F 0 2 then 1 else 0 from
      fun z => k13S14Lift_kerHi_spoke F 1 z]
    exact hK2.2.1 v
  have heq3 : ∀ v : V, 9 * (3 * k13S14Lift F k13KerHi3 v -
      ∑ u ∈ G.neighborFinset v, k13S14Lift F k13KerHi3 u) + 9 = 0 := fun v => by
    simp_rw [show ∀ z, k13S14Lift F k13KerHi3 z = if z ∈ candH F 0 3 then 1 else 0 from
      fun z => k13S14Lift_kerHi_spoke F 2 z]
    exact hK3.2.1 v
  have heqLo : ∀ v : V, 11 * (4 * k13S14Lift F k13KerLo0 v +
      ∑ u ∈ G.neighborFinset v, k13S14Lift F k13KerLo0 u) = 22 := fun v => by
    simp_rw [k13S14Lift_kerLo0]; exact hK0.2.2.2 v
  constructor
  · intro hhi
    have hy := (k13_s14_mhi_kernel_iff y).mp hhi
    have hsum_y : k13S14Sum y = 18 * y 5 + 9 * y 8 + 9 * y 10 + 9 * y 12 := by
      conv_lhs => rw [hy]
      simp [k13S14Sum, Fin.sum_univ_succ, k13KerHi0, k13KerHi1, k13KerHi2, k13KerHi3]; ring
    have hlin : ∀ z : V, k13S14Lift F y z =
        y 5 * k13S14Lift F k13KerHi0 z + y 8 * k13S14Lift F k13KerHi1 z +
        y 10 * k13S14Lift F k13KerHi2 z + y 12 * k13S14Lift F k13KerHi3 z := by
      intro z
      conv_lhs => rw [hy]
      have hA := k13S14Lift_linear F (y 5) (y 8) k13KerHi0 k13KerHi1 z
      have hB := k13S14Lift_linear F (y 10) (y 12) k13KerHi2 k13KerHi3 z
      have hC := k13S14Lift_linear F 1 1
        (fun r => y 5 * k13KerHi0 r + y 8 * k13KerHi1 r)
        (fun r => y 10 * k13KerHi2 r + y 12 * k13KerHi3 r) z
      have hfun : (fun r => y 5 * k13KerHi0 r + y 8 * k13KerHi1 r +
          y 10 * k13KerHi2 r + y 12 * k13KerHi3 r) =
          (fun r => 1 * (y 5 * k13KerHi0 r + y 8 * k13KerHi1 r) +
                    1 * (y 10 * k13KerHi2 r + y 12 * k13KerHi3 r)) := by
        funext r; ring
      rw [hfun, hC, hA, hB]; ring
    have hglob : ∀ v : V, 9 * (3 * k13S14Lift F y v - ∑ u ∈ G.neighborFinset v, k13S14Lift F y u) +
        k13S14Sum y = 0 := by
      intro v
      rw [hlin v, hsum_y]
      simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h0 := congrArg (y 5 * ·) (heq0 v)
      have h1 := congrArg (y 8 * ·) (heq1 v)
      have h2 := congrArg (y 10 * ·) (heq2 v)
      have h3 := congrArg (y 12 * ·) (heq3 v)
      linarith
    refine ⟨hglob, fun w hw => ?_⟩
    have hv := hglob (orbitRep F w)
    have hval0 : k13S14Lift F y (orbitRep F w) = 0 := by
      rw [k13S14Lift_orb F y w (by simp [orbitSet])]
      have hnot : ¬ w.val < 6 := by omega
      simp [hnot]
    rw [hval0, k13S14Lift_neighborSum_outer] at hv
    linarith
  · intro hlo
    have hy := (k13_s14_mlo_kernel_iff y).mp hlo
    have hsum_y : k13S14Sum y = 11 * y 5 := by
      conv_lhs => rw [hy]
      simp [k13S14Sum, Fin.sum_univ_succ, k13KerLo0]; ring
    have hlin : ∀ z : V, k13S14Lift F y z = y 5 * k13S14Lift F k13KerLo0 z := by
      intro z
      conv_lhs => rw [hy]
      have hA := k13S14Lift_linear F (y 5) 0 k13KerLo0 k13KerLo0 z
      have hfun : (fun r => y 5 * k13KerLo0 r) = (fun r => y 5 * k13KerLo0 r + 0 * k13KerLo0 r) := by
        funext r; ring
      rw [hfun, hA]; ring
    have hglob : ∀ v : V, 11 * (4 * k13S14Lift F y v + ∑ u ∈ G.neighborFinset v, k13S14Lift F y u) =
        2 * k13S14Sum y := by
      intro v
      rw [hlin v, hsum_y]
      simp_rw [hlin, ← Finset.mul_sum]
      have h0 := congrArg (y 5 * ·) (heqLo v)
      linarith
    refine ⟨hglob, fun w hw => ?_⟩
    have hv := hglob (orbitRep F w)
    have hval0 : k13S14Lift F y (orbitRep F w) = 0 := by
      rw [k13S14Lift_orb F y w (by simp [orbitSet])]
      have hnot : ¬ w.val < 6 := by omega
      simp [hnot]
    rw [hval0, k13S14Lift_neighborSum_outer] at hv
    linarith

private lemma orbitSet_orbitIdxUnord (F : InvolutionFrame G t) {i j : Fin 7} (hij : i ≠ j)
    (s : Bool) :
    orbitSet F (orbitIdxUnord i j s) = orbitSetPair F i j s := by
  rw [orbitSet_eq_orbitSetPair]
  dsimp only [orbitIdxUnord]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    have htab := orbitTable_orbitIdx hlt s
    have hi : orbitI (orbitIdx i j s) = i := congrArg Prod.fst htab
    have hj : orbitJ (orbitIdx i j s) = j := congrArg (fun p => p.2.1) htab
    have hs : orbitSide (orbitIdx i j s) = s := congrArg (fun p => p.2.2) htab
    rw [hi, hj, hs]
  · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
    simp only [hnot, ↓reduceIte]
    have htab := orbitTable_orbitIdx hgt s
    have hi : orbitI (orbitIdx j i s) = j := congrArg Prod.fst htab
    have hj : orbitJ (orbitIdx j i s) = i := congrArg (fun p => p.2.1) htab
    have hs : orbitSide (orbitIdx j i s) = s := congrArg (fun p => p.2.2) htab
    rw [hi, hj, hs, orbitSetPair_comm F hij.symm s]

private lemma orbitTouch_orbitIdxUnord {i j : Fin 7} (hij : i ≠ j) (s : Bool) (k : Fin 7) :
    orbitTouch k (orbitIdxUnord i j s) = true ↔ k = i ∨ k = j := by
  dsimp only [orbitIdxUnord]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · simp only [hlt, ↓reduceIte, orbitTouch_iff]
    have htab := orbitTable_orbitIdx hlt s
    have hi : orbitI (orbitIdx i j s) = i := congrArg Prod.fst htab
    have hj : orbitJ (orbitIdx i j s) = j := congrArg (fun p => p.2.1) htab
    rw [hi, hj]; exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
  · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
    simp only [hnot, ↓reduceIte, orbitTouch_iff]
    have htab := orbitTable_orbitIdx hgt s
    have hi : orbitI (orbitIdx j i s) = j := congrArg Prod.fst htab
    have hj : orbitJ (orbitIdx j i s) = i := congrArg (fun p => p.2.1) htab
    rw [hi, hj, or_comm]; exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩

private lemma orbitIdxUnord_false_ne_true {i j : Fin 7} (hij : i ≠ j) :
    orbitIdxUnord i j false ≠ orbitIdxUnord i j true := by
  intro h
  dsimp only [orbitIdxUnord] at h
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · simp only [hlt, ↓reduceIte] at h
    have h1 := orbitTable_orbitIdx hlt false
    have h2 := orbitTable_orbitIdx hlt true
    rw [h] at h1; rw [h1] at h2; simp at h2
  · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
    simp only [hnot, ↓reduceIte] at h
    have h1 := orbitTable_orbitIdx hgt false
    have h2 := orbitTable_orbitIdx hgt true
    rw [h] at h1; rw [h1] at h2; simp at h2

private lemma orbit_eq_idxUnord_of_touch_both {i j : Fin 7} (hij : i ≠ j) (w : Fin 42)
    (hi : orbitTouch i w = true) (hj : orbitTouch j w = true) :
    w = orbitIdxUnord i j false ∨ w = orbitIdxUnord i j true := by
  rw [orbitTouch_iff] at hi hj
  have hlt := orbitI_lt_orbitJ w
  dsimp only [orbitIdxUnord]
  rcases hi with hI | hJ <;> rcases hj with hI' | hJ'
  · exact (hij (hI.symm.trans hI')).elim
  · have hij_lt : i < j := hI ▸ hJ' ▸ hlt
    simp only [hij_lt, ↓reduceIte]
    cases hs : orbitSide w
    · left; rw [← hI, ← hJ', ← hs, orbitIdx_orbitTable]
    · right; rw [← hI, ← hJ', ← hs, orbitIdx_orbitTable]
  · have hji_lt : j < i := hI' ▸ hJ ▸ hlt
    have hnot : ¬ i < j := not_lt.mpr (le_of_lt hji_lt)
    simp only [hnot, ↓reduceIte]
    cases hs : orbitSide w
    · left; rw [← hI', ← hJ, ← hs, orbitIdx_orbitTable]
    · right; rw [← hI', ← hJ, ← hs, orbitIdx_orbitTable]
  · exact (hij (hJ.symm.trans hJ')).elim

/-- **General Single-Spoke `M₋ 1_{H_{c,l}} = 0` Orbit-Sum Law:**
For **ANY** Conway-99 involution frame `F`, **ANY** distinct `c ≠ l : Fin 7` with
`IsQ2Pair F c l`, and **ANY** `Γ₂`-orbit `w : Fin 42` outside `{S_{c,l}, O_{c,l}}`, the spectral
kernel lift `conway99_mminus_indicator_fourReg9` on `H_{c,l} = candH F c l` gives:
- `Q(S_{c,l}, w) + Q(O_{c,l}, w) = 1` if `w` is disjoint from `{c, l}`;
- `Q(S_{c,l}, w) + Q(O_{c,l}, w) = 0` if `w` touches `c` or `l`. -/
theorem k13_spoke_orbitQ_eq (F : InvolutionFrame G t) {c l : Fin 7} (hcl : c ≠ l)
    (hq : IsQ2Pair F c l) (w : Fin 42)
    (hw0 : w ≠ orbitIdxUnord c l false) (hw1 : w ≠ orbitIdxUnord c l true) :
    orbitQNat F (orbitIdxUnord c l false) w + orbitQNat F (orbitIdxUnord c l true) w =
      if !orbitTouch c w && !orbitTouch l w then 1 else 0 := by
  let u0 := orbitIdxUnord c l false
  let u1 := orbitIdxUnord c l true
  let H := candH F c l
  have hL23 : IsInducedL23 G H := (isInducedL23_candH_of_q2 F hcl hq).1
  have hdeg1 := (conway99_mminus_indicator_fourReg9 F.hG hL23.card_eq hL23.deg).2.2
  set x := orbitRep F w
  have hx_g2 : x ∈ gamma2 G F.v₀ := orbitRep_mem_gamma2 F w
  have hx_g2_props : x ≠ F.v₀ ∧ ¬ G.Adj F.v₀ x := by
    have hm := hx_g2
    simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset, true_and] at hm
    push Not at hm; exact hm
  let B : Finset V := {F.v₀, F.edge c false, F.edge c true, F.edge l false, F.edge l true}
  have hSO_eq : sameOrbit F c l ∪ oppOrbit F c l = orbitSet F u0 ∪ orbitSet F u1 := by
    rw [orbitSet_orbitIdxUnord F hcl false, orbitSet_orbitIdxUnord F hcl true]
    rfl
  have hH_eq : H = B ∪ (orbitSet F u0 ∪ orbitSet F u1) := by
    ext z; simp [H, candH, B, ← hSO_eq, Finset.mem_union]
  have hdisj_BSO : Disjoint B (orbitSet F u0 ∪ orbitSet F u1) := by
    rw [Finset.disjoint_left]
    intro z hzB hzSO
    have hzg2 : z ∈ gamma2 G F.v₀ := by
      rw [gamma2_eq_biUnion_orbitSet]
      rcases Finset.mem_union.mp hzSO with h | h
      · exact Finset.mem_biUnion.mpr ⟨u0, Finset.mem_univ _, h⟩
      · exact Finset.mem_biUnion.mpr ⟨u1, Finset.mem_univ _, h⟩
    simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset, true_and, not_or] at hzg2
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hzB
    rcases hzB with rfl | rfl | rfl | rfl | rfl
    · exact hzg2.1 rfl
    · exact hzg2.2 (F.edge_adj c false)
    · exact hzg2.2 (F.edge_adj c true)
    · exact hzg2.2 (F.edge_adj l false)
    · exact hzg2.2 (F.edge_adj l true)
  have hdisj_01 : Disjoint (orbitSet F u0) (orbitSet F u1) :=
    orbitSet_pairwiseDisjoint F (Finset.mem_coe.mpr (Finset.mem_univ u0))
      (Finset.mem_coe.mpr (Finset.mem_univ u1)) (orbitIdxUnord_false_ne_true hcl)
  have hx_notH : x ∉ H := by
    rw [hH_eq, Finset.mem_union, Finset.mem_union]
    rintro (hxB | hx0 | hx1)
    · simp only [B, Finset.mem_insert, Finset.mem_singleton] at hxB
      rcases hxB with h | h | h | h | h
      · exact hx_g2_props.1 h
      · exact hx_g2_props.2 (h ▸ F.edge_adj c false)
      · exact hx_g2_props.2 (h ▸ F.edge_adj c true)
      · exact hx_g2_props.2 (h ▸ F.edge_adj l false)
      · exact hx_g2_props.2 (h ▸ F.edge_adj l true)
    · exact Finset.disjoint_left.mp (orbitSet_pairwiseDisjoint F
        (Finset.mem_coe.mpr (Finset.mem_univ w))
        (Finset.mem_coe.mpr (Finset.mem_univ u0)) hw0) (by simp [x, orbitSet]) hx0
    · exact Finset.disjoint_left.mp (orbitSet_pairwiseDisjoint F
        (Finset.mem_coe.mpr (Finset.mem_univ w))
        (Finset.mem_coe.mpr (Finset.mem_univ u1)) hw1) (by simp [x, orbitSet]) hx1
  have htot1 : (G.neighborFinset x ∩ H).card = 1 := hdeg1 x hx_notH
  have hsplit : (G.neighborFinset x ∩ B).card +
      (orbitQNat F u0 w + orbitQNat F u1 w) = 1 := by
    rw [orbitQNat_symm F u0 w, orbitQNat_symm F u1 w]
    dsimp only [orbitQNat]
    have hd1 : Disjoint (G.neighborFinset x ∩ B)
        (G.neighborFinset x ∩ (orbitSet F u0 ∪ orbitSet F u1)) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_BSO
    have hd2 : Disjoint (G.neighborFinset x ∩ orbitSet F u0)
        (G.neighborFinset x ∩ orbitSet F u1) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_01
    rw [← Finset.card_union_of_disjoint hd2, ← Finset.inter_union_distrib_left,
        ← Finset.card_union_of_disjoint hd1, ← Finset.inter_union_distrib_left,
        ← hH_eq, htot1]
  have hN0_x : G.neighborFinset x ∩ G.neighborFinset F.v₀ =
      {F.edge (orbitI w) false, F.edge (orbitJ w) (orbitSide w)} :=
    zVert_neighbors_in_N0 F (orbitI_ne_orbitJ w) false (orbitSide w)
  by_cases htc : orbitTouch c w = true
  · have hpos : 0 < (G.neighborFinset x ∩ B).card := by
      rw [Finset.card_pos]
      rw [orbitTouch_iff] at htc
      rcases htc with hi | hj
      · refine ⟨F.edge (orbitI w) false, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · have hm : F.edge (orbitI w) false ∈ G.neighborFinset x ∩ G.neighborFinset F.v₀ := by
            rw [hN0_x]; simp
          exact (Finset.mem_inter.mp hm).1
        · rw [hi]; simp [B]
      · refine ⟨F.edge (orbitJ w) (orbitSide w), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · have hm : F.edge (orbitJ w) (orbitSide w) ∈ G.neighborFinset x ∩ G.neighborFinset F.v₀ := by
            rw [hN0_x]; simp
          exact (Finset.mem_inter.mp hm).1
        · rw [hj]; cases orbitSide w <;> simp [B]
    simp only [htc, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    change orbitQNat F u0 w + orbitQNat F u1 w = 0
    omega
  · by_cases htl : orbitTouch l w = true
    · have hpos : 0 < (G.neighborFinset x ∩ B).card := by
        rw [Finset.card_pos]
        rw [orbitTouch_iff] at htl
        rcases htl with hi | hj
        · refine ⟨F.edge (orbitI w) false, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
          · have hm : F.edge (orbitI w) false ∈ G.neighborFinset x ∩ G.neighborFinset F.v₀ := by
              rw [hN0_x]; simp
            exact (Finset.mem_inter.mp hm).1
          · rw [hi]; simp [B]
        · refine ⟨F.edge (orbitJ w) (orbitSide w), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
          · have hm : F.edge (orbitJ w) (orbitSide w) ∈ G.neighborFinset x ∩ G.neighborFinset F.v₀ := by
              rw [hN0_x]; simp
            exact (Finset.mem_inter.mp hm).1
          · rw [hj]; cases orbitSide w <;> simp [B]
      simp only [htl, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      change orbitQNat F u0 w + orbitQNat F u1 w = 0
      omega
    · have htcf : orbitTouch c w = false := Bool.eq_false_iff.mpr htc
      have htlf : orbitTouch l w = false := Bool.eq_false_iff.mpr htl
      have hemp : G.neighborFinset x ∩ B = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hxz, hzB⟩
        have hxz_adj : G.Adj x z := (SimpleGraph.mem_neighborFinset G _ _).mp hxz
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hzB
        rcases hzB with rfl | rfl | rfl | rfl | rfl
        · exact hx_g2_props.2 hxz_adj.symm
        all_goals
          have hm : _ ∈ G.neighborFinset x ∩ G.neighborFinset F.v₀ :=
            Finset.mem_inter.mpr ⟨hxz, (SimpleGraph.mem_neighborFinset G _ _).mpr (F.edge_adj _ _)⟩
          rw [hN0_x] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · have hI := (Prod.mk.inj (F.edge_inj h1)).1
            first
              | exact htc ((orbitTouch_iff c w).mpr (Or.inl hI.symm))
              | exact htl ((orbitTouch_iff l w).mpr (Or.inl hI.symm))
          · have hJ := (Prod.mk.inj (F.edge_inj h2)).1
            first
              | exact htc ((orbitTouch_iff c w).mpr (Or.inr hJ.symm))
              | exact htl ((orbitTouch_iff l w).mpr (Or.inr hJ.symm))
      rw [hemp, Finset.card_empty] at hsplit
      simp only [htcf, htlf, Bool.not_false, Bool.and_self, ↓reduceIte]
      change orbitQNat F u0 w + orbitQNat F u1 w = 1
      omega

end S14LiftAndSpoke

/-! ### Section 4: Wave 29's `90` Exact `K_{1,3}` `M_+` Kernel Equations (`60` Family 1 + `30` Family 2) -/

section K13NinetyClauses

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

/-- Exact RHS `4 - |{i ∈ {1,2,3} : i ∉ pairs(v)}|` of Wave 29's Family 2 equation for `v : Fin 42`. -/
def k13Family2Rhs (v : Fin 42) : ℕ :=
  4 - ((Finset.univ : Finset (Fin 3)).filter fun i =>
    !orbitTouch ⟨i.val + 1, by omega⟩ v).card

private lemma k13_spoke_ne0 (j : Fin 3) : (0 : Fin 7) ≠ ⟨j.val + 1, by omega⟩ := by
  revert j; decide

private lemma k13_spoke_u0_eq (j : Fin 3) :
    (⟨2 * j.val, by omega⟩ : Fin 42) = orbitIdxUnord 0 ⟨j.val + 1, by omega⟩ false := by
  revert j; decide

private lemma k13_spoke_u1_eq (j : Fin 3) :
    (⟨2 * j.val + 1, by omega⟩ : Fin 42) = orbitIdxUnord 0 ⟨j.val + 1, by omega⟩ true := by
  revert j; decide

/-- **Wave-29 Family 1 (`60` Exact-1 `4`-Lit Equations + Zero Equations):**
In ANY Conway-99 involution frame `F` carrying `K_{1,3}` on `(0, 1), (0, 2), (0, 3)`:
for every spoke `i : Fin 3` (`k = i + 1 ∈ {1, 2, 3}`, orbits `u₀ = 2i`, `u₁ = 2i + 1`) and every
outer orbit `w : Fin 42` (`6 ≤ w.val`),
`Q(2i, w) + Q(2i + 1, w) = if (¬ touch(0, w) ∧ ¬ touch(i+1, w)) then 1 else 0`. -/
theorem k13_family1_orbitQ_eq_one (F : InvolutionFrame G t)
    (h01 : IsQ2Pair F 0 1) (h02 : IsQ2Pair F 0 2) (h03 : IsQ2Pair F 0 3)
    (i : Fin 3) (w : Fin 42) (hw : 6 ≤ w.val) :
    let u0 : Fin 42 := ⟨2 * i.val, by omega⟩
    let u1 : Fin 42 := ⟨2 * i.val + 1, by omega⟩
    let k : Fin 7 := ⟨i.val + 1, by omega⟩
    orbitQ F u0 w + orbitQ F u1 w =
      (if !orbitTouch 0 w && !orbitTouch k w then (1 : ℤ) else 0) ∧
    orbitQNat F u0 w + orbitQNat F u1 w =
      (if !orbitTouch 0 w && !orbitTouch k w then 1 else 0) := by
  intro u0 u1 k
  have hnat : orbitQNat F u0 w + orbitQNat F u1 w =
      if !orbitTouch 0 w && !orbitTouch k w then 1 else 0 := by
    have h0k : (0 : Fin 7) ≠ k := k13_spoke_ne0 i
    have hq : IsQ2Pair F 0 k := by dsimp only [k]; fin_cases i <;> assumption
    have hu0 : u0 = orbitIdxUnord 0 k false := k13_spoke_u0_eq i
    have hu1 : u1 = orbitIdxUnord 0 k true := k13_spoke_u1_eq i
    have hw0 : w ≠ orbitIdxUnord 0 k false := by
      rw [← hu0]; intro h; have := congrArg Fin.val h; dsimp [u0] at this; omega
    have hw1 : w ≠ orbitIdxUnord 0 k true := by
      rw [← hu1]; intro h; have := congrArg Fin.val h; dsimp [u1] at this; omega
    rw [hu0, hu1]
    exact k13_spoke_orbitQ_eq F h0k hq w hw0 hw1
  refine ⟨?_, hnat⟩
  dsimp only [orbitQ]
  rw [← Nat.cast_add, hnat]
  split_ifs <;> norm_num

/-- **Wave-29 Family 2 (`30` Exact-`k` `12`-Lit Equations: `RR = 1`, `LR = 2`, `LL = 3`):**
In ANY Conway-99 involution frame `F` carrying `K_{1,3}` on `(0, 1), (0, 2), (0, 3)`:
for every `v : Fin 42` not touching pair `0` (`12 ≤ v.val`, `30` orbits total),
`∑_{u=6}^{11} Q(u, v) = 4 - |{i ∈ {1,2,3} : i ∉ pairs(v)}|`. -/
theorem k13_family2_orbitQ_sum_eq (F : InvolutionFrame G t)
    (h01 : IsQ2Pair F 0 1) (h02 : IsQ2Pair F 0 2) (h03 : IsQ2Pair F 0 3)
    (v : Fin 42) (hv : 12 ≤ v.val) :
    let nDisj : ℕ := ((Finset.univ : Finset (Fin 3)).filter fun i =>
      !orbitTouch ⟨i.val + 1, by omega⟩ v).card
    (∑ u ∈ Finset.univ.filter (fun u : Fin 42 => 6 ≤ u.val ∧ u.val < 12), orbitQ F u v) =
      4 - (nDisj : ℤ) ∧
    (∑ u ∈ Finset.univ.filter (fun u : Fin 42 => 6 ≤ u.val ∧ u.val < 12), orbitQNat F u v) =
      k13Family2Rhs v := by
  intro nDisj
  have hv_not0 : orbitTouch 0 v = false :=
    (by decide : ∀ x : Fin 42, 12 ≤ x.val → orbitTouch 0 x = false) v hv
  have hv6 : 6 ≤ v.val := by omega
  have hcn0 := orbitQ_sum_cn F 0 v
  rw [hv_not0] at hcn0
  simp only [Bool.false_eq_true, ↓reduceIte] at hcn0
  have hT0_eq : (Finset.univ.filter fun u : Fin 42 => orbitTouch 0 u = true) =
      Finset.univ.filter fun u : Fin 42 => u.val < 12 := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (by decide : ∀ x : Fin 42, orbitTouch 0 x = true ↔ x.val < 12) u
  have hsum12 : (∑ u ∈ Finset.univ.filter (fun u : Fin 42 => u.val < 12), orbitQ F u v) = 4 := by
    rw [← hT0_eq]
    have h1 : (∑ u ∈ Finset.univ.filter (fun u : Fin 42 => orbitTouch 0 u = true), orbitQ F u v) =
        ∑ u : Fin 42, if orbitTouch 0 u = true then orbitQ F v u else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> simp [orbitQ_symm]
    rw [h1, hcn0]
  -- Split `{0..11}` into `{0..5}` and `{6..11}`
  have hsplit_set : (Finset.univ.filter fun u : Fin 42 => u.val < 12) =
      (Finset.univ.filter fun u : Fin 42 => u.val < 6) ∪
      (Finset.univ.filter fun u : Fin 42 => 6 ≤ u.val ∧ u.val < 12) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
  have hdisj : Disjoint (Finset.univ.filter fun u : Fin 42 => u.val < 6)
      (Finset.univ.filter fun u : Fin 42 => 6 ≤ u.val ∧ u.val < 12) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  rw [hsplit_set, Finset.sum_union hdisj] at hsum12
  have h05_eq : (Finset.univ.filter fun u : Fin 42 => u.val < 6) =
      ({0, 1, 2, 3, 4, 5} : Finset (Fin 42)) := by decide
  have hsum05 : (∑ u ∈ Finset.univ.filter (fun u : Fin 42 => u.val < 6), orbitQ F u v) =
      (nDisj : ℤ) := by
    rw [h05_eq]
    have hp : (∑ u ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 42)), orbitQ F u v) =
        (orbitQ F 0 v + orbitQ F 1 v) + (orbitQ F 2 v + orbitQ F 3 v) +
        (orbitQ F 4 v + orbitQ F 5 v) := by
      simp [Finset.sum_insert, add_assoc]
    rw [hp]
    have hf0 : orbitQ F 0 v + orbitQ F 1 v = if !orbitTouch 0 v && !orbitTouch 1 v then 1 else 0 :=
      (k13_family1_orbitQ_eq_one F h01 h02 h03 0 v hv6).1
    have hf1 : orbitQ F 2 v + orbitQ F 3 v = if !orbitTouch 0 v && !orbitTouch 2 v then 1 else 0 :=
      (k13_family1_orbitQ_eq_one F h01 h02 h03 1 v hv6).1
    have hf2 : orbitQ F 4 v + orbitQ F 5 v = if !orbitTouch 0 v && !orbitTouch 3 v then 1 else 0 :=
      (k13_family1_orbitQ_eq_one F h01 h02 h03 2 v hv6).1
    rw [hf0, hf1, hf2]
    simp only [hv_not0, Bool.not_false, Bool.true_and]
    have hn : (nDisj : ℤ) =
        (if !orbitTouch 1 v then (1 : ℤ) else 0) +
        (if !orbitTouch 2 v then (1 : ℤ) else 0) +
        (if !orbitTouch 3 v then (1 : ℤ) else 0) := by
      dsimp only [nDisj]
      rw [Finset.card_filter, Nat.cast_sum, Fin.sum_univ_three]
      simp [add_assoc]
    rw [hn]
  have hint_eq : (∑ u ∈ Finset.univ.filter (fun u : Fin 42 => 6 ≤ u.val ∧ u.val < 12), orbitQ F u v) =
      4 - (nDisj : ℤ) := by
    linarith
  refine ⟨hint_eq, ?_⟩
  have hle3 : nDisj ≤ 3 := by
    calc nDisj ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_filter_le _ _
      _ = 3 := by simp
  have hcast : ((∑ u ∈ Finset.univ.filter (fun u : Fin 42 => 6 ≤ u.val ∧ u.val < 12),
      orbitQNat F u v : ℕ) : ℤ) = ((4 - nDisj : ℕ) : ℤ) := by
    rw [Nat.cast_sum, Nat.cast_sub (by omega)]
    simpa [orbitQ] using hint_eq
  exact Int.ofNat.inj hcast

/-- **Exact Combinatorial Counts for Wave 29's `90 = 60 + 30` `K_{1,3}` `M_+` Kernel Clauses:**
- `60` Family-1 pairs `(i, w)` (`20` per spoke `i ∈ {1, 2, 3}`),
- `30` Family-2 orbits `v ∈ {12..41}` with exact RHS histogram `{1: 6 (RR), 2: 18 (LR), 3: 6 (LL)}`,
- and the `6` RHS-`1` orbits are identically `{36..41}` (`RR`). -/
theorem k13_kernel_90_counts :
    ((Finset.univ : Finset (Fin 3 × Fin 42)).filter fun p =>
      6 ≤ p.2.val ∧ !orbitTouch 0 p.2 && !orbitTouch ⟨p.1.val + 1, by omega⟩ p.2).card = 60 ∧
    ((Finset.univ : Finset (Fin 42)).filter fun v => 12 ≤ v.val).card = 30 ∧
    ((Finset.univ : Finset (Fin 42)).filter fun v =>
      12 ≤ v.val ∧ k13Family2Rhs v = 1).card = 6 ∧
    ((Finset.univ : Finset (Fin 42)).filter fun v =>
      12 ≤ v.val ∧ k13Family2Rhs v = 2).card = 18 ∧
    ((Finset.univ : Finset (Fin 42)).filter fun v =>
      12 ≤ v.val ∧ k13Family2Rhs v = 3).card = 6 ∧
    ((Finset.univ : Finset (Fin 42)).filter fun v =>
      12 ≤ v.val ∧ k13Family2Rhs v = 1) =
      (Finset.univ : Finset (Fin 42)).filter fun v => 36 ≤ v.val := by
  have hf1 : ((Finset.univ : Finset (Fin 3 × Fin 42)).filter fun p =>
      6 ≤ p.2.val ∧ !orbitTouch 0 p.2 && !orbitTouch ⟨p.1.val + 1, by omega⟩ p.2).card = 60 := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
    have hc : ∀ i : Fin 3,
        (∑ w : Fin 42, if 6 ≤ w.val ∧ (!orbitTouch 0 w && !orbitTouch ⟨i.val + 1, by omega⟩ w) = true
          then 1 else 0) = 20 := by
      intro i
      fin_cases i <;> decide
    rw [hc 0, hc 1, hc 2]
  refine ⟨hf1, by decide, by decide, by decide, by decide, by decide⟩

end K13NinetyClauses

/-! ### Section 5: Strictly Stronger `RR` Unique-Neighbor Mutex & `1`-Line `3 + 2 = 5 > 4` Proof of `36 / 36` `q₂ = 0` -/

section OneLine36Proof

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

/-- Helper: if a sum of natural numbers over a finset equals `1`, then there is a unique element
with value `1` and all other elements have value `0`. -/
private lemma existsUnique_eq_one_of_sum_eq_one {α : Type*} [DecidableEq α]
    {S : Finset α} {f : α → ℕ} (hsum : ∑ x ∈ S, f x = 1) :
    (∃! x : α, x ∈ S ∧ f x = 1) ∧
    (∀ x ∈ S, f x ≤ 1) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = 1 → f y = 0) := by
  have hle : ∀ x ∈ S, f x ≤ 1 := fun x hx => by
    have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hx
    omega
  have hex : ∃ x ∈ S, f x = 1 := by
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ x ∈ S, f x = 0 := fun x hx => by
      have h1 := hle x hx
      have h2 := hnone x hx
      omega
    have h0 : ∑ x ∈ S, f x = 0 := Finset.sum_eq_zero hall0
    omega
  have hmutex : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = 1 → f y = 0 := by
    intro x hx y hy hxy hfx
    have hpair : f x + f y ≤ ∑ z ∈ S, f z := by
      have hsub : ({x, y} : Finset α) ⊆ S := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hle' := Finset.sum_le_sum_of_subset (f := f) hsub
      rwa [Finset.sum_pair hxy] at hle'
    omega
  obtain ⟨x₀, hx₀S, hx₀1⟩ := hex
  refine ⟨⟨x₀, ⟨hx₀S, hx₀1⟩, fun y ⟨hyS, hfy⟩ => ?_⟩, hle, hmutex⟩
  by_contra hne
  have := hmutex x₀ hx₀S y hyS (Ne.symm hne) hx₀1
  omega

/-- **Strictly Stronger `RR` Unique-Neighbor Mutex & `1`-Line `3 + 2 = 5 > 4` Proof (`{6..11} × {36..41}`):**
For ANY Conway-99 involution frame `F` carrying `K_{1,3}` (`(0, 1), (0, 2), (0, 3)`) and ANY `RR`
orbit `v : Fin 42` (`36 ≤ v.val`):
1. `∑_{u=6}^{11} Q(u, v) = 1`;
2. **Unique `0R`-neighbor mutex:** there is a UNIQUE `u ∈ {6..11}` with `Q(u, v) = 1`, and every
   other `u' ∈ {6..11}` has `Q(u', v) = 0`;
3. **All `36 / 36` `q₂ = 0` exclusions:** every `u ∈ {6..11}` satisfies `Q(u, v) ≤ 1` and
   `¬ IsOrbitQ2 F u v`. -/
theorem k13_rr_unique_0r_neighbor_and_no_q2 (F : InvolutionFrame G t)
    (h01 : IsQ2Pair F 0 1) (h02 : IsQ2Pair F 0 2) (h03 : IsQ2Pair F 0 3)
    (v : Fin 42) (hv : 36 ≤ v.val) :
    (∑ u ∈ Finset.univ.filter (fun u : Fin 42 => 6 ≤ u.val ∧ u.val < 12), orbitQNat F u v) = 1 ∧
    (∃! u : Fin 42, (6 ≤ u.val ∧ u.val < 12) ∧ orbitQNat F u v = 1) ∧
    (∀ u₁ u₂ : Fin 42, 6 ≤ u₁.val → u₁.val < 12 → 6 ≤ u₂.val → u₂.val < 12 →
      u₁ ≠ u₂ → orbitQNat F u₁ v = 1 → orbitQNat F u₂ v = 0) ∧
    (∀ u : Fin 42, 6 ≤ u.val → u.val < 12 → ¬ IsOrbitQ2 F u v ∧ orbitQNat F u v ≤ 1) := by
  have hv12 : 12 ≤ v.val := by omega
  have hrhs1 : k13Family2Rhs v = 1 :=
    (by decide : ∀ x : Fin 42, 36 ≤ x.val → k13Family2Rhs x = 1) v hv
  have hsum1 :
      (∑ u ∈ Finset.univ.filter (fun u : Fin 42 => 6 ≤ u.val ∧ u.val < 12), orbitQNat F u v) = 1 := by
    rw [(k13_family2_orbitQ_sum_eq F h01 h02 h03 v hv12).2, hrhs1]
  obtain ⟨⟨u₀, ⟨hu₀mem, hu₀1⟩, hu₀uniq⟩, hle, hmut⟩ := existsUnique_eq_one_of_sum_eq_one hsum1
  refine ⟨hsum1, ?_, ?_, ?_⟩
  · refine ⟨u₀, ⟨(Finset.mem_filter.mp hu₀mem).2, hu₀1⟩, fun u ⟨hu, hu1⟩ =>
      hu₀uniq u ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, hu1⟩⟩
  · intro u₁ u₂ h1lo h1hi h2lo h2hi hne h1
    exact hmut u₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1lo, h1hi⟩)
      u₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2lo, h2hi⟩) hne h1
  · intro u hulo huhi
    have hle1 : orbitQNat F u v ≤ 1 :=
      hle u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hulo, huhi⟩)
    refine ⟨?_, hle1⟩
    rw [isOrbitQ2_iff_orbitQNat_eq_two]; omega

/-- **Direct `M_+`-Kernel Proof of All `36 / 36` `K_{1,3}`-Global `q₂ = 0` Exclusions:**
Clean conceptual counterpart to `K13Spectral36.k13_global_no_q2_all36` — proved in one line from
the `M₋ 1_{H_i} = 0` kernel sum `∑_{u=6}^{11} Q(u, v) = 1` (`3 + 2 = 5 > 4`), without `42 × 42`
rank-1 dual certificates or `36`-case symmetry transport. -/
theorem k13_mplus_kernel_no_q2_all36 (F : InvolutionFrame G t)
    (h01 : IsQ2Pair F 0 1) (h02 : IsQ2Pair F 0 2) (h03 : IsQ2Pair F 0 3)
    (u v : Fin 42) (hu_lo : 6 ≤ u.val) (hu_hi : u.val < 12) (hv_lo : 36 ≤ v.val) :
    ¬ IsOrbitQ2 F u v ∧ orbitQNat F u v ≤ 1 :=
  (k13_rr_unique_0r_neighbor_and_no_q2 F h01 h02 h03 v hv_lo).2.2.2 u hu_lo hu_hi

private lemma q2_eq_of_mem_orbitSet (F : InvolutionFrame G t) (u : Fin 42) {x : V}
    (hx : x ∈ orbitSet F u) :
    q2 G t x = q2 G t (orbitRep F u) := by
  simp only [orbitSet, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · rfl
  · dsimp only [q2]
    rw [F.ht2, Finset.inter_comm]

/-- **Coordinate-Free `K_{1,3} ⊆ G_{L₂(3)}` Unique-Neighbor Mutex & `36 / 36` `q₂ = 0` Theorem:**
For **ANY** `K_{1,3}` star `(c; l₁, l₂, l₃)` in `l23PairGraph F` with remainder
`R = Fin 7 \ {c, l₁, l₂, l₃}` (`|R| = 3`), and **ANY** `RR` orbit `v = orbitIdxUnord a b sv`
(`a ≠ b ∈ R`):
1. `∑_{u ∈ E(c, R)} Q(u, v) = 1`;
2. **Unique `E(c, R)` neighbor mutex:** `∃! u ∈ E(c, R), Q(u, v) = 1` (and all other `5` orbits
   in `E(c, R)` have `Q = 0`);
3. **All `36 / 36` `q₂ = 0` exclusions:** for every `r ∈ R` and `su : Bool`,
   `q2 G t (zVert F c false r su) ≠ orbitSetPair F a b sv`.
Proved directly from `conway99_mminus_indicator_fourReg9` + `orbitQ_sum_cn` (`3 + 2 = 5 > 4`)
without `InvolutionFrame.relabel` or `36`-case transport. -/
theorem k13_subgraph_kernel_mutex_and_no_q2_all36 (F : InvolutionFrame G t)
    {c l₁ l₂ l₃ : Fin 7}
    (hl12 : l₁ ≠ l₂) (hl13 : l₁ ≠ l₃) (hl23 : l₂ ≠ l₃)
    (he1 : (l23PairGraph F).Adj c l₁)
    (he2 : (l23PairGraph F).Adj c l₂)
    (he3 : (l23PairGraph F).Adj c l₃)
    {a b : Fin 7}
    (ha : a ∉ ({c, l₁, l₂, l₃} : Finset (Fin 7)))
    (hb : b ∉ ({c, l₁, l₂, l₃} : Finset (Fin 7)))
    (hab : a ≠ b) (sv : Bool) :
    let S0R : Finset (Fin 42) := Finset.univ.filter fun u =>
      orbitTouch c u ∧ !orbitTouch l₁ u ∧ !orbitTouch l₂ u ∧ !orbitTouch l₃ u
    let v : Fin 42 := orbitIdxUnord a b sv
    (∑ u ∈ S0R, orbitQNat F u v) = 1 ∧
    (∃! u : Fin 42, u ∈ S0R ∧ orbitQNat F u v = 1) ∧
    (∀ r : Fin 7, r ∉ ({c, l₁, l₂, l₃} : Finset (Fin 7)) → ∀ su : Bool,
      q2 G t (zVert F c false r su) ≠ orbitSetPair F a b sv) := by
  intro S0R v
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  have hv_not : ∀ k : Fin 7, k ≠ a → k ≠ b → orbitTouch k v = false := by
    intro k hka hkb
    refine Bool.eq_false_iff.mpr fun ht => ?_
    rcases (orbitTouch_orbitIdxUnord hab sv k).mp ht with rfl | rfl
    · exact hka rfl
    · exact hkb rfl
  have hvc : orbitTouch c v = false := hv_not c (Ne.symm ha.1) (Ne.symm hb.1)
  have hvl1 : orbitTouch l₁ v = false := hv_not l₁ (Ne.symm ha.2.1) (Ne.symm hb.2.1)
  have hvl2 : orbitTouch l₂ v = false := hv_not l₂ (Ne.symm ha.2.2.1) (Ne.symm hb.2.2.1)
  have hvl3 : orbitTouch l₃ v = false := hv_not l₃ (Ne.symm ha.2.2.2) (Ne.symm hb.2.2.2)
  -- Spoke pairs `P₁, P₂, P₃` on `(c, l₁), (c, l₂), (c, l₃)`
  let P1 : Finset (Fin 42) := {orbitIdxUnord c l₁ false, orbitIdxUnord c l₁ true}
  let P2 : Finset (Fin 42) := {orbitIdxUnord c l₂ false, orbitIdxUnord c l₂ true}
  let P3 : Finset (Fin 42) := {orbitIdxUnord c l₃ false, orbitIdxUnord c l₃ true}
  let Tc : Finset (Fin 42) := Finset.univ.filter fun u => orbitTouch c u = true
  have hsum_Tc : ∑ u ∈ Tc, orbitQNat F u v = 4 := by
    have hcn := orbitQ_sum_cn F c v
    rw [hvc] at hcn
    simp only [Bool.false_eq_true, ↓reduceIte] at hcn
    have hcast : ((∑ u ∈ Tc, orbitQNat F u v : ℕ) : ℤ) = (4 : ℤ) := by
      rw [Nat.cast_sum, ← hcn, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> simp [orbitQ, orbitQNat_symm]
    exact Int.ofNat.inj hcast
  have hspoke_sum : ∀ {l : Fin 7}, c ≠ l → IsQ2Pair F c l → orbitTouch l v = false →
      ∑ u ∈ ({orbitIdxUnord c l false, orbitIdxUnord c l true} : Finset (Fin 42)),
        orbitQNat F u v = 1 := by
    intro l hcl hq hvl
    rw [Finset.sum_pair (orbitIdxUnord_false_ne_true hcl)]
    have hv0 : v ≠ orbitIdxUnord c l false := fun h => by
      have ht : orbitTouch c v = true := h ▸ (orbitTouch_orbitIdxUnord hcl false c).mpr (Or.inl rfl)
      rw [hvc] at ht; simp at ht
    have hv1 : v ≠ orbitIdxUnord c l true := fun h => by
      have ht : orbitTouch c v = true := h ▸ (orbitTouch_orbitIdxUnord hcl true c).mpr (Or.inl rfl)
      rw [hvc] at ht; simp at ht
    rw [k13_spoke_orbitQ_eq F hcl hq v hv0 hv1, hvc, hvl]; rfl
  have hP1_sum : ∑ u ∈ P1, orbitQNat F u v = 1 := hspoke_sum he1.1 he1.2 hvl1
  have hP2_sum : ∑ u ∈ P2, orbitQNat F u v = 1 := hspoke_sum he2.1 he2.2 hvl2
  have hP3_sum : ∑ u ∈ P3, orbitQNat F u v = 1 := hspoke_sum he3.1 he3.2 hvl3
  -- Partition `Tc = P1 ∪ P2 ∪ P3 ∪ S0R` pairwise disjointly
  have hdisj_P : ∀ {l l' : Fin 7}, c ≠ l → c ≠ l' → l ≠ l' →
      Disjoint ({orbitIdxUnord c l false, orbitIdxUnord c l true} : Finset (Fin 42))
               ({orbitIdxUnord c l' false, orbitIdxUnord c l' true} : Finset (Fin 42)) := by
    intro l l' hcl hcl' hll'
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
    have hl : orbitTouch l u = true := by
      rcases hu1 with rfl | rfl <;> exact (orbitTouch_orbitIdxUnord hcl _ l).mpr (Or.inr rfl)
    rcases hu2 with rfl | rfl <;>
      rcases (orbitTouch_orbitIdxUnord hcl' _ l).mp hl with h | h
    all_goals first | exact hcl h.symm | exact hll' h
  have hdisj_P_S : ∀ {l : Fin 7}, c ≠ l →
      (l = l₁ ∨ l = l₂ ∨ l = l₃) →
      Disjoint ({orbitIdxUnord c l false, orbitIdxUnord c l true} : Finset (Fin 42)) S0R := by
    intro l hcl hmem
    rw [Finset.disjoint_left]
    intro u huP huS
    have hl : orbitTouch l u = true := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at huP
      rcases huP with rfl | rfl <;> exact (orbitTouch_orbitIdxUnord hcl _ l).mpr (Or.inr rfl)
    have hS := (Finset.mem_filter.mp huS).2
    rcases hmem with rfl | rfl | rfl <;> simp [hl] at hS
  have hTc_eq : Tc = P1 ∪ (P2 ∪ (P3 ∪ S0R)) := by
    ext u
    simp only [Tc, P1, P2, P3, S0R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro htc
      by_cases h1 : orbitTouch l₁ u = true
      · exact Or.inl (orbit_eq_idxUnord_of_touch_both he1.1 u htc h1)
      · by_cases h2 : orbitTouch l₂ u = true
        · exact Or.inr (Or.inl (orbit_eq_idxUnord_of_touch_both he2.1 u htc h2))
        · by_cases h3 : orbitTouch l₃ u = true
          · exact Or.inr (Or.inr (Or.inl (orbit_eq_idxUnord_of_touch_both he3.1 u htc h3)))
          · exact Or.inr (Or.inr (Or.inr ⟨htc, by simp [Bool.eq_false_iff.mpr h1],
              by simp [Bool.eq_false_iff.mpr h2], by simp [Bool.eq_false_iff.mpr h3]⟩))
    · rintro ((rfl | rfl) | (rfl | rfl) | (rfl | rfl) | hS)
      · exact (orbitTouch_orbitIdxUnord he1.1 false c).mpr (Or.inl rfl)
      · exact (orbitTouch_orbitIdxUnord he1.1 true c).mpr (Or.inl rfl)
      · exact (orbitTouch_orbitIdxUnord he2.1 false c).mpr (Or.inl rfl)
      · exact (orbitTouch_orbitIdxUnord he2.1 true c).mpr (Or.inl rfl)
      · exact (orbitTouch_orbitIdxUnord he3.1 false c).mpr (Or.inl rfl)
      · exact (orbitTouch_orbitIdxUnord he3.1 true c).mpr (Or.inl rfl)
      · exact hS.1
  have hd3S : Disjoint P3 S0R := hdisj_P_S he3.1 (Or.inr (Or.inr rfl))
  have hd2_3S : Disjoint P2 (P3 ∪ S0R) :=
    Finset.disjoint_union_right.mpr ⟨hdisj_P he2.1 he3.1 hl23, hdisj_P_S he2.1 (Or.inr (Or.inl rfl))⟩
  have hd1_23S : Disjoint P1 (P2 ∪ (P3 ∪ S0R)) :=
    Finset.disjoint_union_right.mpr ⟨hdisj_P he1.1 he2.1 hl12,
      Finset.disjoint_union_right.mpr ⟨hdisj_P he1.1 he3.1 hl13, hdisj_P_S he1.1 (Or.inl rfl)⟩⟩
  rw [hTc_eq, Finset.sum_union hd1_23S, Finset.sum_union hd2_3S, Finset.sum_union hd3S,
      hP1_sum, hP2_sum, hP3_sum] at hsum_Tc
  have hsum_S0R : ∑ u ∈ S0R, orbitQNat F u v = 1 := by omega
  obtain ⟨huniq, hle, _⟩ := existsUnique_eq_one_of_sum_eq_one hsum_S0R
  refine ⟨hsum_S0R, huniq, fun r hr su => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  have hcr : c ≠ r := Ne.symm hr.1
  let u : Fin 42 := orbitIdxUnord c r su
  have hu_mem : u ∈ S0R := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (orbitTouch_orbitIdxUnord hcr su c).mpr (Or.inl rfl), ?_, ?_, ?_⟩
    · rw [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr fun ht => by
        rcases (orbitTouch_orbitIdxUnord hcr su l₁).mp ht with h | h
        · exact he1.1 h.symm
        · exact hr.2.1 h.symm
    · rw [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr fun ht => by
        rcases (orbitTouch_orbitIdxUnord hcr su l₂).mp ht with h | h
        · exact he2.1 h.symm
        · exact hr.2.2.1 h.symm
    · rw [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr fun ht => by
        rcases (orbitTouch_orbitIdxUnord hcr su l₃).mp ht with h | h
        · exact he3.1 h.symm
        · exact hr.2.2.2 h.symm
  have hle1 : orbitQNat F u v ≤ 1 := hle u hu_mem
  have hnot_q2 : ¬ IsOrbitQ2 F u v := by
    rw [isOrbitQ2_iff_orbitQNat_eq_two]; omega
  have hz_mem : zVert F c false r su ∈ orbitSet F u := by
    rw [orbitSet_orbitIdxUnord F hcr su]
    cases su <;> simp [orbitSetPair, sameOrbit, oppOrbit]
  have hq2_eq : q2 G t (zVert F c false r su) = q2 G t (orbitRep F u) :=
    q2_eq_of_mem_orbitSet F u hz_mem
  rw [hq2_eq, ← orbitSet_orbitIdxUnord F hab sv]
  exact hnot_q2

end OneLine36Proof

end Graphs.Conway99
