import Graphs.Conway99.G8915Profile

/-!
# Zero-Floating-Point Classification of `g8[915] = L₂(3) − v` Profile 1 (`[40, 6, 32, 13]`)

Building directly on `Graphs.Conway99.G8915Profile`, this module formalizes the Wave-26 `[A6b]`
zero-floating-point, zero-symmetry theorem (`c99_wave26_asym/data/a6b_df7_identities.json` and
`data/a6b_all128_pgraphs_exact_cert.json`, `@verifier PASS`):

**In ANY Conway-99 graph `G = srg(99, 14, 1, 2)` containing NO induced `L₂(3)` subgraph
(`#L₂(3) = 0`) — with ZERO automorphism-group assumption and ZERO floating point — every induced
`H ≅ g8[915] = L₂(3) − v` satisfies:**
1. **Forbidden `P`-edges (`g8915_profile1_forbidden_p_edges`):**
   Across the `6` unique rim-pair vertices `P = {p₀₁, p₂₅, p₀₂, p₁₂, p₀₅, p₁₅}`, all `8` edges
   between `{p₀₁, p₂₅}` and `P_non = {p₀₂, p₁₂, p₀₅, p₁₅}` are forbidden, leaving at most `7`
   allowed edges (`128 = 2⁷` possible `P`-graphs): `a = (p₀₁, p₂₅)` plus the `6` edges on `P_non`
   (`4` `C₄`-edges `b₁, b₂, b₃, b₄` and `2` diagonals `c₁, c₂`).
2. **Exact non-averaged `df = 7` identities (`g8915_profile1_df7_identities`):**
   - `e(W₀, W₀) = |E(P)| − 1` (`dirEdgeCount G W₀ W₀ = 2 * |E(P)| − 2`),
   - `|N(p) ∩ W₀| = 4 + deg_P(p)` for every `p ∈ P`, and
   - `e(W_c, W_c) = 3 + |{e ∈ E(P) sharing c}|` for every rim vertex `c ∈ {0, 1, 2, 5}`.
3. **Pure-`ℤ` Conway-99 Rayleigh inequality (`conway99_rayleigh_seven_mul_eq_sum_sq`,
   `conway99_rayleigh_le_three_int`):**
   Without any matrices, eigenvalues, or floating point, `A² + A = 12 I + 2 J` gives
   `7 · (3 ∑_v f_v² − ∑_{u ~ v} f_v f_u) = ∑_v (3 f_v − ∑_{u ~ v} f_u)² ≥ 0`
   for every `f : V → ℤ` with `∑_v f_v = 0`.
4. **Complete exact-integer classification of all `128 = 2⁷` `P`-graphs
   (`pGraph_mask128_counts`, `pGraph_spec_witnesses_cert`, `g8915_profile1_no_mixed_pnon`,
   `conway99_g8915_pgraph_classification`, `conway99_g8915_w0_inner_edges_le_two`):**
   - `91 / 128` (`23` `Aut(g8[915])`-orbits) are refuted by non-negativity (`|E(P)| = 0 ⇒ 2 e₀₀ = -2`,
     and `90` mixed `C₄`/diagonal masks violate `|N(p) ∩ W_u| = 1 − b − c ≥ 0`).
   - `10 / 128` (`4` `Aut(g8[915])`-orbits, canonical masks `{38, 39, 102, 103}`) are refuted by
     the exact integer witnesses `w ∈ ℤ¹²` supported on `{H[0], W₀, W_0, W_1, W_2, W_5, P}` with
     `3 ‖w‖² − wᵀ A w ∈ {-752776, -3090288, -6716776, -10699640} < 0`.
   - **ONLY `27 / 128` (`11` `Aut(g8[915])`-orbits: `{1, 2, 3, 6, 7, 8, 9, 24, 25, 36, 37}`)
     survive**, proving unconditionally (subsuming the `120`-dps `E[W₀, W₀] ≤ 36/7 < 6` bound)
     that **`|E(P_non)| ≤ 2`**, **`e(W₀, W₀) ∈ {0, 1, 2}`**, and whenever **`e(W₀, W₀) = 2`**,
     both **`p₀₁ ~ p₂₅`** and **`|E(P_non)| = 2`** hold.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: Pure-`ℤ` Conway-99 Rayleigh Inequality (`λ_max(A | 1⊥) ≤ 3`) -/

section Conway99Rayleigh

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Pure-`ℤ` Rayleigh Identity for Conway-99 (`A² + A = 12 I + 2 J`):**
For any `f : V → ℤ` with `∑_v f v = 0`,
`7 * (3 * ∑_v f_v² − ∑_{u ~ v} f_v f_u) = ∑_v (3 f_v − ∑_{u ~ v} f_u)²`. -/
theorem conway99_rayleigh_seven_mul_eq_sum_sq (hG : IsConway99 G) (f : V → ℤ)
    (hsum : ∑ v : V, f v = 0) :
    7 * (3 * (∑ v : V, f v * f v) - ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u) =
      ∑ v : V, (3 * f v - ∑ u ∈ G.neighborFinset v, f u) *
               (3 * f v - ∑ u ∈ G.neighborFinset v, f u) := by
  let Af : V → ℤ := fun v => ∑ u ∈ G.neighborFinset v, f u
  have hcn_int : ∀ x y : V,
      ((G.neighborFinset x ∩ G.neighborFinset y).card : ℤ) =
        2 + (if x = y then 12 else 0) - (if G.Adj x y then 1 else 0) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp only [Finset.inter_self, ↓reduceIte, G.loopless.irrefl]
      rw [hG.srg.deg x]; norm_num
    · by_cases hadj : G.Adj x y
      · simp only [hxy, hadj, ↓reduceIte]
        rw [hG.srg.adj_common hadj]; norm_num
      · simp only [hxy, hadj, ↓reduceIte]
        rw [hG.srg.nonadj_common hxy hadj]; norm_num
  have hAf_sq : ∑ v : V, Af v * Af v =
      12 * (∑ v : V, f v * f v) - ∑ v : V, f v * Af v := by
    have hstep1 : ∑ v : V, Af v * Af v =
        ∑ x : V, ∑ y : V, ((G.neighborFinset x ∩ G.neighborFinset y).card : ℤ) * (f x * f y) := by
      have hexp : ∀ v : V, Af v * Af v =
          ∑ x : V, ∑ y : V, if G.Adj v x ∧ G.Adj v y then f x * f y else 0 := fun v => by
        dsimp only [Af]
        rw [Finset.sum_mul_sum]
        have hrw : ∀ s : Finset V, ∀ g : V → ℤ,
            ∑ x ∈ s, g x = ∑ x : V, if x ∈ s then g x else 0 := fun s g => by
          rw [← Finset.sum_filter]; congr 1; ext x; simp
        rw [hrw]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ G.neighborFinset v
        · simp only [hx, ↓reduceIte]
          rw [hrw]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [SimpleGraph.mem_neighborFinset] at hx ⊢
          by_cases hy : G.Adj v y <;> simp [hx, hy]
        · simp only [hx, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun y _ => ?_
          simp only [SimpleGraph.mem_neighborFinset] at hx
          simp [hx]
      rw [Finset.sum_congr rfl fun v _ => hexp v, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hcard : ∑ v : V, (if G.Adj v x ∧ G.Adj v y then f x * f y else (0 : ℤ)) =
          (((Finset.univ.filter fun v : V => G.Adj v x ∧ G.Adj v y).card : ℕ) : ℤ) * (f x * f y) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hcard]
      congr 3; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
        SimpleGraph.mem_neighborFinset, G.adj_comm]
    rw [hstep1]
    have hsplit : ∀ x y : V,
        ((G.neighborFinset x ∩ G.neighborFinset y).card : ℤ) * (f x * f y) =
          2 * (f x * f y) + (if x = y then 12 * (f x * f y) else 0) -
            (if G.Adj x y then f x * f y else 0) := fun x y => by
      rw [hcn_int x y]
      by_cases h1 : x = y <;> by_cases h2 : G.Adj x y <;> simp [h1, h2] <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hterm1 : ∑ x : V, ∑ y : V, (2 : ℤ) * (f x * f y) = 0 := by
      have : ∑ x : V, ∑ y : V, (2 : ℤ) * (f x * f y) =
          2 * ((∑ x : V, f x) * (∑ y : V, f y)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
      rw [this, hsum]; ring
    have hterm2 : ∑ x : V, ∑ y : V, (if x = y then (12 : ℤ) * (f x * f y) else 0) =
        12 * ∑ x : V, f x * f x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_ite_eq Finset.univ x (fun y => (12 : ℤ) * (f x * f y))]
      simp
    have hterm3 : ∑ x : V, ∑ y : V, (if G.Adj x y then f x * f y else (0 : ℤ)) =
        ∑ x : V, f x * Af x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [Af]
      rw [Finset.mul_sum, ← Finset.sum_filter]
      congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
    rw [hterm1, hterm2, hterm3]; ring
  have hmul : ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u = ∑ v : V, f v * Af v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [Af]; rw [Finset.mul_sum]
  have hquad : ∑ v : V, (3 * f v - Af v) * (3 * f v - Af v) =
      9 * (∑ v : V, f v * f v) - 6 * (∑ v : V, f v * Af v) + ∑ v : V, Af v * Af v := by
    have hpt : ∀ v : V, (3 * f v - Af v) * (3 * f v - Af v) =
        9 * (f v * f v) - 6 * (f v * Af v) + Af v * Af v := fun v => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change 7 * (3 * (∑ v : V, f v * f v) - ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u) =
    ∑ v : V, (3 * f v - Af v) * (3 * f v - Af v)
  rw [hmul, hquad, hAf_sq]
  ring

/-- **Pure-`ℤ` Rayleigh Inequality (`λ_max(A | 1⊥) ≤ 3`):**
In ANY Conway-99 graph, every zero-sum integer vector `f : V → ℤ` satisfies
`3 * ∑_v f_v² ≥ ∑_{u ~ v} f_v f_u`. -/
theorem conway99_rayleigh_le_three_int (hG : IsConway99 G) (f : V → ℤ)
    (hsum : ∑ v : V, f v = 0) :
    0 ≤ 3 * (∑ v : V, f v * f v) - ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u := by
  have h7 := conway99_rayleigh_seven_mul_eq_sum_sq hG f hsum
  have hnn : 0 ≤ ∑ v : V, (3 * f v - ∑ u ∈ G.neighborFinset v, f u) *
                          (3 * f v - ∑ u ∈ G.neighborFinset v, f u) :=
    Finset.sum_nonneg fun v _ => mul_self_nonneg _
  linarith

end Conway99Rayleigh

/-! ### Section 2: `P`-Graph `Fin 128` Combinatorics, `Aut(g8[915])`, & Exact Integer Witnesses -/

section G8915Profile1Comb

/-- The `7` allowed edges among the `6` rim-pair classes `P = {{0,1},{2,5},{0,2},{1,2},{0,5},{1,5}}`,
matching `a6b_df7_identities.json` and `a6b_all128_pgraphs_exact_cert.json`:
- Bit `0`: `a  = ({0, 1}, {2, 5})`
- Bit `1`: `b₁ = ({0, 2}, {1, 2})`
- Bit `2`: `b₂ = ({0, 2}, {0, 5})`
- Bit `3`: `c₁ = ({0, 2}, {1, 5})`
- Bit `4`: `c₂ = ({1, 2}, {0, 5})`
- Bit `5`: `b₃ = ({1, 2}, {1, 5})`
- Bit `6`: `b₄ = ({0, 5}, {1, 5})` -/
def pEdgePair (j : Fin 7) : Finset (Fin 8) × Finset (Fin 8) :=
  match j.val with
  | 0 => ({0, 1}, {2, 5})
  | 1 => ({0, 2}, {1, 2})
  | 2 => ({0, 2}, {0, 5})
  | 3 => ({0, 2}, {1, 5})
  | 4 => ({1, 2}, {0, 5})
  | 5 => ({1, 2}, {1, 5})
  | _ => ({0, 5}, {1, 5})

/-- Extract bit `j ∈ Fin 7` (`0` or `1`) from a `P`-graph mask `m : Fin 128`. -/
def pBit (m : Fin 128) (j : Fin 7) : ℕ := (m.val / 2 ^ j.val) % 2

/-- Total number of edges `|E(P)| = a + b₁ + b₂ + c₁ + c₂ + b₃ + b₄`. -/
def pEdgeCount (m : Fin 128) : ℕ :=
  pBit m 0 + pBit m 1 + pBit m 2 + pBit m 3 + pBit m 4 + pBit m 5 + pBit m 6

/-- Number of edges inside `P_non = {{0,2}, {1,2}, {0,5}, {1,5}}`:
`|E(P_non)| = b₁ + b₂ + c₁ + c₂ + b₃ + b₄`. -/
def pNonEdgeCount (m : Fin 128) : ℕ :=
  pBit m 1 + pBit m 2 + pBit m 3 + pBit m 4 + pBit m 5 + pBit m 6

/-- The `8` non-negativity conditions on `E(R_u, P_non)` (`b_i + c_j ≤ 1` for every `C₄`-edge `b_i`
and diagonal `c_j`): no vertex of `P_non` can carry both a `C₄`-edge and a diagonal edge. -/
def IsNoMixedPNon (m : Fin 128) : Prop :=
  pBit m 1 + pBit m 3 ≤ 1 ∧ pBit m 2 + pBit m 3 ≤ 1 ∧
  pBit m 5 + pBit m 3 ≤ 1 ∧ pBit m 6 + pBit m 3 ≤ 1 ∧
  pBit m 1 + pBit m 4 ≤ 1 ∧ pBit m 2 + pBit m 4 ≤ 1 ∧
  pBit m 5 + pBit m 4 ≤ 1 ∧ pBit m 6 + pBit m 4 ≤ 1

instance (m : Fin 128) : Decidable (IsNoMixedPNon m) := by
  unfold IsNoMixedPNon; infer_instance

/-- Masks refuted by exact non-negativity (`91 / 128`, `23` orbits): either `|E(P)| = 0`
(`2 e₀₀ = -2 < 0`) or a mixed `C₄`/diagonal vertex in `P_non` (`E(R_u, p) = -1 < 0`). -/
def IsRefutedNegMask (m : Fin 128) : Prop :=
  pEdgeCount m = 0 ∨ ¬ IsNoMixedPNon m

instance (m : Fin 128) : Decidable (IsRefutedNegMask m) := by
  unfold IsRefutedNegMask; infer_instance

/-- Masks refuted by exact integer Rayleigh inequality `3 ‖w‖² − wᵀ A w < 0`
(`10 / 128`, `4` orbits `{38, 39, 102, 103}`). -/
def IsRefutedSpecMask (m : Fin 128) : Prop :=
  pEdgeCount m ≠ 0 ∧ IsNoMixedPNon m ∧ 3 ≤ pNonEdgeCount m

instance (m : Fin 128) : Decidable (IsRefutedSpecMask m) := by
  unfold IsRefutedSpecMask; infer_instance

/-- Exact surviving `P`-graph masks (`27 / 128`, `11` orbits):
`1 ≤ |E(P)|`, no mixed `C₄`/diagonal vertex, and `|E(P_non)| ≤ 2`. -/
def IsSurvivingPGraphMask (m : Fin 128) : Prop :=
  1 ≤ pEdgeCount m ∧ IsNoMixedPNon m ∧ pNonEdgeCount m ≤ 2

instance (m : Fin 128) : Decidable (IsSurvivingPGraphMask m) := by
  unfold IsSurvivingPGraphMask; infer_instance

/-- Forward permutation function of the `8` automorphisms of `g8[915]` (`Aut(g8[915]) ≅ D₄`). -/
private def g8915AutFun (g : Fin 8) (x : Fin 8) : Fin 8 :=
  match g.val, x.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, 6 => 6 | 0, _ => 7
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 5 | 1, 3 => 6 | 1, 4 => 7 | 1, 5 => 2 | 1, 6 => 3 | 1, _ => 4
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 2 | 2, 3 => 4 | 2, 4 => 3 | 2, 5 => 5 | 2, 6 => 7 | 2, _ => 6
  | 3, 0 => 1 | 3, 1 => 0 | 3, 2 => 5 | 3, 3 => 7 | 3, 4 => 6 | 3, 5 => 2 | 3, 6 => 4 | 3, _ => 3
  | 4, 0 => 2 | 4, 1 => 5 | 4, 2 => 0 | 4, 3 => 3 | 4, 4 => 6 | 4, 5 => 1 | 4, 6 => 4 | 4, _ => 7
  | 5, 0 => 2 | 5, 1 => 5 | 5, 2 => 1 | 5, 3 => 4 | 5, 4 => 7 | 5, 5 => 0 | 5, 6 => 3 | 5, _ => 6
  | 6, 0 => 5 | 6, 1 => 2 | 6, 2 => 0 | 6, 3 => 6 | 6, 4 => 3 | 6, 5 => 1 | 6, 6 => 7 | 6, _ => 4
  | _, 0 => 5 | _, 1 => 2 | _, 2 => 1 | _, 3 => 7 | _, 4 => 4 | _, 5 => 0 | _, 6 => 6 | _, _ => 3

/-- Inverse index in `Fin 8` for `g8915AutFun` (only `5` and `6` are non-involutions, inverses of
each other). -/
private def g8915AutInvIdx (g : Fin 8) : Fin 8 :=
  match g.val with
  | 5 => 6
  | 6 => 5
  | _ => g

/-- All `8` graph automorphisms of `g8[915]` (`Aut(g8[915]) ≅ D₄`). -/
def g8915Aut (g : Fin 8) : g8915 ≃g g8915 where
  toFun := g8915AutFun g
  invFun := g8915AutFun (g8915AutInvIdx g)
  left_inv x := by revert g x; decide
  right_inv x := by revert g x; decide
  map_rel_iff' := by intro a b; revert g a b; decide

/-- Pullback permutation of the `7` `P`-edge bits under `(g8915Aut g).trans e`:
bit `j` of the relabeled `P`-graph equals bit `autBitPull g j` of the original `P`-graph. -/
def autBitPull (g : Fin 8) (j : Fin 7) : Fin 7 :=
  match g.val, j.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, _ => 6
  | 1, 0 => 0 | 1, 1 => 6 | 1, 2 => 2 | 1, 3 => 4 | 1, 4 => 3 | 1, 5 => 5 | 1, _ => 1
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 5 | 2, 3 => 4 | 2, 4 => 3 | 2, 5 => 2 | 2, _ => 6
  | 3, 0 => 0 | 3, 1 => 6 | 3, 2 => 5 | 3, 3 => 3 | 3, 4 => 4 | 3, 5 => 2 | 3, _ => 1
  | 4, 0 => 0 | 4, 1 => 2 | 4, 2 => 1 | 4, 3 => 3 | 4, 4 => 4 | 4, 5 => 6 | 4, _ => 5
  | 5, 0 => 0 | 5, 1 => 5 | 5, 2 => 1 | 5, 3 => 4 | 5, 4 => 3 | 5, 5 => 6 | 5, _ => 2
  | 6, 0 => 0 | 6, 1 => 2 | 6, 2 => 6 | 6, 3 => 4 | 6, 4 => 3 | 6, 5 => 1 | 6, _ => 5
  | _, 0 => 0 | _, 1 => 5 | _, 2 => 6 | _, 3 => 3 | _, 4 => 4 | _, 5 => 1 | _, _ => 2

/-- Action of `g8915Aut g` on `Fin 128` `P`-graph masks (`pGraphMask ((g8915Aut g).trans e)`). -/
def pullPMask (g : Fin 8) (m : Fin 128) : Fin 128 :=
  ⟨pBit m (autBitPull g 0) +
   2 * pBit m (autBitPull g 1) +
   4 * pBit m (autBitPull g 2) +
   8 * pBit m (autBitPull g 3) +
   16 * pBit m (autBitPull g 4) +
   32 * pBit m (autBitPull g 5) +
   64 * pBit m (autBitPull g 6), by
    have h0 : pBit m (autBitPull g 0) < 2 := Nat.mod_lt _ (by decide)
    have h1 : pBit m (autBitPull g 1) < 2 := Nat.mod_lt _ (by decide)
    have h2 : pBit m (autBitPull g 2) < 2 := Nat.mod_lt _ (by decide)
    have h3 : pBit m (autBitPull g 3) < 2 := Nat.mod_lt _ (by decide)
    have h4 : pBit m (autBitPull g 4) < 2 := Nat.mod_lt _ (by decide)
    have h5 : pBit m (autBitPull g 5) < 2 := Nat.mod_lt _ (by decide)
    have h6 : pBit m (autBitPull g 6) < 2 := Nat.mod_lt _ (by decide)
    omega⟩

/-- Canonical minimum mask in the `Aut(g8[915])`-orbit of `m : Fin 128`. -/
def pMaskOrbMin (m : Fin 128) : Fin 128 :=
  min (pullPMask 0 m) (min (pullPMask 1 m) (min (pullPMask 2 m) (min (pullPMask 3 m)
    (min (pullPMask 4 m) (min (pullPMask 5 m) (min (pullPMask 6 m) (pullPMask 7 m)))))))

/-- Canonical `11` surviving `Aut(g8[915])`-orbit representatives (`27 / 128` `P`-graphs). -/
def survivingPOrbits11 : Finset (Fin 128) :=
  {1, 2, 3, 6, 7, 8, 9, 24, 25, 36, 37}

/-- Canonical `4` spectrally refuted `Aut(g8[915])`-orbit representatives (`10 / 128` `P`-graphs). -/
def refutedSpecOrbits4 : Finset (Fin 128) :=
  {38, 39, 102, 103}

/-- Canonical `23` non-negativity-refuted `Aut(g8[915])`-orbit representatives (`91 / 128` `P`-graphs). -/
def refutedNegOrbits23 : Finset (Fin 128) :=
  {0, 10, 11, 14, 15, 22, 23, 26, 27, 30, 31, 44, 45, 46, 47, 60, 61, 62, 63, 110, 111, 126, 127}

private def specMasks10 : Finset (Fin 128) :=
  {38, 39, 70, 71, 98, 99, 100, 101, 102, 103}

private def survMasks27 : Finset (Fin 128) :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 24, 25, 32, 33, 34, 35, 36, 37, 64, 65, 66, 67, 68, 69, 96, 97}

private def maskOfBits (b0 b1 b2 b3 b4 b5 b6 : Bool) : Fin 128 :=
  ⟨(if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0) +
   8 * (if b3 then 1 else 0) + 16 * (if b4 then 1 else 0) + 32 * (if b5 then 1 else 0) +
   64 * (if b6 then 1 else 0), by
    have h : ∀ b : Bool, (if b then 1 else 0) ≤ 1 := fun b => by cases b <;> decide
    have h0 := h b0; have h1 := h b1; have h2 := h b2; have h3 := h b3
    have h4 := h b4; have h5 := h b5; have h6 := h b6
    omega⟩

private lemma forall_fin128_iff (P : Fin 128 → Prop) :
    (∀ m : Fin 128, P m) ↔
      ∀ b0 b1 b2 b3 b4 b5 b6 : Bool, P (maskOfBits b0 b1 b2 b3 b4 b5 b6) := by
  constructor
  · intro h b0 b1 b2 b3 b4 b5 b6; exact h _
  · intro h m
    have heq : m = maskOfBits (decide (m.val % 2 = 1)) (decide ((m.val / 2) % 2 = 1))
        (decide ((m.val / 4) % 2 = 1)) (decide ((m.val / 8) % 2 = 1))
        (decide ((m.val / 16) % 2 = 1)) (decide ((m.val / 32) % 2 = 1))
        (decide ((m.val / 64) % 2 = 1)) := by
      apply Fin.ext
      dsimp only [maskOfBits]
      have hbit : ∀ k : ℕ, (if decide (k % 2 = 1) = true then 1 else 0) = k % 2 := fun k => by
        by_cases hk : k % 2 = 1
        · simp [hk]
        · simp [hk]; omega
      rw [hbit m.val, hbit (m.val / 2), hbit (m.val / 4), hbit (m.val / 8),
          hbit (m.val / 16), hbit (m.val / 32), hbit (m.val / 64)]
      have hm : m.val < 128 := m.isLt
      omega
    rw [heq]; exact h _ _ _ _ _ _ _

/-- **Exact Combinatorial Partition of All `128 = 2⁷` `P`-Graphs (`38` `Aut(g8[915])`-Orbits):**
- `91` masks (`23` orbits) refuted by non-negativity,
- `10` masks (`4` orbits: `{38, 39, 102, 103}`) refuted by exact integer Rayleigh witnesses,
- `27` masks (`11` orbits: `{1, 2, 3, 6, 7, 8, 9, 24, 25, 36, 37}`) surviving,
- Every surviving mask satisfies `1 ≤ |E(P)| ≤ 3`, `|E(P_non)| ≤ 2`, and
  `|E(P)| = 3 → pBit m 0 = 1 ∧ |E(P_non)| = 2`. -/
theorem pGraph_mask128_counts :
    (Finset.univ.filter IsRefutedNegMask).card = 91 ∧
    ((Finset.univ.filter IsRefutedNegMask).image pMaskOrbMin).card = 23 ∧
    (Finset.univ.filter IsRefutedSpecMask).card = 10 ∧
    ((Finset.univ.filter IsRefutedSpecMask).image pMaskOrbMin) = refutedSpecOrbits4 ∧
    (Finset.univ.filter IsSurvivingPGraphMask).card = 27 ∧
    ((Finset.univ.filter IsSurvivingPGraphMask).image pMaskOrbMin) = survivingPOrbits11 ∧
    (Finset.univ.image pMaskOrbMin).card = 38 ∧
    (∀ m : Fin 128, IsSurvivingPGraphMask m →
      1 ≤ pEdgeCount m ∧ pEdgeCount m ≤ 3 ∧ pNonEdgeCount m ≤ 2 ∧
      (pEdgeCount m = 3 → pBit m 0 = 1 ∧ pNonEdgeCount m = 2)) := by
  have hspec_eq : Finset.univ.filter IsRefutedSpecMask = specMasks10 := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    revert m; rw [forall_fin128_iff]; decide
  have hsurv_eq : Finset.univ.filter IsSurvivingPGraphMask = survMasks27 := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    revert m; rw [forall_fin128_iff]; decide
  have hneg_eq : Finset.univ.filter IsRefutedNegMask =
      (Finset.univ \ (specMasks10 ∪ survMasks27)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_union]
    revert m; rw [forall_fin128_iff]; decide
  have hspec_card : (Finset.univ.filter IsRefutedSpecMask).card = 10 := by
    rw [hspec_eq]; decide
  have hsurv_card : (Finset.univ.filter IsSurvivingPGraphMask).card = 27 := by
    rw [hsurv_eq]; decide
  have hneg_card : (Finset.univ.filter IsRefutedNegMask).card = 91 := by
    rw [hneg_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have h37 : (specMasks10 ∪ survMasks27).card = 37 := by decide
    rw [h37]
  have hspec_orb : (Finset.univ.filter IsRefutedSpecMask).image pMaskOrbMin = refutedSpecOrbits4 := by
    rw [hspec_eq]; decide
  have hsurv_orb : (Finset.univ.filter IsSurvivingPGraphMask).image pMaskOrbMin = survivingPOrbits11 := by
    rw [hsurv_eq]; decide
  have hneg_orb : (Finset.univ.filter IsRefutedNegMask).image pMaskOrbMin = refutedNegOrbits23 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact (by rw [forall_fin128_iff]; decide :
        ∀ m : Fin 128, IsRefutedNegMask m → pMaskOrbMin m ∈ refutedNegOrbits23) m hm
    · intro hx
      have hself : ∀ y ∈ refutedNegOrbits23, IsRefutedNegMask y ∧ pMaskOrbMin y = y := by decide
      exact ⟨x, (hself x hx).1, (hself x hx).2⟩
  have hneg_orb_card : ((Finset.univ.filter IsRefutedNegMask).image pMaskOrbMin).card = 23 := by
    rw [hneg_orb]; decide
  have hall_orb : Finset.univ.image pMaskOrbMin =
      refutedNegOrbits23 ∪ refutedSpecOrbits4 ∪ survivingPOrbits11 := by
    have hpart : (Finset.univ : Finset (Fin 128)) =
        (Finset.univ.filter IsRefutedNegMask) ∪
        (Finset.univ.filter IsRefutedSpecMask) ∪
        (Finset.univ.filter IsSurvivingPGraphMask) := by
      ext m
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      revert m; rw [forall_fin128_iff]; decide
    conv_lhs => rw [hpart]
    rw [Finset.image_union, Finset.image_union, hneg_orb, hspec_orb, hsurv_orb]
  have hall_orb_card : (Finset.univ.image pMaskOrbMin).card = 38 := by
    rw [hall_orb]; decide
  have hsurv_prop : ∀ m : Fin 128, IsSurvivingPGraphMask m →
      1 ≤ pEdgeCount m ∧ pEdgeCount m ≤ 3 ∧ pNonEdgeCount m ≤ 2 ∧
      (pEdgeCount m = 3 → pBit m 0 = 1 ∧ pNonEdgeCount m = 2) := by
    rw [forall_fin128_iff]; decide
  exact ⟨hneg_card, hneg_orb_card, hspec_card, hspec_orb, hsurv_card, hsurv_orb,
    hall_orb_card, hsurv_prop⟩

/-- Class cardinalities of the `12` active classes supporting the exact integer spectral witnesses:
`0: {e 0}` (`1`), `1: W₀` (`13`), `2..5: R₀, R₁, R₂, R₅` (`8` each),
`6..11: P₀₁, P₂₅, P₀₂, P₁₂, P₀₅, P₁₅` (`1` each). -/
def cls12Size (i : Fin 12) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 13
  | 2 => 8
  | 3 => 8
  | 4 => 8
  | 5 => 8
  | _ => 1

/-- Upper-triangular (`i ≤ j`) exact directed edge-count formulas `E(cls12 i, cls12 j)` in terms
of the `7` `P`-edge indicators of `m : Fin 128`. -/
def pEdgeUpper12 (m : Fin 128) (i j : Fin 12) : ℤ :=
  let a  : ℤ := pBit m 0
  let b1 : ℤ := pBit m 1
  let b2 : ℤ := pBit m 2
  let c1 : ℤ := pBit m 3
  let c2 : ℤ := pBit m 4
  let b3 : ℤ := pBit m 5
  let b4 : ℤ := pBit m 6
  match i.val, j.val with
  | 0, 2  => 8
  | 0, 6  => 1
  | 0, 8  => 1
  | 0, 10 => 1
  | 1, 1  => 2 * (a + b1 + b2 + c1 + c2 + b3 + b4) - 2
  | 1, 2  => 14 - a - b1 - 2 * b2 - c1 - c2 - b4
  | 1, 3  => 14 - a - b1 - c1 - c2 - 2 * b3 - b4
  | 1, 4  => 14 - a - 2 * b1 - b2 - c1 - c2 - b3
  | 1, 5  => 14 - a - b2 - c1 - c2 - b3 - 2 * b4
  | 1, 6  => 4 + a
  | 1, 7  => 4 + a
  | 1, 8  => 4 + b1 + b2 + c1
  | 1, 9  => 4 + b1 + c2 + b3
  | 1, 10 => 4 + b2 + c2 + b4
  | 1, 11 => 4 + c1 + b3 + b4
  | 2, 2  => 6 + 2 * b2
  | 2, 3  => 6 + b1 + c1 + c2 + b4
  | 2, 4  => 12 + a + b1 + b2 + c2
  | 2, 5  => 12 + a + b2 + c1 + b4
  | 2, 7  => 2 - a
  | 2, 8  => 1 - b2
  | 2, 9  => 1 - b1 - c2
  | 2, 10 => 1 - b2
  | 2, 11 => 1 - c1 - b4
  | 3, 3  => 6 + 2 * b3
  | 3, 4  => 12 + a + b1 + c1 + b3
  | 3, 5  => 12 + a + c2 + b3 + b4
  | 3, 7  => 2 - a
  | 3, 8  => 1 - b1 - c1
  | 3, 9  => 1 - b3
  | 3, 10 => 1 - c2 - b4
  | 3, 11 => 1 - b3
  | 4, 4  => 6 + 2 * b1
  | 4, 5  => 6 + b2 + c1 + c2 + b3
  | 4, 6  => 2 - a
  | 4, 8  => 1 - b1
  | 4, 9  => 1 - b1
  | 4, 10 => 1 - b2 - c2
  | 4, 11 => 1 - c1 - b3
  | 5, 5  => 6 + 2 * b4
  | 5, 6  => 2 - a
  | 5, 8  => 1 - b2 - c1
  | 5, 9  => 1 - c2 - b3
  | 5, 10 => 1 - b4
  | 5, 11 => 1 - b4
  | 6, 7  => a
  | 8, 9  => b1
  | 8, 10 => b2
  | 8, 11 => c1
  | 9, 10 => c2
  | 9, 11 => b3
  | 10, 11 => b4
  | _, _  => 0

/-- Symmetric `12 × 12` exact directed edge-count matrix on `{H[0], W₀, R₀, R₁, R₂, R₅, P}`. -/
def pEdgeMatrix12 (m : Fin 128) (i j : Fin 12) : ℤ :=
  if i.val ≤ j.val then pEdgeUpper12 m i j else pEdgeUpper12 m j i

private lemma pEdgeMatrix12_symm (m : Fin 128) (i j : Fin 12) :
    pEdgeMatrix12 m i j = pEdgeMatrix12 m j i := by
  unfold pEdgeMatrix12
  by_cases h : i.val ≤ j.val
  · by_cases h' : j.val ≤ i.val
    · have hij : i = j := Fin.ext (le_antisymm h h')
      subst hij; simp
    · simp [h, h']
  · have h' : j.val ≤ i.val := by omega
    simp [h, h']

/-- The `4` exact integer Rayleigh witnesses `w ∈ ℤ¹²` from `a6b_all128_pgraphs_exact_cert.json`
(for canonical spectrally refuted orbits `mask ∈ {38, 39, 102, 103}`). -/
def specWitness (idx : Fin 4) (i : Fin 12) : ℤ :=
  match idx.val, i.val with
  -- mask = 38 (`a=0, ep_non=3`)
  | 0, 0 => 9   | 0, 1 => 257  | 0, 2 => -209 | 0, 3 => -209 | 0, 4 => -258 | 0, 5 => -160
  | 0, 6 => 61  | 0, 7 => 61   | 0, 8 => 1000 | 0, 9 => 1000 | 0, 10 => 608 | 0, _ => 608
  -- mask = 39 (`a=1, ep_non=3`)
  | 1, 0 => 4   | 1, 1 => 312  | 1, 2 => -254 | 1, 3 => -254 | 1, 4 => -303 | 1, 5 => -204
  | 1, 6 => 425 | 1, 7 => 425  | 1, 8 => 1000 | 1, 9 => 1000 | 1, 10 => 605 | 1, _ => 605
  -- mask = 102 (`a=0, ep_non=4`)
  | 2, 0 => 13  | 2, 1 => 317  | 2, 2 => -258 | 2, 3 => -258 | 2, 4 => -258 | 2, 5 => -258
  | 2, 6 => 61  | 2, 7 => 61   | 2, 8 => 1000 | 2, 9 => 1000 | 2, 10 => 1000 | 2, _ => 1000
  -- mask = 103 (`a=1, ep_non=4`)
  | _, 0 => 9   | _, 1 => -367 | _, 2 => 298  | _, 3 => 298  | _, 4 => 298  | _, 5 => 298
  | _, 6 => -387 | _, 7 => -387 | _, 8 => -1000 | _, 9 => -1000 | _, 10 => -1000 | _, _ => -1000

/-- Exact quadratic form gap `3 * ∑_i size_i w_i² − ∑_{i,j} E[i,j] w_i w_j` on `Fin 12`. -/
def rayleighGap12 (m : Fin 128) (w : Fin 12 → ℤ) : ℤ :=
  3 * (∑ i : Fin 12, (cls12Size i : ℤ) * (w i * w i)) -
    ∑ i : Fin 12, ∑ j : Fin 12, pEdgeMatrix12 m i j * (w i * w j)

/-- **Exact Integer Spectral Certificates for All `4` Canonical Refuted Orbits (`38, 39, 102, 103`):**
Each witness `w ∈ ℤ¹²` has exact zero sum (`∑ size_i w_i = 0`) and strictly negative exact integer
Rayleigh gap `3 ‖w‖² − wᵀ A w ∈ {-752776, -3090288, -6716776, -10699640} < 0`. -/
theorem pGraph_spec_witnesses_cert :
    (∑ i : Fin 12, (cls12Size i : ℤ) * specWitness 0 i = 0 ∧
      ∑ i : Fin 12, (cls12Size i : ℤ) * (specWitness 0 i * specWitness 0 i) = 5041696 ∧
      rayleighGap12 38 (specWitness 0) = -752776) ∧
    (∑ i : Fin 12, (cls12Size i : ℤ) * specWitness 1 i = 0 ∧
      ∑ i : Fin 12, (cls12Size i : ℤ) * (specWitness 1 i * specWitness 1 i) = 6458444 ∧
      rayleighGap12 39 (specWitness 1) = -3090288) ∧
    (∑ i : Fin 12, (cls12Size i : ℤ) * specWitness 2 i = 0 ∧
      ∑ i : Fin 12, (cls12Size i : ℤ) * (specWitness 2 i * specWitness 2 i) = 7444016 ∧
      rayleighGap12 102 (specWitness 2) = -6716776) ∧
    (∑ i : Fin 12, (cls12Size i : ℤ) * specWitness 3 i = 0 ∧
      ∑ i : Fin 12, (cls12Size i : ℤ) * (specWitness 3 i * specWitness 3 i) = 8892304 ∧
      rayleighGap12 103 (specWitness 3) = -10699640) := by
  decide

private lemma aut_maps_spec_to_canon (m : Fin 128) (hm : IsRefutedSpecMask m) :
    ∃ g : Fin 8, pullPMask g m = 38 ∨ pullPMask g m = 39 ∨
                 pullPMask g m = 102 ∨ pullPMask g m = 103 := by
  revert m hm; rw [forall_fin128_iff]; decide

private lemma aut_maps_surv_to_orbits11 (m : Fin 128) (hm : IsSurvivingPGraphMask m) :
    ∃ g : Fin 8, pullPMask g m ∈ survivingPOrbits11 := by
  revert m hm; rw [forall_fin128_iff]; decide

private lemma aut_image_pEdgePair (g : Fin 8) (j : Fin 7) :
    ((pEdgePair j).1.image (g8915Aut g) = (pEdgePair (autBitPull g j)).1 ∧
     (pEdgePair j).2.image (g8915Aut g) = (pEdgePair (autBitPull g j)).2) ∨
    ((pEdgePair j).1.image (g8915Aut g) = (pEdgePair (autBitPull g j)).2 ∧
     (pEdgePair j).2.image (g8915Aut g) = (pEdgePair (autBitPull g j)).1) := by
  revert g j; decide

end G8915Profile1Comb

/-! ### Section 3: Exact `df = 7` Non-Averaged Profile-1 Identities & `12`-Class Realization -/

section G8915Profile1Theory

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Directed edge count `E(A, B) = ∑_{x ∈ A} |N(x) ∩ B|` (equals `2 * e(A, A)` when `A = B`). -/
def dirEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ x ∈ A, (G.neighborFinset x ∩ B).card

/-- Bit `j ∈ Fin 7` (`0` or `1`) of the realized `P`-graph on `H ≅ g8[915]`. -/
def pEdgeBit (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (e : g8915 ≃g G.induce (H : Set V)) (j : Fin 7) : ℕ :=
  if dirEdgeCount G (attachClass H e (pEdgePair j).1) (attachClass H e (pEdgePair j).2) = 0
  then 0 else 1

/-- Realized `7`-bit `P`-graph mask `∈ Fin 128` of an induced `H ≅ g8[915]` in `G`. -/
def pGraphMask (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (e : g8915 ≃g G.induce (H : Set V)) : Fin 128 :=
  ⟨pEdgeBit G H e 0 +
   2 * pEdgeBit G H e 1 +
   4 * pEdgeBit G H e 2 +
   8 * pEdgeBit G H e 3 +
   16 * pEdgeBit G H e 4 +
   32 * pEdgeBit G H e 5 +
   64 * pEdgeBit G H e 6, by
    have hle : ∀ j : Fin 7, pEdgeBit G H e j ≤ 1 := fun j => by
      unfold pEdgeBit; split_ifs <;> omega
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
    have h4 := hle 4; have h5 := hle 5; have h6 := hle 6
    omega⟩

/-- The `12` vertex classes supporting the exact `12 × 12` quotient Rayleigh form:
`{e 0}`, `W₀`, `R₀, R₁, R₂, R₅`, and the `6` pair singletons `P₀₁, P₂₅, P₀₂, P₁₂, P₀₅, P₁₅`. -/
def cls12 (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) (i : Fin 12) : Finset V :=
  match i.val with
  | 0  => {(e 0).1}
  | 1  => attachClass H e ∅
  | 2  => attachClass H e {0}
  | 3  => attachClass H e {1}
  | 4  => attachClass H e {2}
  | 5  => attachClass H e {5}
  | 6  => attachClass H e {0, 1}
  | 7  => attachClass H e {2, 5}
  | 8  => attachClass H e {0, 2}
  | 9  => attachClass H e {1, 2}
  | 10 => attachClass H e {0, 5}
  | _  => attachClass H e {1, 5}

private lemma dirEdgeCount_comm (A B : Finset V) :
    dirEdgeCount G A B = dirEdgeCount G B A := by
  have hrew : ∀ X Y : Finset V,
      dirEdgeCount G X Y = ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then 1 else 0 := fun X Y => by
    unfold dirEdgeCount
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_filter]
    congr 1; ext y
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    exact and_comm
  rw [hrew A B, hrew B A, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [G.adj_comm x y]

private lemma dirEdgeCount_le_card_mul (A B : Finset V) :
    dirEdgeCount G A B ≤ A.card * B.card := by
  unfold dirEdgeCount
  calc ∑ x ∈ A, (G.neighborFinset x ∩ B).card
      ≤ ∑ _x ∈ A, B.card := Finset.sum_le_sum fun x _ => Finset.card_le_card Finset.inter_subset_right
    _ = A.card * B.card := by simp

private lemma dirEdgeCount_singleton_eq {x y : V} :
    dirEdgeCount G {x} {y} = if G.Adj x y then 1 else 0 := by
  unfold dirEdgeCount
  rw [Finset.sum_singleton]
  by_cases h : G.Adj x y
  · have hm : G.neighborFinset x ∩ {y} = {y} := by
      ext z; simp [SimpleGraph.mem_neighborFinset, h]
    rw [hm]; simp [h]
  · have hm : G.neighborFinset x ∩ {y} = ∅ := by
      ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro hadj rfl; exact h hadj
    rw [hm]; simp [h]

private lemma dirEdgeCount_disjoint_union_right (A B₁ B₂ : Finset V) (hdisj : Disjoint B₁ B₂) :
    dirEdgeCount G A (B₁ ∪ B₂) = dirEdgeCount G A B₁ + dirEdgeCount G A B₂ := by
  unfold dirEdgeCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.inter_union_distrib_left,
    Finset.card_union_of_disjoint (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)]

private lemma pBit_pGraphMask (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) (j : Fin 7) :
    pBit (pGraphMask G H e) j = pEdgeBit G H e j := by
  have hle : ∀ k : Fin 7, pEdgeBit G H e k ≤ 1 := fun k => by
    unfold pEdgeBit; split_ifs <;> omega
  set a0 := pEdgeBit G H e 0
  set a1 := pEdgeBit G H e 1
  set a2 := pEdgeBit G H e 2
  set a3 := pEdgeBit G H e 3
  set a4 := pEdgeBit G H e 4
  set a5 := pEdgeBit G H e 5
  set a6 := pEdgeBit G H e 6
  have h0 : a0 ≤ 1 := hle 0; have h1 : a1 ≤ 1 := hle 1; have h2 : a2 ≤ 1 := hle 2
  have h3 : a3 ≤ 1 := hle 3; have h4 : a4 ≤ 1 := hle 4; have h5 : a5 ≤ 1 := hle 5
  have h6 : a6 ≤ 1 := hle 6
  fin_cases j
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 2 ^ 0 % 2 = a0; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 2 ^ 1 % 2 = a1; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 2 ^ 2 % 2 = a2; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 2 ^ 3 % 2 = a3; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 2 ^ 4 % 2 = a4; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 2 ^ 5 % 2 = a5; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 2 ^ 6 % 2 = a6; omega

private lemma attachClass_comp_aut (H : Finset V) (e : g8915 ≃g G.induce (H : Set V))
    (σ : g8915 ≃g g8915) (S : Finset (Fin 8)) :
    attachClass H (σ.trans e) S = attachClass H e (S.image σ) := by
  have hatt : ∀ w : V, attachSet (σ.trans e) w = (attachSet e w).image σ.symm := fun w => by
    ext i
    simp only [attachSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hadj; exact ⟨σ i, hadj, σ.symm_apply_apply i⟩
    · rintro ⟨j, hadj, rfl⟩; simpa using hadj
  have h1 : ∀ T : Finset (Fin 8), (T.image σ.symm).image σ = T := fun T => by
    rw [Finset.image_image]; ext x; simp
  have h2 : ∀ T : Finset (Fin 8), (T.image σ).image σ.symm = T := fun T => by
    rw [Finset.image_image]; ext x; simp
  ext w
  simp only [attachClass, Finset.mem_filter, hatt]
  exact and_congr_right fun _ =>
    ⟨fun h => by rw [← h, h1], fun h => by rw [h, h2]⟩

private lemma pGraphMask_comp_aut (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) (g : Fin 8) :
    pGraphMask G H ((g8915Aut g).trans e) = pullPMask g (pGraphMask G H e) := by
  have hbit : ∀ j : Fin 7,
      pEdgeBit G H ((g8915Aut g).trans e) j = pBit (pGraphMask G H e) (autBitPull g j) := by
    intro j
    rw [pBit_pGraphMask]
    unfold pEdgeBit
    rw [attachClass_comp_aut, attachClass_comp_aut]
    rcases aut_image_pEdgePair g j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, dirEdgeCount_comm]
  apply Fin.ext
  conv_lhs => unfold pGraphMask
  conv_rhs => unfold pullPMask
  dsimp only
  rw [hbit 0, hbit 1, hbit 2, hbit 3, hbit 4, hbit 5, hbit 6]

private lemma attachClass_disjoint {H : Finset V} (e : g8915 ≃g G.induce (H : Set V))
    {S₁ S₂ : Finset (Fin 8)} (hne : S₁ ≠ S₂) :
    Disjoint (attachClass H e S₁) (attachClass H e S₂) := by
  refine Finset.disjoint_left.mpr fun w hw1 hw2 => hne ?_
  exact (Finset.mem_filter.mp hw1).2.symm.trans (Finset.mem_filter.mp hw2).2

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma e_val_inj' {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    Function.Injective (fun i : Fin 8 => (e i).1) := fun _ _ h =>
  e.injective (Subtype.ext h)

private lemma card_attachSet_eq' {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) (w : V) :
    (attachSet e w).card = (G.neighborFinset w ∩ H).card := by
  refine Finset.card_bij (fun i _ => (e i).1) ?_ (fun _ _ _ _ h => e_val_inj' e h) ?_
  · intro i hi
    exact Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2, (e i).2⟩
  · intro x hx
    obtain ⟨hAdj, hxH⟩ := Finset.mem_inter.mp hx
    exact ⟨e.symm ⟨x, hxH⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hAdj⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨x, hxH⟩)⟩

private lemma card_nbhd_sdiff_H' (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V)) (x : V) :
    (G.neighborFinset x \ H).card = 14 - (attachSet e x).card := by
  have h := Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_left : G.neighborFinset x ∩ H ⊆ G.neighborFinset x)
  have hsdiff : G.neighborFinset x \ (G.neighborFinset x ∩ H) = G.neighborFinset x \ H := by
    ext y; simp
  rw [hsdiff, ← card_attachSet_eq' e x, hG.srg.deg x] at h
  omega

private lemma outer_cn_single_u' (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V)) {x : V} (hx : x ∉ H) (u : Fin 8) :
    ((G.neighborFinset x \ H).filter fun v => u ∈ attachSet e v).card =
      (if u ∈ attachSet e x then 1 else 2) -
        (g8915.neighborFinset u ∩ attachSet e x).card := by
  have hEq_out : (G.neighborFinset x \ H).filter (fun v => u ∈ attachSet e v) =
      (G.neighborFinset x ∩ G.neighborFinset (e u).1) \ H := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset, attachSet, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3.symm⟩, h2⟩,
           fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3.symm⟩⟩
  have hEq_in : (G.neighborFinset x ∩ G.neighborFinset (e u).1 ∩ H).card =
      (g8915.neighborFinset u ∩ attachSet e x).card := by
    refine Finset.card_bij (fun y hy => e.symm ⟨y, (Finset.mem_inter.mp hy).2⟩) ?_ ?_ ?_
    · intro y hy
      obtain ⟨h12, hyH⟩ := Finset.mem_inter.mp hy
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h12
      have h1' : G.Adj x (e (e.symm ⟨y, hyH⟩)).1 := by
        simpa using (SimpleGraph.mem_neighborFinset G _ _).mp h1
      have h2' : G.Adj (e u).1 (e (e.symm ⟨y, hyH⟩)).1 := by
        simpa using (SimpleGraph.mem_neighborFinset G _ _).mp h2
      exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset g8915 _ _).mpr (e.map_rel_iff.mp h2'),
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩⟩
    · intro _ _ _ _ h; exact congrArg Subtype.val (e.symm.injective h)
    · intro k hk
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hk
      have h1' : G.Adj (e u).1 (e k).1 :=
        e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g8915 _ _).mp h1)
      have h2' : G.Adj x (e k).1 := (Finset.mem_filter.mp h2).2
      exact ⟨(e k).1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h2',
         (SimpleGraph.mem_neighborFinset G _ _).mpr h1'⟩, (e k).2⟩, e.symm_apply_apply k⟩
  have hsplit := Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_left : G.neighborFinset x ∩ G.neighborFinset (e u).1 ∩ H ⊆
      G.neighborFinset x ∩ G.neighborFinset (e u).1)
  have hsdiff : (G.neighborFinset x ∩ G.neighborFinset (e u).1) \
      (G.neighborFinset x ∩ G.neighborFinset (e u).1 ∩ H) =
      (G.neighborFinset x ∩ G.neighborFinset (e u).1) \ H := by
    ext y; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [hsdiff, ← hEq_out, hEq_in] at hsplit
  have hxu_ne : x ≠ (e u).1 := fun h => hx (h ▸ (e u).2)
  by_cases hu : u ∈ attachSet e x
  · simp only [hu, ↓reduceIte]
    rw [hG.srg.adj_common (Finset.mem_filter.mp hu).2] at hsplit; omega
  · simp only [hu, ↓reduceIte]
    have hnadj : ¬ G.Adj x (e u).1 := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [hG.srg.nonadj_common hxu_ne hnadj] at hsplit; omega

private lemma outer_attach_sum_eq' (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V)) {x : V} (hx : x ∉ H) :
    ∑ v ∈ G.neighborFinset x \ H, (attachSet e v).card =
      ∑ u : Fin 8, ((if u ∈ attachSet e x then 1 else 2) -
        ((g8915.neighborFinset u) ∩ attachSet e x).card) := by
  have hswap : ∑ v ∈ G.neighborFinset x \ H, (attachSet e v).card =
      ∑ u : Fin 8, ((G.neighborFinset x \ H).filter fun v => u ∈ attachSet e v).card := by
    have h1 : ∀ v ∈ G.neighborFinset x \ H,
        (attachSet e v).card = ∑ u : Fin 8, if u ∈ attachSet e v then 1 else 0 := fun v _ => by
      rw [← Finset.card_filter]; congr 1; ext u; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.card_filter]
  rw [hswap]
  exact Finset.sum_congr rfl fun u _ => outer_cn_single_u' hG e hx u

/-- In Profile 1 (`#L₂(3) = 0`), every outer vertex `v ∉ H` with `u ∈ attachSet e v` (for a rim
vertex `u ∈ {0, 1, 2, 5}`) lies in the singleton class `{u}` or one of the `3` rim-pair classes
containing `u`. -/
private lemma rim_fiber_union (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V))
    (u a b c : Fin 8) (hR : g8915Rim = {u, a, b, c}) :
    ((Finset.univ \ H).filter fun v => u ∈ attachSet e v) =
      attachClass H e {u} ∪ attachClass H e {u, a} ∪
      attachClass H e {u, b} ∪ attachClass H e {u, c} := by
  have hle2 := conway99_g8915_outer_deg_le_two hG hNoL23 ⟨e⟩
  ext v
  simp only [Finset.mem_filter, Finset.mem_union, attachClass]
  constructor
  · rintro ⟨hvOut, hu⟩
    have hvH : v ∉ H := (Finset.mem_sdiff.mp hvOut).2
    have hcard : (attachSet e v).card ≤ 2 := by
      rw [card_attachSet_eq' e v]; exact hle2 v hvH
    have hv20 := g8915_attachSet_mem_valid20 hG e hvH
    by_cases h1 : (attachSet e v).card = 1
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      rw [hx, Finset.mem_singleton] at hu; subst hu
      exact Or.inl (Or.inl (Or.inl ⟨hvOut, hx⟩))
    · have hpos : 1 ≤ (attachSet e v).card := Finset.card_pos.mpr ⟨u, hu⟩
      have h2 : (attachSet e v).card = 2 := by omega
      obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp h2
      have hsub : attachSet e v ⊆ g8915Rim := by
        have hvalid := (Finset.mem_filter.mp hv20).2
        have hpair : ∀ z₁ z₂ : Fin 8, z₁ ≠ z₂ →
            ((g8915.neighborFinset z₁ ∩ g8915.neighborFinset z₂).card + 1 ≤
              if g8915.Adj z₁ z₂ then 1 else 2) → z₁ ∈ g8915Rim ∧ z₂ ∈ g8915Rim := by decide
        intro z hz
        by_cases hzx : z = x
        · subst hzx
          exact (hpair z y hxy (hvalid z hz y (by rw [hEq]; simp) hxy)).1
        · exact (hpair z x hzx (hvalid z hz x (by rw [hEq]; simp) hzx)).1
      rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hu
      have hother : ∃ w : Fin 8, w ≠ u ∧ attachSet e v = {u, w} ∧ w ∈ g8915Rim := by
        rcases hu with hu1 | hu2
        · subst hu1; exact ⟨y, hxy.symm, hEq, hsub (by rw [hEq]; simp)⟩
        · subst hu2; exact ⟨x, hxy, hEq.trans (Finset.pair_comm x u), hsub (by rw [hEq]; simp)⟩
      obtain ⟨w, hwu, hSw, hwRim⟩ := hother
      rw [hR] at hwRim
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwRim
      rcases hwRim with rfl | rfl | rfl | rfl
      · exact (hwu rfl).elim
      · exact Or.inl (Or.inl (Or.inr ⟨hvOut, hSw⟩))
      · exact Or.inl (Or.inr ⟨hvOut, hSw⟩)
      · exact Or.inr ⟨hvOut, hSw⟩
  · rintro (((⟨hvOut, hEq⟩ | ⟨hvOut, hEq⟩) | ⟨hvOut, hEq⟩) | ⟨hvOut, hEq⟩) <;>
      exact ⟨hvOut, by rw [hEq]; simp⟩

/-- Master `dirEdgeCount` sum for any class `A ⊆ Finset.univ \ H` with uniform attachment set `S_A`,
and any rim vertex `u ∈ {0, 1, 2, 5}` (with the other three rim vertices `a, b, c`). -/
private lemma dirEdgeCount_rim_fiber (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V))
    (S_A : Finset (Fin 8)) (u a b c : Fin 8)
    (hR : g8915Rim = {u, a, b, c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) :
    dirEdgeCount G (attachClass H e S_A) (attachClass H e {u}) +
    dirEdgeCount G (attachClass H e S_A) (attachClass H e {u, a}) +
    dirEdgeCount G (attachClass H e S_A) (attachClass H e {u, b}) +
    dirEdgeCount G (attachClass H e S_A) (attachClass H e {u, c}) =
      (attachClass H e S_A).card *
        ((if u ∈ S_A then 1 else 2) - (g8915.neighborFinset u ∩ S_A).card) := by
  have hd1 : Disjoint (attachClass H e {u}) (attachClass H e {u, a}) :=
    attachClass_disjoint e (fun h => hua.symm (by
      have hm : a ∈ ({u} : Finset (Fin 8)) := h ▸ by simp
      exact Finset.mem_singleton.mp hm))
  have hd2 : Disjoint (attachClass H e {u} ∪ attachClass H e {u, a}) (attachClass H e {u, b}) :=
    Finset.disjoint_union_left.mpr
      ⟨attachClass_disjoint e (fun h => hub.symm (Finset.mem_singleton.mp (h ▸ by simp))),
       attachClass_disjoint e (fun h => by
         have hm : b ∈ ({u, a} : Finset (Fin 8)) := h ▸ by simp
         simp only [Finset.mem_insert, Finset.mem_singleton] at hm
         rcases hm with rfl | rfl
         · exact hub rfl
         · exact hab rfl)⟩
  have hd3 : Disjoint (attachClass H e {u} ∪ attachClass H e {u, a} ∪ attachClass H e {u, b})
      (attachClass H e {u, c}) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨attachClass_disjoint e (fun h => huc.symm (Finset.mem_singleton.mp (h ▸ by simp))),
         attachClass_disjoint e (fun h => by
           have hm : c ∈ ({u, a} : Finset (Fin 8)) := h ▸ by simp
           simp only [Finset.mem_insert, Finset.mem_singleton] at hm
           rcases hm with rfl | rfl
           · exact huc rfl
           · exact hac rfl)⟩,
       attachClass_disjoint e (fun h => by
         have hm : c ∈ ({u, b} : Finset (Fin 8)) := h ▸ by simp
         simp only [Finset.mem_insert, Finset.mem_singleton] at hm
         rcases hm with rfl | rfl
         · exact huc rfl
         · exact hbc rfl)⟩
  rw [← dirEdgeCount_disjoint_union_right _ _ _ hd1,
      ← dirEdgeCount_disjoint_union_right _ _ _ hd2,
      ← dirEdgeCount_disjoint_union_right _ _ _ hd3,
      ← rim_fiber_union hG hNoL23 e u a b c hR]
  unfold dirEdgeCount
  have hterm : ∀ x ∈ attachClass H e S_A,
      (G.neighborFinset x ∩ ((Finset.univ \ H).filter fun v => u ∈ attachSet e v)).card =
        (if u ∈ S_A then 1 else 2) - (g8915.neighborFinset u ∩ S_A).card := by
    intro x hx
    have hxH : x ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
    have hxS : attachSet e x = S_A := (Finset.mem_filter.mp hx).2
    have hset : G.neighborFinset x ∩ ((Finset.univ \ H).filter fun v => u ∈ attachSet e v) =
        (G.neighborFinset x \ H).filter fun v => u ∈ attachSet e v := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [hset, outer_cn_single_u' hG e hxH u, hxS]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- Pointwise Profile-1 double-count for ANY `x ∉ H`:
`∑_{v ∈ N(x) \ H} |S(v)| + |N(x) ∩ W₀| = |N(x) \ H| + |N(x) ∩ P|`. -/
private lemma profile1_pointwise_deg_sum (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) {x : V} :
    (∑ v ∈ G.neighborFinset x \ H, (attachSet e v).card) +
      (G.neighborFinset x ∩ attachClass H e ∅).card =
      (G.neighborFinset x \ H).card +
      ((G.neighborFinset x ∩ attachClass H e {0, 1}).card +
       (G.neighborFinset x ∩ attachClass H e {2, 5}).card +
       (G.neighborFinset x ∩ attachClass H e {0, 2}).card +
       (G.neighborFinset x ∩ attachClass H e {1, 2}).card +
       (G.neighborFinset x ∩ attachClass H e {0, 5}).card +
       (G.neighborFinset x ∩ attachClass H e {1, 5}).card) := by
  have hle2 := conway99_g8915_outer_deg_le_two hG hNoL23 ⟨e⟩
  have hW0_eq : G.neighborFinset x ∩ attachClass H e ∅ =
      (G.neighborFinset x \ H).filter fun v => (attachSet e v).card = 0 := by
    ext v
    simp only [attachClass, Finset.mem_inter, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.card_eq_zero]
    tauto
  have hP_eq : ((G.neighborFinset x \ H).filter fun v => (attachSet e v).card = 2).card =
      (G.neighborFinset x ∩ attachClass H e {0, 1}).card +
      (G.neighborFinset x ∩ attachClass H e {2, 5}).card +
      (G.neighborFinset x ∩ attachClass H e {0, 2}).card +
      (G.neighborFinset x ∩ attachClass H e {1, 2}).card +
      (G.neighborFinset x ∩ attachClass H e {0, 5}).card +
      (G.neighborFinset x ∩ attachClass H e {1, 5}).card := by
    have hdisj : ∀ S₁ S₂ : Finset (Fin 8), S₁ ≠ S₂ →
        Disjoint (G.neighborFinset x ∩ attachClass H e S₁)
                 (G.neighborFinset x ∩ attachClass H e S₂) := fun S₁ S₂ hne =>
      (attachClass_disjoint e hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hunion : (G.neighborFinset x \ H).filter (fun v => (attachSet e v).card = 2) =
        (G.neighborFinset x ∩ attachClass H e {0, 1}) ∪
        (G.neighborFinset x ∩ attachClass H e {2, 5}) ∪
        (G.neighborFinset x ∩ attachClass H e {0, 2}) ∪
        (G.neighborFinset x ∩ attachClass H e {1, 2}) ∪
        (G.neighborFinset x ∩ attachClass H e {0, 5}) ∪
        (G.neighborFinset x ∩ attachClass H e {1, 5}) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
        attachClass, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hvN, hvH⟩, h2⟩
        have hv20 := g8915_attachSet_mem_valid20 hG e hvH
        have hvalid := (Finset.mem_filter.mp hv20).2
        obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp h2
        have hpair : ∀ z₁ z₂ : Fin 8, z₁ ≠ z₂ →
            ((g8915.neighborFinset z₁ ∩ g8915.neighborFinset z₂).card + 1 ≤
              if g8915.Adj z₁ z₂ then 1 else 2) → z₁ ∈ g8915Rim ∧ z₂ ∈ g8915Rim := by decide
        have ⟨haR, hbR⟩ := hpair a b hab (hvalid a (by rw [hEq]; simp) b (by rw [hEq]; simp) hab)
        have hcase : ∀ z₁ z₂ : Fin 8, z₁ ∈ g8915Rim → z₂ ∈ g8915Rim → z₁ ≠ z₂ →
            ({z₁, z₂} : Finset (Fin 8)) = {0, 1} ∨ ({z₁, z₂} : Finset (Fin 8)) = {2, 5} ∨
            ({z₁, z₂} : Finset (Fin 8)) = {0, 2} ∨ ({z₁, z₂} : Finset (Fin 8)) = {1, 2} ∨
            ({z₁, z₂} : Finset (Fin 8)) = {0, 5} ∨ ({z₁, z₂} : Finset (Fin 8)) = {1, 5} := by
          decide
        rcases hcase a b haR hbR hab with h | h | h | h | h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hvN, hvH, hEq.trans h⟩))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hvN, hvH, hEq.trans h⟩))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hvN, hvH, hEq.trans h⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨hvN, hvH, hEq.trans h⟩))
        · exact Or.inl (Or.inr ⟨hvN, hvH, hEq.trans h⟩)
        · exact Or.inr ⟨hvN, hvH, hEq.trans h⟩
      · rintro (((((⟨hvN, hvH, h⟩ | ⟨hvN, hvH, h⟩) | ⟨hvN, hvH, h⟩) | ⟨hvN, hvH, h⟩) |
          ⟨hvN, hvH, h⟩) | ⟨hvN, hvH, h⟩) <;>
          exact ⟨⟨hvN, hvH⟩, by rw [h]; decide⟩
    rw [hunion]
    repeat rw [Finset.card_union_of_disjoint (by
      repeat apply Finset.disjoint_union_left.mpr; constructor
      all_goals exact hdisj _ _ (by decide))]
  have hpt : ∀ v ∈ G.neighborFinset x \ H,
      (attachSet e v).card + (if (attachSet e v).card = 0 then 1 else 0) =
        1 + (if (attachSet e v).card = 2 then 1 else 0) := by
    intro v hv
    have h2 : (attachSet e v).card ≤ 2 := by
      rw [card_attachSet_eq' e v]; exact hle2 v (Finset.mem_sdiff.mp hv).2
    interval_cases (attachSet e v).card <;> simp
  have hsum := Finset.sum_congr rfl hpt
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← Finset.card_filter] at hsum
  rw [← hW0_eq, hP_eq] at hsum
  exact hsum

/-- **Theorem (`g8915_profile1_forbidden_p_edges`):**
In ANY Conway-99 graph with `#L₂(3) = 0`, all `8` edges between `{p₀₁, p₂₅}` and
`P_non = {p₀₂, p₁₂, p₀₅, p₁₅}` are forbidden (`dirEdgeCount = 0`). -/
theorem g8915_profile1_forbidden_p_edges (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    dirEdgeCount G (attachClass H e {0, 1}) (attachClass H e {0, 2}) = 0 ∧
    dirEdgeCount G (attachClass H e {0, 1}) (attachClass H e {1, 2}) = 0 ∧
    dirEdgeCount G (attachClass H e {0, 1}) (attachClass H e {0, 5}) = 0 ∧
    dirEdgeCount G (attachClass H e {0, 1}) (attachClass H e {1, 5}) = 0 ∧
    dirEdgeCount G (attachClass H e {2, 5}) (attachClass H e {0, 2}) = 0 ∧
    dirEdgeCount G (attachClass H e {2, 5}) (attachClass H e {1, 2}) = 0 ∧
    dirEdgeCount G (attachClass H e {2, 5}) (attachClass H e {0, 5}) = 0 ∧
    dirEdgeCount G (attachClass H e {2, 5}) (attachClass H e {1, 5}) = 0 := by
  have hP1 := conway99_g8915_unique_profile hG hNoL23 e
  have h01_0 := dirEdgeCount_rim_fiber hG hNoL23 e {0, 1} 0 1 2 5 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h01_1 := dirEdgeCount_rim_fiber hG hNoL23 e {0, 1} 1 0 2 5 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h25_2 := dirEdgeCount_rim_fiber hG hNoL23 e {2, 5} 2 0 1 5 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h25_5 := dirEdgeCount_rim_fiber hG hNoL23 e {2, 5} 5 0 1 2 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz01_0 : ((if (0 : Fin 8) ∈ ({0, 1} : Finset (Fin 8)) then 1 else 2) -
      (g8915.neighborFinset 0 ∩ {0, 1}).card) = 0 := by decide
  have hz01_1 : ((if (1 : Fin 8) ∈ ({0, 1} : Finset (Fin 8)) then 1 else 2) -
      (g8915.neighborFinset 1 ∩ {0, 1}).card) = 0 := by decide
  have hz25_2 : ((if (2 : Fin 8) ∈ ({2, 5} : Finset (Fin 8)) then 1 else 2) -
      (g8915.neighborFinset 2 ∩ {2, 5}).card) = 0 := by decide
  have hz25_5 : ((if (5 : Fin 8) ∈ ({2, 5} : Finset (Fin 8)) then 1 else 2) -
      (g8915.neighborFinset 5 ∩ {2, 5}).card) = 0 := by decide
  have hs02 : ({2, 0} : Finset (Fin 8)) = {0, 2} := by decide
  have hs12 : ({2, 1} : Finset (Fin 8)) = {1, 2} := by decide
  have hs05 : ({5, 0} : Finset (Fin 8)) = {0, 5} := by decide
  have hs15 : ({5, 1} : Finset (Fin 8)) = {1, 5} := by decide
  rw [hz01_0, mul_zero] at h01_0
  rw [hz01_1, mul_zero] at h01_1
  rw [hz25_2, mul_zero, hs02, hs12] at h25_2
  rw [hz25_5, mul_zero, hs05, hs15] at h25_5
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Every `P`-class has size `1`, so `dirEdgeCount` between any two distinct `P`-classes equals its
`pBit` indicator (for the `7` allowed pairs). -/
private lemma pEdgeBit_eq_dirEdgeCount (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    dirEdgeCount G (attachClass H e {0, 1}) (attachClass H e {2, 5}) = pBit (pGraphMask G H e) 0 ∧
    dirEdgeCount G (attachClass H e {0, 2}) (attachClass H e {1, 2}) = pBit (pGraphMask G H e) 1 ∧
    dirEdgeCount G (attachClass H e {0, 2}) (attachClass H e {0, 5}) = pBit (pGraphMask G H e) 2 ∧
    dirEdgeCount G (attachClass H e {0, 2}) (attachClass H e {1, 5}) = pBit (pGraphMask G H e) 3 ∧
    dirEdgeCount G (attachClass H e {1, 2}) (attachClass H e {0, 5}) = pBit (pGraphMask G H e) 4 ∧
    dirEdgeCount G (attachClass H e {1, 2}) (attachClass H e {1, 5}) = pBit (pGraphMask G H e) 5 ∧
    dirEdgeCount G (attachClass H e {0, 5}) (attachClass H e {1, 5}) = pBit (pGraphMask G H e) 6 := by
  have hP1 := conway99_g8915_unique_profile hG hNoL23 e
  obtain ⟨_, _, _, _, _, _, _, _, _, c01, c02, c12, c05, c15, c25, _, _, _, _⟩ := hP1
  have haux : ∀ (j : Fin 7),
      (attachClass H e (pEdgePair j).1).card = 1 →
      (attachClass H e (pEdgePair j).2).card = 1 →
      dirEdgeCount G (attachClass H e (pEdgePair j).1) (attachClass H e (pEdgePair j).2) =
        pBit (pGraphMask G H e) j := by
    intro j h1 h2
    rw [pBit_pGraphMask]
    unfold pEdgeBit
    have hle := dirEdgeCount_le_card_mul (G := G)
      (attachClass H e (pEdgePair j).1) (attachClass H e (pEdgePair j).2)
    rw [h1, h2] at hle
    split_ifs <;> omega
  exact ⟨haux 0 c01 c25, haux 1 c02 c12, haux 2 c02 c05, haux 3 c02 c15,
         haux 4 c12 c05, haux 5 c12 c15, haux 6 c05 c15⟩

/-- Self-edges inside any cardinality-`1` class vanish (`dirEdgeCount G A A = 0`). -/
private lemma dirEdgeCount_self_of_card_one {A : Finset V} (h1 : A.card = 1) :
    dirEdgeCount G A A = 0 := by
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
  rw [dirEdgeCount_singleton_eq]; simp

/-- The `6` rim-pair subsets indexed by `Fin 6` (avoids `Finset (Finset (Fin 8))` kernel reduction). -/
private def pPairSet (k : Fin 6) : Finset (Fin 8) :=
  match k.val with
  | 0 => {0, 1}
  | 1 => {2, 5}
  | 2 => {0, 2}
  | 3 => {1, 2}
  | 4 => {0, 5}
  | _ => {1, 5}

private lemma pPairSet_0 : pPairSet 0 = {0, 1} := rfl
private lemma pPairSet_1 : pPairSet 1 = {2, 5} := rfl
private lemma pPairSet_2 : pPairSet 2 = {0, 2} := rfl
private lemma pPairSet_3 : pPairSet 3 = {1, 2} := rfl
private lemma pPairSet_4 : pPairSet 4 = {0, 5} := rfl
private lemma pPairSet_5 : pPairSet 5 = {1, 5} := rfl

private lemma pPair_rim_rhs (k : Fin 6) (u : Fin 8) (hu : u ∈ g8915Rim) :
    ((if u ∈ pPairSet k then 1 else 2) - (g8915.neighborFinset u ∩ pPairSet k).card) =
      match k.val, u.val with
      | 0, 0 => 0 | 0, 1 => 0 | 1, 2 => 0 | 1, 5 => 0
      | 0, 2 => 2 | 0, 5 => 2 | 1, 0 => 2 | 1, 1 => 2
      | _, _ => 1 := by
  revert k u hu; decide

private lemma pPair_sum8 (k : Fin 6) :
    (∑ u : Fin 8, ((if u ∈ pPairSet k then 1 else 2) - (g8915.neighborFinset u ∩ pPairSet k).card)) = 8 := by
  revert k; decide

private lemma pPair_card2 (k : Fin 6) : (pPairSet k).card = 2 := by
  revert k; decide

/-- All `24` exact `E(R_u, P)` equations (as `ℕ` identities, simultaneously proving `IsNoMixedPNon`). -/
private lemma profile1_RP_eqs (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    let m := pGraphMask G H e
    let a := pBit m 0; let b1 := pBit m 1; let b2 := pBit m 2
    let c1 := pBit m 3; let c2 := pBit m 4; let b3 := pBit m 5; let b4 := pBit m 6
    -- R0 × P
    dirEdgeCount G (attachClass H e {0}) (attachClass H e {0, 1}) = 0 ∧
    dirEdgeCount G (attachClass H e {0}) (attachClass H e {2, 5}) + a = 2 ∧
    dirEdgeCount G (attachClass H e {0}) (attachClass H e {0, 2}) + b2 = 1 ∧
    dirEdgeCount G (attachClass H e {0}) (attachClass H e {1, 2}) + b1 + c2 = 1 ∧
    dirEdgeCount G (attachClass H e {0}) (attachClass H e {0, 5}) + b2 = 1 ∧
    dirEdgeCount G (attachClass H e {0}) (attachClass H e {1, 5}) + c1 + b4 = 1 ∧
    -- R1 × P
    dirEdgeCount G (attachClass H e {1}) (attachClass H e {0, 1}) = 0 ∧
    dirEdgeCount G (attachClass H e {1}) (attachClass H e {2, 5}) + a = 2 ∧
    dirEdgeCount G (attachClass H e {1}) (attachClass H e {0, 2}) + b1 + c1 = 1 ∧
    dirEdgeCount G (attachClass H e {1}) (attachClass H e {1, 2}) + b3 = 1 ∧
    dirEdgeCount G (attachClass H e {1}) (attachClass H e {0, 5}) + c2 + b4 = 1 ∧
    dirEdgeCount G (attachClass H e {1}) (attachClass H e {1, 5}) + b3 = 1 ∧
    -- R2 × P
    dirEdgeCount G (attachClass H e {2}) (attachClass H e {0, 1}) + a = 2 ∧
    dirEdgeCount G (attachClass H e {2}) (attachClass H e {2, 5}) = 0 ∧
    dirEdgeCount G (attachClass H e {2}) (attachClass H e {0, 2}) + b1 = 1 ∧
    dirEdgeCount G (attachClass H e {2}) (attachClass H e {1, 2}) + b1 = 1 ∧
    dirEdgeCount G (attachClass H e {2}) (attachClass H e {0, 5}) + b2 + c2 = 1 ∧
    dirEdgeCount G (attachClass H e {2}) (attachClass H e {1, 5}) + c1 + b3 = 1 ∧
    -- R5 × P
    dirEdgeCount G (attachClass H e {5}) (attachClass H e {0, 1}) + a = 2 ∧
    dirEdgeCount G (attachClass H e {5}) (attachClass H e {2, 5}) = 0 ∧
    dirEdgeCount G (attachClass H e {5}) (attachClass H e {0, 2}) + b2 + c1 = 1 ∧
    dirEdgeCount G (attachClass H e {5}) (attachClass H e {1, 2}) + c2 + b3 = 1 ∧
    dirEdgeCount G (attachClass H e {5}) (attachClass H e {0, 5}) + b4 = 1 ∧
    dirEdgeCount G (attachClass H e {5}) (attachClass H e {1, 5}) + b4 = 1 := by
  have hP1 := conway99_g8915_unique_profile hG hNoL23 e
  obtain ⟨_, _, _, _, _, _, _, _, _, c01, c02, c12, c05, c15, c25, _, _, _, _⟩ := hP1
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := g8915_profile1_forbidden_p_edges hG hNoL23 e
  obtain ⟨ea, eb1, eb2, ec1, ec2, eb3, eb4⟩ := pEdgeBit_eq_dirEdgeCount hG hNoL23 e
  have hself01 := dirEdgeCount_self_of_card_one (G := G) c01
  have hself25 := dirEdgeCount_self_of_card_one (G := G) c25
  have hself02 := dirEdgeCount_self_of_card_one (G := G) c02
  have hself12 := dirEdgeCount_self_of_card_one (G := G) c12
  have hself05 := dirEdgeCount_self_of_card_one (G := G) c05
  have hself15 := dirEdgeCount_self_of_card_one (G := G) c15
  -- Symmetric Finset pair normalizations
  have s10 : ({1, 0} : Finset (Fin 8)) = {0, 1} := by decide
  have s20 : ({2, 0} : Finset (Fin 8)) = {0, 2} := by decide
  have s21 : ({2, 1} : Finset (Fin 8)) = {1, 2} := by decide
  have s50 : ({5, 0} : Finset (Fin 8)) = {0, 5} := by decide
  have s51 : ({5, 1} : Finset (Fin 8)) = {1, 5} := by decide
  have s52 : ({5, 2} : Finset (Fin 8)) = {2, 5} := by decide
  have hrf : ∀ (k : Fin 6) (S : Finset (Fin 8)) (_hS : pPairSet k = S) (u x y z : Fin 8),
      g8915Rim = {u, x, y, z} →
      x ≠ y → x ≠ z → y ≠ z → u ≠ x → u ≠ y → u ≠ z →
      (attachClass H e S).card = 1 → ∀ rhs : ℕ,
      ((if u ∈ pPairSet k then 1 else 2) - (g8915.neighborFinset u ∩ pPairSet k).card) = rhs →
      dirEdgeCount G (attachClass H e {u}) (attachClass H e S) +
      dirEdgeCount G (attachClass H e S) (attachClass H e {u, x}) +
      dirEdgeCount G (attachClass H e S) (attachClass H e {u, y}) +
      dirEdgeCount G (attachClass H e S) (attachClass H e {u, z}) = rhs := by
    intro k S hS u x y z hR hxy hxz hyz hux huy huz hc rhs hrhs
    subst hS
    have h := dirEdgeCount_rim_fiber hG hNoL23 e (pPairSet k) u x y z hR hxy hxz hyz hux huy huz
    rw [hc, one_mul, dirEdgeCount_comm (attachClass H e (pPairSet k)) (attachClass H e {u}), hrhs] at h
    exact h
  -- Evaluate all 24 `(S, u)` fiber equations with exact RHS (`0, 1, 2`)
  have q01_0 := hrf 0 {0, 1} rfl 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c01 0 (pPair_rim_rhs 0 0 (by decide))
  have q25_0 := hrf 1 {2, 5} rfl 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c25 2 (pPair_rim_rhs 1 0 (by decide))
  have q02_0 := hrf 2 {0, 2} rfl 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c02 1 (pPair_rim_rhs 2 0 (by decide))
  have q12_0 := hrf 3 {1, 2} rfl 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c12 1 (pPair_rim_rhs 3 0 (by decide))
  have q05_0 := hrf 4 {0, 5} rfl 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c05 1 (pPair_rim_rhs 4 0 (by decide))
  have q15_0 := hrf 5 {1, 5} rfl 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c15 1 (pPair_rim_rhs 5 0 (by decide))
  have q01_1 := hrf 0 {0, 1} rfl 1 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c01 0 (pPair_rim_rhs 0 1 (by decide))
  have q25_1 := hrf 1 {2, 5} rfl 1 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c25 2 (pPair_rim_rhs 1 1 (by decide))
  have q02_1 := hrf 2 {0, 2} rfl 1 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c02 1 (pPair_rim_rhs 2 1 (by decide))
  have q12_1 := hrf 3 {1, 2} rfl 1 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c12 1 (pPair_rim_rhs 3 1 (by decide))
  have q05_1 := hrf 4 {0, 5} rfl 1 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c05 1 (pPair_rim_rhs 4 1 (by decide))
  have q15_1 := hrf 5 {1, 5} rfl 1 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c15 1 (pPair_rim_rhs 5 1 (by decide))
  have q01_2 := hrf 0 {0, 1} rfl 2 0 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c01 2 (pPair_rim_rhs 0 2 (by decide))
  have q25_2 := hrf 1 {2, 5} rfl 2 0 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c25 0 (pPair_rim_rhs 1 2 (by decide))
  have q02_2 := hrf 2 {0, 2} rfl 2 0 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c02 1 (pPair_rim_rhs 2 2 (by decide))
  have q12_2 := hrf 3 {1, 2} rfl 2 0 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c12 1 (pPair_rim_rhs 3 2 (by decide))
  have q05_2 := hrf 4 {0, 5} rfl 2 0 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c05 1 (pPair_rim_rhs 4 2 (by decide))
  have q15_2 := hrf 5 {1, 5} rfl 2 0 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c15 1 (pPair_rim_rhs 5 2 (by decide))
  have q01_5 := hrf 0 {0, 1} rfl 5 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c01 2 (pPair_rim_rhs 0 5 (by decide))
  have q25_5 := hrf 1 {2, 5} rfl 5 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c25 0 (pPair_rim_rhs 1 5 (by decide))
  have q02_5 := hrf 2 {0, 2} rfl 5 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c02 1 (pPair_rim_rhs 2 5 (by decide))
  have q12_5 := hrf 3 {1, 2} rfl 5 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c12 1 (pPair_rim_rhs 3 5 (by decide))
  have q05_5 := hrf 4 {0, 5} rfl 5 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c05 1 (pPair_rim_rhs 4 5 (by decide))
  have q15_5 := hrf 5 {1, 5} rfl 5 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c15 1 (pPair_rim_rhs 5 5 (by decide))
  -- Normalize symmetric `dirEdgeCount` terms
  have c_25_01 : dirEdgeCount G (attachClass H e {2, 5}) (attachClass H e {0, 1}) =
      pBit (pGraphMask G H e) 0 := (dirEdgeCount_comm _ _).trans ea
  have c_12_02 : dirEdgeCount G (attachClass H e {1, 2}) (attachClass H e {0, 2}) =
      pBit (pGraphMask G H e) 1 := (dirEdgeCount_comm _ _).trans eb1
  have c_05_02 : dirEdgeCount G (attachClass H e {0, 5}) (attachClass H e {0, 2}) =
      pBit (pGraphMask G H e) 2 := (dirEdgeCount_comm _ _).trans eb2
  have c_15_02 : dirEdgeCount G (attachClass H e {1, 5}) (attachClass H e {0, 2}) =
      pBit (pGraphMask G H e) 3 := (dirEdgeCount_comm _ _).trans ec1
  have c_05_12 : dirEdgeCount G (attachClass H e {0, 5}) (attachClass H e {1, 2}) =
      pBit (pGraphMask G H e) 4 := (dirEdgeCount_comm _ _).trans ec2
  have c_15_12 : dirEdgeCount G (attachClass H e {1, 5}) (attachClass H e {1, 2}) =
      pBit (pGraphMask G H e) 5 := (dirEdgeCount_comm _ _).trans eb3
  have c_15_05 : dirEdgeCount G (attachClass H e {1, 5}) (attachClass H e {0, 5}) =
      pBit (pGraphMask G H e) 6 := (dirEdgeCount_comm _ _).trans eb4
  have f1' := (dirEdgeCount_comm (G := G) (attachClass H e {0, 2}) (attachClass H e {0, 1})).trans f1
  have f2' := (dirEdgeCount_comm (G := G) (attachClass H e {1, 2}) (attachClass H e {0, 1})).trans f2
  have f3' := (dirEdgeCount_comm (G := G) (attachClass H e {0, 5}) (attachClass H e {0, 1})).trans f3
  have f4' := (dirEdgeCount_comm (G := G) (attachClass H e {1, 5}) (attachClass H e {0, 1})).trans f4
  have f5' := (dirEdgeCount_comm (G := G) (attachClass H e {0, 2}) (attachClass H e {2, 5})).trans f5
  have f6' := (dirEdgeCount_comm (G := G) (attachClass H e {1, 2}) (attachClass H e {2, 5})).trans f6
  have f7' := (dirEdgeCount_comm (G := G) (attachClass H e {0, 5}) (attachClass H e {2, 5})).trans f7
  have f8' := (dirEdgeCount_comm (G := G) (attachClass H e {1, 5}) (attachClass H e {2, 5})).trans f8
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [q01_0]
  · rw [c_25_01, f5, f7] at q25_0; linarith only [q25_0]
  · rw [f1', hself02, eb2] at q02_0; linarith only [q02_0]
  · rw [f2', c_12_02, ec2] at q12_0; linarith only [q12_0]
  · rw [f3', c_05_02, hself05] at q05_0; linarith only [q05_0]
  · rw [f4', c_15_02, c_15_05] at q15_0; linarith only [q15_0]
  · linarith only [q01_1]
  · rw [s10, c_25_01, f6, f8] at q25_1; linarith only [q25_1]
  · rw [s10, f1', eb1, ec1] at q02_1; linarith only [q02_1]
  · rw [s10, f2', hself12, eb3] at q12_1; linarith only [q12_1]
  · rw [s10, f3', c_05_12, eb4] at q05_1; linarith only [q05_1]
  · rw [s10, f4', c_15_12, hself15] at q15_1; linarith only [q15_1]
  · rw [s20, s21, f1, f2, ea] at q01_2; linarith only [q01_2]
  · linarith only [q25_2]
  · rw [s20, s21, hself02, eb1, f5'] at q02_2; linarith only [q02_2]
  · rw [s20, s21, c_12_02, hself12, f6'] at q12_2; linarith only [q12_2]
  · rw [s20, s21, c_05_02, c_05_12, f7'] at q05_2; linarith only [q05_2]
  · rw [s20, s21, c_15_02, c_15_12, f8'] at q15_2; linarith only [q15_2]
  · rw [s50, s51, s52, f3, f4, ea] at q01_5; linarith only [q01_5]
  · linarith only [q25_5]
  · rw [s50, s51, s52, eb2, ec1, f5'] at q02_5; linarith only [q02_5]
  · rw [s50, s51, s52, ec2, eb3, f6'] at q12_5; linarith only [q12_5]
  · rw [s50, s51, s52, hself05, eb4, f7'] at q05_5; linarith only [q05_5]
  · rw [s50, s51, s52, c_15_05, hself15, f8'] at q15_5; linarith only [q15_5]

/-- Exact `E(W₀, P)` formulas (`|N(p) ∩ W₀| = 4 + deg_P(p)` for all `6` `p ∈ P`). -/
private lemma profile1_W0P_eqs (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    let m := pGraphMask G H e
    let a := pBit m 0; let b1 := pBit m 1; let b2 := pBit m 2
    let c1 := pBit m 3; let c2 := pBit m 4; let b3 := pBit m 5; let b4 := pBit m 6
    dirEdgeCount G (attachClass H e ∅) (attachClass H e {0, 1}) = 4 + a ∧
    dirEdgeCount G (attachClass H e ∅) (attachClass H e {2, 5}) = 4 + a ∧
    dirEdgeCount G (attachClass H e ∅) (attachClass H e {0, 2}) = 4 + b1 + b2 + c1 ∧
    dirEdgeCount G (attachClass H e ∅) (attachClass H e {1, 2}) = 4 + b1 + c2 + b3 ∧
    dirEdgeCount G (attachClass H e ∅) (attachClass H e {0, 5}) = 4 + b2 + c2 + b4 ∧
    dirEdgeCount G (attachClass H e ∅) (attachClass H e {1, 5}) = 4 + c1 + b3 + b4 := by
  have hP1 := conway99_g8915_unique_profile hG hNoL23 e
  obtain ⟨_, _, _, _, _, _, _, _, _, c01, c02, c12, c05, c15, c25, _, _, _, _⟩ := hP1
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := g8915_profile1_forbidden_p_edges hG hNoL23 e
  obtain ⟨ea, eb1, eb2, ec1, ec2, eb3, eb4⟩ := pEdgeBit_eq_dirEdgeCount hG hNoL23 e
  have haux : ∀ k : Fin 6, (attachClass H e (pPairSet k)).card = 1 →
      dirEdgeCount G (attachClass H e ∅) (attachClass H e (pPairSet k)) =
        4 + (dirEdgeCount G (attachClass H e (pPairSet k)) (attachClass H e {0, 1}) +
             dirEdgeCount G (attachClass H e (pPairSet k)) (attachClass H e {2, 5}) +
             dirEdgeCount G (attachClass H e (pPairSet k)) (attachClass H e {0, 2}) +
             dirEdgeCount G (attachClass H e (pPairSet k)) (attachClass H e {1, 2}) +
             dirEdgeCount G (attachClass H e (pPairSet k)) (attachClass H e {0, 5}) +
             dirEdgeCount G (attachClass H e (pPairSet k)) (attachClass H e {1, 5})) := by
    intro k hc
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc
    have hp_mem : p ∈ attachClass H e (pPairSet k) := by rw [hp_eq]; simp
    have hpH : p ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp_mem).1).2
    have hpS : attachSet e p = pPairSet k := (Finset.mem_filter.mp hp_mem).2
    have hpt := profile1_pointwise_deg_sum hG hNoL23 e (x := p)
    rw [outer_attach_sum_eq' hG e hpH, card_nbhd_sdiff_H' hG e p, hpS,
      pPair_sum8 k, pPair_card2 k] at hpt
    have hrew : ∀ B : Finset V,
        (G.neighborFinset p ∩ B).card = dirEdgeCount G (attachClass H e (pPairSet k)) B := fun B => by
      unfold dirEdgeCount; rw [hp_eq, Finset.sum_singleton]
    rw [hrew (attachClass H e ∅), dirEdgeCount_comm (attachClass H e (pPairSet k)) (attachClass H e ∅),
      hrew (attachClass H e {0, 1}), hrew (attachClass H e {2, 5}),
      hrew (attachClass H e {0, 2}), hrew (attachClass H e {1, 2}),
      hrew (attachClass H e {0, 5}), hrew (attachClass H e {1, 5})] at hpt
    omega
  have hs01 := dirEdgeCount_self_of_card_one (G := G) c01
  have hs25 := dirEdgeCount_self_of_card_one (G := G) c25
  have hs02 := dirEdgeCount_self_of_card_one (G := G) c02
  have hs12 := dirEdgeCount_self_of_card_one (G := G) c12
  have hs05 := dirEdgeCount_self_of_card_one (G := G) c05
  have hs15 := dirEdgeCount_self_of_card_one (G := G) c15
  have q01 := haux 0 c01; rw [pPairSet_0] at q01
  have q25 := haux 1 c25; rw [pPairSet_1] at q25
  have q02 := haux 2 c02; rw [pPairSet_2] at q02
  have q12 := haux 3 c12; rw [pPairSet_3] at q12
  have q05 := haux 4 c05; rw [pPairSet_4] at q05
  have q15 := haux 5 c15; rw [pPairSet_5] at q15
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs01, ea, f1, f2, f3, f4] at q01; linarith only [q01]
  · rw [dirEdgeCount_comm (attachClass H e {2, 5}) (attachClass H e {0, 1}), ea,
      hs25, f5, f6, f7, f8] at q25; linarith only [q25]
  · rw [dirEdgeCount_comm (attachClass H e {0, 2}) (attachClass H e {0, 1}), f1,
      dirEdgeCount_comm (attachClass H e {0, 2}) (attachClass H e {2, 5}), f5,
      hs02, eb1, eb2, ec1] at q02; linarith only [q02]
  · rw [dirEdgeCount_comm (attachClass H e {1, 2}) (attachClass H e {0, 1}), f2,
      dirEdgeCount_comm (attachClass H e {1, 2}) (attachClass H e {2, 5}), f6,
      dirEdgeCount_comm (attachClass H e {1, 2}) (attachClass H e {0, 2}), eb1,
      hs12, ec2, eb3] at q12; linarith only [q12]
  · rw [dirEdgeCount_comm (attachClass H e {0, 5}) (attachClass H e {0, 1}), f3,
      dirEdgeCount_comm (attachClass H e {0, 5}) (attachClass H e {2, 5}), f7,
      dirEdgeCount_comm (attachClass H e {0, 5}) (attachClass H e {0, 2}), eb2,
      dirEdgeCount_comm (attachClass H e {0, 5}) (attachClass H e {1, 2}), ec2,
      hs05, eb4] at q05; linarith only [q05]
  · rw [dirEdgeCount_comm (attachClass H e {1, 5}) (attachClass H e {0, 1}), f4,
      dirEdgeCount_comm (attachClass H e {1, 5}) (attachClass H e {2, 5}), f8,
      dirEdgeCount_comm (attachClass H e {1, 5}) (attachClass H e {0, 2}), ec1,
      dirEdgeCount_comm (attachClass H e {1, 5}) (attachClass H e {1, 2}), eb3,
      dirEdgeCount_comm (attachClass H e {1, 5}) (attachClass H e {0, 5}), eb4,
      hs15] at q15; linarith only [q15]

/-- All `10` exact `E(R_u, R_v)` equations for `u, v ∈ {0, 1, 2, 5}`. -/
private lemma profile1_RR_eqs (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    let m := pGraphMask G H e
    let a := pBit m 0; let b1 := pBit m 1; let b2 := pBit m 2
    let c1 := pBit m 3; let c2 := pBit m 4; let b3 := pBit m 5; let b4 := pBit m 6
    dirEdgeCount G (attachClass H e {0}) (attachClass H e {0}) = 6 + 2 * b2 ∧
    dirEdgeCount G (attachClass H e {0}) (attachClass H e {1}) = 6 + b1 + c1 + c2 + b4 ∧
    dirEdgeCount G (attachClass H e {0}) (attachClass H e {2}) = 12 + a + b1 + b2 + c2 ∧
    dirEdgeCount G (attachClass H e {0}) (attachClass H e {5}) = 12 + a + b2 + c1 + b4 ∧
    dirEdgeCount G (attachClass H e {1}) (attachClass H e {1}) = 6 + 2 * b3 ∧
    dirEdgeCount G (attachClass H e {1}) (attachClass H e {2}) = 12 + a + b1 + c1 + b3 ∧
    dirEdgeCount G (attachClass H e {1}) (attachClass H e {5}) = 12 + a + c2 + b3 + b4 ∧
    dirEdgeCount G (attachClass H e {2}) (attachClass H e {2}) = 6 + 2 * b1 ∧
    dirEdgeCount G (attachClass H e {2}) (attachClass H e {5}) = 6 + b2 + c1 + c2 + b3 ∧
    dirEdgeCount G (attachClass H e {5}) (attachClass H e {5}) = 6 + 2 * b4 := by
  have hP1 := conway99_g8915_unique_profile hG hNoL23 e
  obtain ⟨_, cr0, cr1, cr2, cr5, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hP1
  obtain ⟨rp0_01, rp0_25, rp0_02, rp0_12, rp0_05, rp0_15,
          rp1_01, rp1_25, rp1_02, rp1_12, rp1_05, rp1_15,
          rp2_01, rp2_25, rp2_02, rp2_12, rp2_05, rp2_15,
          rp5_01, rp5_25, rp5_02, rp5_12, rp5_05, rp5_15⟩ := profile1_RP_eqs hG hNoL23 e
  have s10 : ({1, 0} : Finset (Fin 8)) = {0, 1} := by decide
  have s20 : ({2, 0} : Finset (Fin 8)) = {0, 2} := by decide
  have s21 : ({2, 1} : Finset (Fin 8)) = {1, 2} := by decide
  have s50 : ({5, 0} : Finset (Fin 8)) = {0, 5} := by decide
  have s51 : ({5, 1} : Finset (Fin 8)) = {1, 5} := by decide
  have s52 : ({5, 2} : Finset (Fin 8)) = {2, 5} := by decide
  have hRHS : ∀ u ∈ g8915Rim, ∀ v ∈ g8915Rim,
      ((if v ∈ ({u} : Finset (Fin 8)) then 1 else 2) - (g8915.neighborFinset v ∩ {u}).card) =
        if u = v ∨ g8915.Adj u v then 1 else 2 := by decide
  have q00 := dirEdgeCount_rim_fiber hG hNoL23 e {0} 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q01 := dirEdgeCount_rim_fiber hG hNoL23 e {0} 1 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q02 := dirEdgeCount_rim_fiber hG hNoL23 e {0} 2 0 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q05 := dirEdgeCount_rim_fiber hG hNoL23 e {0} 5 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q11 := dirEdgeCount_rim_fiber hG hNoL23 e {1} 1 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q12 := dirEdgeCount_rim_fiber hG hNoL23 e {1} 2 0 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q15 := dirEdgeCount_rim_fiber hG hNoL23 e {1} 5 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q22 := dirEdgeCount_rim_fiber hG hNoL23 e {2} 2 0 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q25 := dirEdgeCount_rim_fiber hG hNoL23 e {2} 5 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q55 := dirEdgeCount_rim_fiber hG hNoL23 e {5} 5 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cr0, hRHS 0 (by decide) 0 (by decide)] at q00; simp at q00; linarith only [q00, rp0_01, rp0_02, rp0_05]
  · rw [cr0, hRHS 0 (by decide) 1 (by decide), s10] at q01
    have ha : g8915.Adj 0 1 := by decide
    simp [ha] at q01; linarith only [q01, rp0_01, rp0_12, rp0_15]
  · rw [cr0, hRHS 0 (by decide) 2 (by decide), s20, s21] at q02
    have hna : ¬ g8915.Adj 0 2 := by decide
    simp [hna] at q02; linarith only [q02, rp0_02, rp0_12, rp0_25]
  · rw [cr0, hRHS 0 (by decide) 5 (by decide), s50, s51, s52] at q05
    have hna : ¬ g8915.Adj 0 5 := by decide
    simp [hna] at q05; linarith only [q05, rp0_05, rp0_15, rp0_25]
  · rw [cr1, hRHS 1 (by decide) 1 (by decide), s10] at q11; simp at q11; linarith only [q11, rp1_01, rp1_12, rp1_15]
  · rw [cr1, hRHS 1 (by decide) 2 (by decide), s20, s21] at q12
    have hna : ¬ g8915.Adj 1 2 := by decide
    simp [hna] at q12; linarith only [q12, rp1_02, rp1_12, rp1_25]
  · rw [cr1, hRHS 1 (by decide) 5 (by decide), s50, s51, s52] at q15
    have hna : ¬ g8915.Adj 1 5 := by decide
    simp [hna] at q15; linarith only [q15, rp1_05, rp1_15, rp1_25]
  · rw [cr2, hRHS 2 (by decide) 2 (by decide), s20, s21] at q22; simp at q22; linarith only [q22, rp2_02, rp2_12, rp2_25]
  · rw [cr2, hRHS 2 (by decide) 5 (by decide), s50, s51, s52] at q25
    have ha : g8915.Adj 2 5 := by decide
    simp [ha] at q25; linarith only [q25, rp2_05, rp2_15, rp2_25]
  · rw [cr5, hRHS 5 (by decide) 5 (by decide), s50, s51, s52] at q55; simp at q55; linarith only [q55, rp5_05, rp5_15, rp5_25]

/-- Exact `E(W₀, W₀)` and `E(W₀, R_u)` equations. -/
private lemma profile1_W0_eqs (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    let m := pGraphMask G H e
    let a := pBit m 0; let b1 := pBit m 1; let b2 := pBit m 2
    let c1 := pBit m 3; let c2 := pBit m 4; let b3 := pBit m 5; let b4 := pBit m 6
    dirEdgeCount G (attachClass H e ∅) (attachClass H e ∅) + 2 = 2 * pEdgeCount m ∧
    dirEdgeCount G (attachClass H e ∅) (attachClass H e {0}) + a + b1 + 2 * b2 + c1 + c2 + b4 = 14 ∧
    dirEdgeCount G (attachClass H e ∅) (attachClass H e {1}) + a + b1 + c1 + c2 + 2 * b3 + b4 = 14 ∧
    dirEdgeCount G (attachClass H e ∅) (attachClass H e {2}) + a + 2 * b1 + b2 + c1 + c2 + b3 = 14 ∧
    dirEdgeCount G (attachClass H e ∅) (attachClass H e {5}) + a + b2 + c1 + c2 + b3 + 2 * b4 = 14 := by
  have hP1 := conway99_g8915_unique_profile hG hNoL23 e
  have hW0_card : (attachClass H e ∅).card = 13 := hP1.1
  obtain ⟨w01, w25, w02, w12, w05, w15⟩ := profile1_W0P_eqs hG hNoL23 e
  -- 1. Sum pointwise identity over `x ∈ W₀` to get `26 + E(W₀, W₀) = 24 + 2 |E(P)|`
  have hW0_pt : ∀ x ∈ attachClass H e ∅,
      2 + (G.neighborFinset x ∩ attachClass H e ∅).card =
        (G.neighborFinset x ∩ attachClass H e {0, 1}).card +
        (G.neighborFinset x ∩ attachClass H e {2, 5}).card +
        (G.neighborFinset x ∩ attachClass H e {0, 2}).card +
        (G.neighborFinset x ∩ attachClass H e {1, 2}).card +
        (G.neighborFinset x ∩ attachClass H e {0, 5}).card +
        (G.neighborFinset x ∩ attachClass H e {1, 5}).card := by
    intro x hx
    have hxH : x ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
    have hxS : attachSet e x = ∅ := (Finset.mem_filter.mp hx).2
    have hpt := profile1_pointwise_deg_sum hG hNoL23 e (x := x)
    rw [outer_attach_sum_eq' hG e hxH, card_nbhd_sdiff_H' hG e x, hxS] at hpt
    have hs16 : ∑ u : Fin 8, ((if u ∈ (∅ : Finset (Fin 8)) then 1 else 2) -
        (g8915.neighborFinset u ∩ ∅).card) = 16 := by decide
    rw [hs16, Finset.card_empty] at hpt
    omega
  have hW0_sum := Finset.sum_congr rfl hW0_pt
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hW0_card] at hW0_sum
  change 13 * 2 + dirEdgeCount G (attachClass H e ∅) (attachClass H e ∅) =
    dirEdgeCount G (attachClass H e ∅) (attachClass H e {0, 1}) +
    dirEdgeCount G (attachClass H e ∅) (attachClass H e {2, 5}) +
    dirEdgeCount G (attachClass H e ∅) (attachClass H e {0, 2}) +
    dirEdgeCount G (attachClass H e ∅) (attachClass H e {1, 2}) +
    dirEdgeCount G (attachClass H e ∅) (attachClass H e {0, 5}) +
    dirEdgeCount G (attachClass H e ∅) (attachClass H e {1, 5}) at hW0_sum
  -- 2. Four `E(W₀, R_u)` rim-fiber equations
  have s10 : ({1, 0} : Finset (Fin 8)) = {0, 1} := by decide
  have s20 : ({2, 0} : Finset (Fin 8)) = {0, 2} := by decide
  have s21 : ({2, 1} : Finset (Fin 8)) = {1, 2} := by decide
  have s50 : ({5, 0} : Finset (Fin 8)) = {0, 5} := by decide
  have s51 : ({5, 1} : Finset (Fin 8)) = {1, 5} := by decide
  have s52 : ({5, 2} : Finset (Fin 8)) = {2, 5} := by decide
  have q0 := dirEdgeCount_rim_fiber hG hNoL23 e ∅ 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q1 := dirEdgeCount_rim_fiber hG hNoL23 e ∅ 1 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q2 := dirEdgeCount_rim_fiber hG hNoL23 e ∅ 2 0 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q5 := dirEdgeCount_rim_fiber hG hNoL23 e ∅ 5 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hW0_card] at q0 q1 q2 q5
  simp only [Finset.notMem_empty, ↓reduceIte, Finset.inter_empty, Finset.card_empty,
    Nat.sub_zero] at q0 q1 q2 q5
  rw [s10] at q1; rw [s20, s21] at q2; rw [s50, s51, s52] at q5
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold pEdgeCount; linarith only [hW0_sum, w01, w25, w02, w12, w05, w15]
  · linarith only [q0, w01, w02, w05]
  · linarith only [q1, w01, w12, w15]
  · linarith only [q2, w02, w12, w25]
  · linarith only [q5, w05, w15, w25]

/-- **Headline `df = 7` Non-Averaged Profile-1 Identities (`a6b_df7_identities.json`):**
In ANY Conway-99 graph with `#L₂(3) = 0` (ZERO symmetry assumption), for every induced
`H ≅ g8[915]`, letting `m = pGraphMask G H e`:
1. `e(W₀, W₀) = |E(P)| − 1` (`dirEdgeCount G W₀ W₀ = 2 * pEdgeCount m - 2`) and `1 ≤ pEdgeCount m`,
2. `|N(p) ∩ W₀| = 4 + deg_P(p)` for all `6` pair singletons `p ∈ P`, and
3. `e(W_c, W_c) = 3 + |{e ∈ E(P) sharing c}|` (`dirEdgeCount G R_c R_c = 6 + 2 * b_c`) for all
   `c ∈ {0, 1, 2, 5}`. -/
theorem g8915_profile1_df7_identities (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    let m := pGraphMask G H e
    let a := pBit m 0; let b1 := pBit m 1; let b2 := pBit m 2
    let c1 := pBit m 3; let c2 := pBit m 4; let b3 := pBit m 5; let b4 := pBit m 6
    (1 ≤ pEdgeCount m ∧
      dirEdgeCount G (attachClass H e ∅) (attachClass H e ∅) = 2 * pEdgeCount m - 2) ∧
    (dirEdgeCount G (attachClass H e ∅) (attachClass H e {0, 1}) = 4 + a ∧
      dirEdgeCount G (attachClass H e ∅) (attachClass H e {2, 5}) = 4 + a ∧
      dirEdgeCount G (attachClass H e ∅) (attachClass H e {0, 2}) = 4 + b1 + b2 + c1 ∧
      dirEdgeCount G (attachClass H e ∅) (attachClass H e {1, 2}) = 4 + b1 + c2 + b3 ∧
      dirEdgeCount G (attachClass H e ∅) (attachClass H e {0, 5}) = 4 + b2 + c2 + b4 ∧
      dirEdgeCount G (attachClass H e ∅) (attachClass H e {1, 5}) = 4 + c1 + b3 + b4) ∧
    (dirEdgeCount G (attachClass H e {0}) (attachClass H e {0}) = 6 + 2 * b2 ∧
      dirEdgeCount G (attachClass H e {1}) (attachClass H e {1}) = 6 + 2 * b3 ∧
      dirEdgeCount G (attachClass H e {2}) (attachClass H e {2}) = 6 + 2 * b1 ∧
      dirEdgeCount G (attachClass H e {5}) (attachClass H e {5}) = 6 + 2 * b4) := by
  obtain ⟨hw0, _, _, _, _⟩ := profile1_W0_eqs hG hNoL23 e
  obtain ⟨w01, w25, w02, w12, w05, w15⟩ := profile1_W0P_eqs hG hNoL23 e
  obtain ⟨r00, _, _, _, r11, _, _, r22, _, r55⟩ := profile1_RR_eqs hG hNoL23 e
  exact ⟨⟨by omega, by omega⟩, ⟨w01, w25, w02, w12, w05, w15⟩, ⟨r00, r11, r22, r55⟩⟩

/-- **Non-Negativity Elimination (`91 / 128` `P`-Graphs, `23` Orbits):**
Every realized `P`-graph satisfies `1 ≤ |E(P)|` and `IsNoMixedPNon` (`¬ IsRefutedNegMask`). -/
theorem g8915_profile1_no_mixed_pnon (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    1 ≤ pEdgeCount (pGraphMask G H e) ∧ IsNoMixedPNon (pGraphMask G H e) := by
  obtain ⟨⟨hge1, _⟩, _, _⟩ := g8915_profile1_df7_identities hG hNoL23 e
  obtain ⟨_, _, _, rp0_12, _, rp0_15, _, _, rp1_02, _, rp1_05, _,
          _, _, _, _, rp2_05, rp2_15, _, _, rp5_02, rp5_12, _, _⟩ := profile1_RP_eqs hG hNoL23 e
  exact ⟨hge1, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩

/-- Directed edge count from the singleton `{(e 0).1}` to any outer class `attachClass H e S`. -/
private lemma dirEdgeCount_e0_attachClass {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V)) (S : Finset (Fin 8)) :
    dirEdgeCount G {(e 0).1} (attachClass H e S) =
      if (0 : Fin 8) ∈ S then (attachClass H e S).card else 0 := by
  unfold dirEdgeCount
  rw [Finset.sum_singleton]
  by_cases h0 : (0 : Fin 8) ∈ S
  · simp only [h0, ↓reduceIte]
    have hEq : G.neighborFinset (e 0).1 ∩ attachClass H e S = attachClass H e S := by
      refine Finset.inter_eq_right.mpr fun w hw => ?_
      have hS : attachSet e w = S := (Finset.mem_filter.mp hw).2
      have hm : (0 : Fin 8) ∈ attachSet e w := hS.symm ▸ h0
      exact (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hm).2.symm
    rw [hEq]
  · simp only [h0, ↓reduceIte]
    have hEq : G.neighborFinset (e 0).1 ∩ attachClass H e S = ∅ := by
      ext w
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
        iff_false, not_and]
      intro hadj hw
      have hS : attachSet e w = S := (Finset.mem_filter.mp hw).2
      exact h0 (hS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩)
    rw [hEq, Finset.card_empty]

/-- **Exact `12 × 12` Edge-Count Realization (`dirEdgeCount = pEdgeMatrix12`):**
For every `i, j : Fin 12`, the directed edge count between `cls12 H e i` and `cls12 H e j` equals
the closed-form integer expression `pEdgeMatrix12 (pGraphMask G H e) i j`. -/
theorem g8915_profile1_edgeMatrix12 (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) (i j : Fin 12) :
    (dirEdgeCount G (cls12 H e i) (cls12 H e j) : ℤ) =
      pEdgeMatrix12 (pGraphMask G H e) i j := by
  have h_eq0 : ∀ {x : ℕ}, x = 0 → (x : ℤ) = 0 := fun h => by subst h; rfl
  have h_eq : ∀ {x y : ℕ}, x = y → (x : ℤ) = (y : ℤ) := fun h => congrArg Nat.cast h
  have h_s1 : ∀ {x y c : ℕ}, x + y = c → (x : ℤ) = (c : ℤ) - (y : ℤ) := fun h => by omega
  have h_s2 : ∀ {x y z c : ℕ}, x + y + z = c → (x : ℤ) = (c : ℤ) - (y : ℤ) - (z : ℤ) := fun h => by omega
  have h_a1 : ∀ {x y c : ℕ}, x = c + y → (x : ℤ) = (c : ℤ) + (y : ℤ) := fun h => by omega
  have h_a2 : ∀ {x y c : ℕ}, x = c + 2 * y → (x : ℤ) = (c : ℤ) + 2 * (y : ℤ) := fun h => by omega
  have h_a3 : ∀ {x y z w c : ℕ}, x = c + y + z + w →
      (x : ℤ) = (c : ℤ) + (y : ℤ) + (z : ℤ) + (w : ℤ) := fun h => by omega
  have h_a4 : ∀ {x y z w t c : ℕ}, x = c + y + z + w + t →
      (x : ℤ) = (c : ℤ) + (y : ℤ) + (z : ℤ) + (w : ℤ) + (t : ℤ) := fun h => by omega
  have h_w00 : ∀ {x a b1 b2 c1 c2 b3 b4 : ℕ},
      x + 2 = 2 * (a + b1 + b2 + c1 + c2 + b3 + b4) →
      (x : ℤ) = 2 * ((a : ℤ) + b1 + b2 + c1 + c2 + b3 + b4) - 2 := fun h => by omega
  have h_wr_a : ∀ {x a b1 b2 c1 c2 b4 : ℕ},
      x + a + b1 + 2 * b2 + c1 + c2 + b4 = 14 →
      (x : ℤ) = 14 - a - b1 - 2 * b2 - c1 - c2 - b4 := fun h => by omega
  have h_wr_b : ∀ {x a b1 c1 c2 b3 b4 : ℕ},
      x + a + b1 + c1 + c2 + 2 * b3 + b4 = 14 →
      (x : ℤ) = 14 - a - b1 - c1 - c2 - 2 * b3 - b4 := fun h => by omega
  have h_wr_c : ∀ {x a b1 b2 c1 c2 b3 : ℕ},
      x + a + 2 * b1 + b2 + c1 + c2 + b3 = 14 →
      (x : ℤ) = 14 - a - 2 * b1 - b2 - c1 - c2 - b3 := fun h => by omega
  have h_wr_d : ∀ {x a b2 c1 c2 b3 b4 : ℕ},
      x + a + b2 + c1 + c2 + b3 + 2 * b4 = 14 →
      (x : ℤ) = 14 - a - b2 - c1 - c2 - b3 - 2 * b4 := fun h => by omega
  have hupper : ∀ i j : Fin 12, i.val ≤ j.val →
      (dirEdgeCount G (cls12 H e i) (cls12 H e j) : ℤ) =
        pEdgeUpper12 (pGraphMask G H e) i j := by
    have hP1 := conway99_g8915_unique_profile hG hNoL23 e
    obtain ⟨cW0, cR0, cR1, cR2, cR5, _, _, _, _, c01, c02, c12, c05, c15, c25, _, _, _, _⟩ := hP1
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := g8915_profile1_forbidden_p_edges hG hNoL23 e
    obtain ⟨ea, eb1, eb2, ec1, ec2, eb3, eb4⟩ := pEdgeBit_eq_dirEdgeCount hG hNoL23 e
    obtain ⟨rp0_01, rp0_25, rp0_02, rp0_12, rp0_05, rp0_15,
            rp1_01, rp1_25, rp1_02, rp1_12, rp1_05, rp1_15,
            rp2_01, rp2_25, rp2_02, rp2_12, rp2_05, rp2_15,
            rp5_01, rp5_25, rp5_02, rp5_12, rp5_05, rp5_15⟩ := profile1_RP_eqs hG hNoL23 e
    obtain ⟨w01, w25, w02, w12, w05, w15⟩ := profile1_W0P_eqs hG hNoL23 e
    obtain ⟨r00, r01, r02, r05, r11, r12, r15, r22, r25, r55⟩ := profile1_RR_eqs hG hNoL23 e
    obtain ⟨w00, wr0, wr1, wr2, wr5⟩ := profile1_W0_eqs hG hNoL23 e
    have hs01 := dirEdgeCount_self_of_card_one (G := G) c01
    have hs25 := dirEdgeCount_self_of_card_one (G := G) c25
    have hs02 := dirEdgeCount_self_of_card_one (G := G) c02
    have hs12 := dirEdgeCount_self_of_card_one (G := G) c12
    have hs05 := dirEdgeCount_self_of_card_one (G := G) c05
    have hs15 := dirEdgeCount_self_of_card_one (G := G) c15
    have he0_self : dirEdgeCount G {(e 0).1} {(e 0).1} = 0 :=
      dirEdgeCount_self_of_card_one (G := G) (Finset.card_singleton _)
    have he0 : ∀ S : Finset (Fin 8), (0 : Fin 8) ∈ S →
        (dirEdgeCount G {(e 0).1} (attachClass H e S) : ℤ) = (attachClass H e S).card := fun S h0 => by
      rw [dirEdgeCount_e0_attachClass]; simp only [h0, ↓reduceIte]
    have he0n : ∀ S : Finset (Fin 8), (0 : Fin 8) ∉ S →
        (dirEdgeCount G {(e 0).1} (attachClass H e S) : ℤ) = 0 := fun S h0 => by
      rw [dirEdgeCount_e0_attachClass]; simp only [h0, ↓reduceIte]; rfl
    unfold pEdgeCount at w00
    intro a b hab
    fin_cases a
    · -- row 0: `{e 0}`
      fin_cases b
      · exact h_eq0 he0_self
      · exact he0n ∅ (by decide)
      · exact (he0 {0} (by decide)).trans (by rw [cR0]; rfl)
      · exact he0n {1} (by decide)
      · exact he0n {2} (by decide)
      · exact he0n {5} (by decide)
      · exact (he0 {0, 1} (by decide)).trans (by rw [c01]; rfl)
      · exact he0n {2, 5} (by decide)
      · exact (he0 {0, 2} (by decide)).trans (by rw [c02]; rfl)
      · exact he0n {1, 2} (by decide)
      · exact (he0 {0, 5} (by decide)).trans (by rw [c05]; rfl)
      · exact he0n {1, 5} (by decide)
    · -- row 1: `W₀`
      fin_cases b
      · exact absurd hab (by decide)
      · exact h_w00 w00
      · exact h_wr_a wr0
      · exact h_wr_b wr1
      · exact h_wr_c wr2
      · exact h_wr_d wr5
      · exact h_a1 w01
      · exact h_a1 w25
      · exact h_a3 w02
      · exact h_a3 w12
      · exact h_a3 w05
      · exact h_a3 w15
    · -- row 2: `R₀`
      fin_cases b
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact h_a2 r00
      · exact h_a4 r01
      · exact h_a4 r02
      · exact h_a4 r05
      · exact h_eq0 rp0_01
      · exact h_s1 rp0_25
      · exact h_s1 rp0_02
      · exact h_s2 rp0_12
      · exact h_s1 rp0_05
      · exact h_s2 rp0_15
    · -- row 3: `R₁`
      fin_cases b
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact h_a2 r11
      · exact h_a4 r12
      · exact h_a4 r15
      · exact h_eq0 rp1_01
      · exact h_s1 rp1_25
      · exact h_s2 rp1_02
      · exact h_s1 rp1_12
      · exact h_s2 rp1_05
      · exact h_s1 rp1_15
    · -- row 4: `R₂`
      fin_cases b
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact h_a2 r22
      · exact h_a4 r25
      · exact h_s1 rp2_01
      · exact h_eq0 rp2_25
      · exact h_s1 rp2_02
      · exact h_s1 rp2_12
      · exact h_s2 rp2_05
      · exact h_s2 rp2_15
    · -- row 5: `R₅`
      fin_cases b
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact h_a2 r55
      · exact h_s1 rp5_01
      · exact h_eq0 rp5_25
      · exact h_s2 rp5_02
      · exact h_s2 rp5_12
      · exact h_s1 rp5_05
      · exact h_s1 rp5_15
    · -- row 6: `P₀₁`
      fin_cases b
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact h_eq0 hs01
      · exact h_eq ea
      · exact h_eq0 f1
      · exact h_eq0 f2
      · exact h_eq0 f3
      · exact h_eq0 f4
    · -- row 7: `P₂₅`
      fin_cases b
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact h_eq0 hs25
      · exact h_eq0 f5
      · exact h_eq0 f6
      · exact h_eq0 f7
      · exact h_eq0 f8
    · -- row 8: `P₀₂`
      fin_cases b
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact h_eq0 hs02
      · exact h_eq eb1
      · exact h_eq eb2
      · exact h_eq ec1
    · -- row 9: `P₁₂`
      fin_cases b
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact h_eq0 hs12
      · exact h_eq ec2
      · exact h_eq eb3
    · -- row 10: `P₀₅`
      fin_cases b
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact h_eq0 hs05
      · exact h_eq eb4
    · -- row 11: `P₁₅`
      fin_cases b
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact h_eq0 hs15
  by_cases h : i.val ≤ j.val
  · unfold pEdgeMatrix12; simp only [h, ↓reduceIte]; exact hupper i j h
  · have h' : j.val ≤ i.val := by omega
    rw [dirEdgeCount_comm, pEdgeMatrix12_symm]
    unfold pEdgeMatrix12; simp only [h', ↓reduceIte]; exact hupper j i h'

private lemma cls12_card (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) (i : Fin 12) :
    (cls12 H e i).card = cls12Size i := by
  have hP1 := conway99_g8915_unique_profile hG hNoL23 e
  obtain ⟨cW0, cR0, cR1, cR2, cR5, _, _, _, _, c01, c02, c12, c05, c15, c25, _, _, _, _⟩ := hP1
  fin_cases i <;> dsimp only [cls12, cls12Size]
  · exact Finset.card_singleton _
  · exact cW0
  · exact cR0
  · exact cR1
  · exact cR2
  · exact cR5
  · exact c01
  · exact c25
  · exact c02
  · exact c12
  · exact c05
  · exact c15

private def cls12OuterSet (k : Fin 11) : Finset (Fin 8) :=
  match k.val with
  | 0 => ∅
  | 1 => {0}
  | 2 => {1}
  | 3 => {2}
  | 4 => {5}
  | 5 => {0, 1}
  | 6 => {2, 5}
  | 7 => {0, 2}
  | 8 => {1, 2}
  | 9 => {0, 5}
  | _ => {1, 5}

private lemma cls12OuterSet_inj : Function.Injective cls12OuterSet := by
  intro a b h; revert a b h; decide

private lemma cls12_disjoint {H : Finset V} (e : g8915 ≃g G.induce (H : Set V))
    {i j : Fin 12} (hij : i ≠ j) :
    Disjoint (cls12 H e i) (cls12 H e j) := by
  have houter : ∀ k : Fin 11, cls12 H e k.succ = attachClass H e (cls12OuterSet k) := by
    intro k; fin_cases k <;> rfl
  have h0_disj : ∀ k : Fin 11, Disjoint (cls12 H e 0) (cls12 H e k.succ) := fun k => by
    rw [houter k]
    refine Finset.disjoint_left.mpr fun v hv0 hvk => ?_
    have hv : v = (e 0).1 := Finset.mem_singleton.mp hv0
    have hvH : v ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvk).1).2
    exact hvH (hv ▸ (e 0).2)
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ kj => exact h0_disj kj
  | succ ki =>
    cases j using Fin.cases with
    | zero => exact (h0_disj ki).symm
    | succ kj =>
      rw [houter ki, houter kj]
      exact attachClass_disjoint e (cls12OuterSet_inj.ne fun h => hij (congrArg Fin.succ h))

/-- **12-Class Quotient Rayleigh Inequality (`0 ≤ rayleighGap12`):**
For ANY `IsConway99 G` with `#L₂(3) = 0`, any induced `H ≅ g8[915]`, and any integer weight vector
`w : Fin 12 → ℤ` satisfying `∑_i cls12Size i * w i = 0`, the exact `12 × 12` Rayleigh gap is
non-negative (`0 ≤ rayleighGap12 (pGraphMask G H e) w`). -/
theorem g8915_profile1_rayleigh_12class (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V))
    (w : Fin 12 → ℤ) (hw : ∑ i : Fin 12, (cls12Size i : ℤ) * w i = 0) :
    0 ≤ rayleighGap12 (pGraphMask G H e) w := by
  let f : V → ℤ := fun v => ∑ i : Fin 12, if v ∈ cls12 H e i then w i else 0
  have hf_sum : ∑ v : V, f v = 0 := by
    dsimp only [f]
    rw [Finset.sum_comm]
    have hterm : ∀ i : Fin 12, (∑ v : V, if v ∈ cls12 H e i then w i else (0 : ℤ)) =
        (cls12Size i : ℤ) * w i := fun i => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hflt : Finset.univ.filter (fun v : V => v ∈ cls12 H e i) = cls12 H e i := by
        ext v; simp
      rw [hflt, cls12_card hG hNoL23 e i]
    rw [Finset.sum_congr rfl fun i _ => hterm i, hw]
  have hf_sq : ∑ v : V, f v * f v =
      ∑ i : Fin 12, (cls12Size i : ℤ) * (w i * w i) := by
    have hexp : ∀ v : V, f v * f v =
        ∑ i : Fin 12, if v ∈ cls12 H e i then w i * w i else 0 := fun v => by
      dsimp only [f]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : v ∈ cls12 H e i
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hji
          have hnj : v ∉ cls12 H e j :=
            Finset.disjoint_left.mp (cls12_disjoint e hji.symm) hi
          simp [hnj]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · simp only [hi, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun v _ => hexp v, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hflt : Finset.univ.filter (fun v : V => v ∈ cls12 H e i) = cls12 H e i := by
      ext v; simp
    rw [hflt, cls12_card hG hNoL23 e i]
  have hf_adj : ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u =
      ∑ i : Fin 12, ∑ j : Fin 12, pEdgeMatrix12 (pGraphMask G H e) i j * (w i * w j) := by
    have hexp : ∀ v u : V, f v * f u =
        ∑ i : Fin 12, ∑ j : Fin 12,
          if v ∈ cls12 H e i ∧ u ∈ cls12 H e j then w i * w j else 0 := fun v u => by
      dsimp only [f]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : v ∈ cls12 H e i <;> by_cases hj : u ∈ cls12 H e j <;> simp [hi, hj]
    simp_rw [hexp]
    have hinner : ∀ v : V,
        (∑ u ∈ G.neighborFinset v, ∑ i : Fin 12, ∑ j : Fin 12,
          if v ∈ cls12 H e i ∧ u ∈ cls12 H e j then w i * w j else (0 : ℤ)) =
        ∑ i : Fin 12, ∑ j : Fin 12, ∑ u ∈ G.neighborFinset v,
          if v ∈ cls12 H e i ∧ u ∈ cls12 H e j then w i * w j else 0 := fun v => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    -- Swap sums cleanly: `v` outer -> `i` outer -> `j` outer
    calc ∑ v : V, ∑ u ∈ G.neighborFinset v, ∑ i : Fin 12, ∑ j : Fin 12,
            (if v ∈ cls12 H e i ∧ u ∈ cls12 H e j then w i * w j else (0 : ℤ))
        = ∑ v : V, ∑ i : Fin 12, ∑ j : Fin 12, ∑ u ∈ G.neighborFinset v,
            (if v ∈ cls12 H e i ∧ u ∈ cls12 H e j then w i * w j else 0) :=
          Finset.sum_congr rfl fun v _ => hinner v
      _ = ∑ i : Fin 12, ∑ v : V, ∑ j : Fin 12, ∑ u ∈ G.neighborFinset v,
            (if v ∈ cls12 H e i ∧ u ∈ cls12 H e j then w i * w j else 0) :=
          Finset.sum_comm
      _ = ∑ i : Fin 12, ∑ j : Fin 12, ∑ v : V, ∑ u ∈ G.neighborFinset v,
            (if v ∈ cls12 H e i ∧ u ∈ cls12 H e j then w i * w j else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin 12, ∑ j : Fin 12, pEdgeMatrix12 (pGraphMask G H e) i j * (w i * w j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← g8915_profile1_edgeMatrix12 hG hNoL23 e i j]
          unfold dirEdgeCount
          rw [Nat.cast_sum, Finset.sum_mul]
          have hstep : ∀ v : V,
              (∑ u ∈ G.neighborFinset v,
                if v ∈ cls12 H e i ∧ u ∈ cls12 H e j then w i * w j else (0 : ℤ)) =
              if v ∈ cls12 H e i then ((G.neighborFinset v ∩ cls12 H e j).card : ℤ) * (w i * w j)
              else 0 := fun v => by
            by_cases hv : v ∈ cls12 H e i
            · simp only [hv, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const,
                nsmul_eq_mul, Finset.filter_mem_eq_inter]
            · simp [hv]
          rw [Finset.sum_congr rfl fun v _ => hstep v, ← Finset.sum_filter]
          congr 1; ext v; simp
  have hray := conway99_rayleigh_le_three_int hG f hf_sum
  unfold rayleighGap12
  rw [← hf_sq, ← hf_adj]
  exact hray

/-! ### Section 4: Headline Zero-FP Profile-1 Classification & `e(W₀, W₀) ∈ {0, 1, 2}` Theorems -/

/-- **Headline Theorem 1 (Complete Exact Classification of All `128` `P`-Graphs):**
In ANY Conway-99 graph with `#L₂(3) = 0` (ZERO symmetry assumption, ZERO floating point), every
induced `H ≅ g8[915] = L₂(3) − v` has its realized `P`-graph mask strictly in the `27 / 128`
surviving masks (`IsSurvivingPGraphMask`), and up to an explicit `g8915Aut g` (`g : Fin 8`),
strictly in the `11` canonical `Aut(g8[915])`-orbits `{1, 2, 3, 6, 7, 8, 9, 24, 25, 36, 37}`. -/
theorem conway99_g8915_pgraph_classification (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    IsSurvivingPGraphMask (pGraphMask G H e) ∧
    ∃ g : Fin 8, pGraphMask G H ((g8915Aut g).trans e) ∈ survivingPOrbits11 := by
  obtain ⟨hge1, hnomix⟩ := g8915_profile1_no_mixed_pnon hG hNoL23 e
  have hle2 : pNonEdgeCount (pGraphMask G H e) ≤ 2 := by
    by_contra hgt
    have hspec : IsRefutedSpecMask (pGraphMask G H e) :=
      ⟨by omega, hnomix, by omega⟩
    obtain ⟨g, hcanon⟩ := aut_maps_spec_to_canon (pGraphMask G H e) hspec
    set e' := (g8915Aut g).trans e
    have hm' : pGraphMask G H e' = pullPMask g (pGraphMask G H e) :=
      pGraphMask_comp_aut H e g
    obtain ⟨⟨hz0, _, hg0⟩, ⟨hz1, _, hg1⟩, ⟨hz2, _, hg2⟩, ⟨hz3, _, hg3⟩⟩ :=
      pGraph_spec_witnesses_cert
    rcases hcanon with h38 | h39 | h102 | h103
    · have hnn := g8915_profile1_rayleigh_12class hG hNoL23 e' (specWitness 0) hz0
      rw [hm', h38, hg0] at hnn; omega
    · have hnn := g8915_profile1_rayleigh_12class hG hNoL23 e' (specWitness 1) hz1
      rw [hm', h39, hg1] at hnn; omega
    · have hnn := g8915_profile1_rayleigh_12class hG hNoL23 e' (specWitness 2) hz2
      rw [hm', h102, hg2] at hnn; omega
    · have hnn := g8915_profile1_rayleigh_12class hG hNoL23 e' (specWitness 3) hz3
      rw [hm', h103, hg3] at hnn; omega
  have hsurv : IsSurvivingPGraphMask (pGraphMask G H e) := ⟨hge1, hnomix, hle2⟩
  obtain ⟨g, hg⟩ := aut_maps_surv_to_orbits11 (pGraphMask G H e) hsurv
  exact ⟨hsurv, g, by rw [pGraphMask_comp_aut]; exact hg⟩

/-- **Headline Theorem 2 (Unconditional Zero-FP Bound `e(W₀, W₀) ∈ {0, 1, 2}` & `e(W₀, W₀) = 2` Pinning):**
Subsuming the `120`-dps `E[W₀, W₀] ≤ 36/7 < 6` spectral certificate with ZERO floating point:
in ANY Conway-99 graph with `#L₂(3) = 0`, every induced `H ≅ g8[915] = L₂(3) − v` satisfies:
1. `|E(P_non)| ≤ 2` and `1 ≤ |E(P)| ≤ 3`,
2. `dirEdgeCount G W₀ W₀ ∈ {0, 2, 4}` (so `e(W₀, W₀) = dirEdgeCount G W₀ W₀ / 2 ∈ {0, 1, 2}`), and
3. Whenever `dirEdgeCount G W₀ W₀ = 4` (`e(W₀, W₀) = 2`), **both `p₀₁ ~ p₂₅`
   (`∀ p01 ∈ attachClass H e {0, 1}, ∀ p25 ∈ attachClass H e {2, 5}, G.Adj p01 p25`) and
   `|E(P_non)| = 2`** hold. -/
theorem conway99_g8915_w0_inner_edges_le_two (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    pNonEdgeCount (pGraphMask G H e) ≤ 2 ∧
    1 ≤ pEdgeCount (pGraphMask G H e) ∧ pEdgeCount (pGraphMask G H e) ≤ 3 ∧
    dirEdgeCount G (attachClass H e ∅) (attachClass H e ∅) ∈ ({0, 2, 4} : Finset ℕ) ∧
    (dirEdgeCount G (attachClass H e ∅) (attachClass H e ∅) = 4 →
      pNonEdgeCount (pGraphMask G H e) = 2 ∧
      ∀ p01 ∈ attachClass H e {0, 1}, ∀ p25 ∈ attachClass H e {2, 5}, G.Adj p01 p25) := by
  have hsurv := (conway99_g8915_pgraph_classification hG hNoL23 e).1
  obtain ⟨hge1, hle3, hnon_le2, h3imp⟩ := pGraph_mask128_counts.2.2.2.2.2.2.2 _ hsurv
  obtain ⟨⟨_, hW0_eq⟩, _, _⟩ := g8915_profile1_df7_identities hG hNoL23 e
  refine ⟨hnon_le2, hge1, hle3, ?_, ?_⟩
  · have hmem : dirEdgeCount G (attachClass H e ∅) (attachClass H e ∅) = 0 ∨
        dirEdgeCount G (attachClass H e ∅) (attachClass H e ∅) = 2 ∨
        dirEdgeCount G (attachClass H e ∅) (attachClass H e ∅) = 4 := by omega
    rcases hmem with h | h | h <;> simp [h]
  · intro h4
    have h3 : pEdgeCount (pGraphMask G H e) = 3 := by omega
    obtain ⟨ha1, hnon2⟩ := h3imp h3
    refine ⟨hnon2, fun p01 hp01 p25 hp25 => ?_⟩
    have hP1 := conway99_g8915_unique_profile hG hNoL23 e
    obtain ⟨_, _, _, _, _, _, _, _, _, c01, _, _, _, _, c25, _, _, _, _⟩ := hP1
    have hdir := (pEdgeBit_eq_dirEdgeCount hG hNoL23 e).1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp c01
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp c25
    rw [hx, Finset.mem_singleton] at hp01; subst hp01
    rw [hy, Finset.mem_singleton] at hp25; subst hp25
    rw [hx, hy, dirEdgeCount_singleton_eq, ha1] at hdir
    by_contra hnadj
    simp [hnadj] at hdir

end G8915Profile1Theory

end Graphs.Conway99
