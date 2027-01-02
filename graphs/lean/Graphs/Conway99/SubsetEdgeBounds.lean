import Graphs.Conway99.CoreProfileEngine
import Graphs.Conway99.DCSoundness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Universal SRG `2`-Path Variance Edge Bounds & Unconditional `K₁₀ == 0` (`|E(H)| ≤ 19`)

Proves the pure combinatorial `t`-shifted `2`-path outer-degree quadratic identity for **ANY**
strongly regular graph `IsStronglyRegular G k lam mu` and **ANY** vertex subset `H : Finset V`,
yielding unconditional induced-subgraph edge ceilings for Conway-99 (`srg(99, 14, 1, 2)`) that
**strictly beat the spectral subset Rayleigh bound** at `|H| ∈ {6, 7, 8, 10, 11, 12}` — and
in particular unconditionally eliminate **ALL** `20`-edge `10`-vertex induced subgraphs (including
both unique `20`-edge `K₁₀` graphs killed in Wave 36):

1. **General SRG `t`-Shifted `2`-Path Outer-Degree Identity (`srg_outer_deg_shifted_quad_eq`):**
   For ANY `IsStronglyRegular G k lam mu`, ANY `H : Finset V`, and ANY `t : ℤ`,
   `0 ≤ ∑_{w ∈ V \ H} (d_H(w) - t)(d_H(w) - t - 1) = |H|(|H|-1)μ + 2|E(H)|(λ - μ + 1) - ∑_{u ∈ H} d_H(u)² - 2t(k|H| - 2|E(H)|) + t(t+1)(|V| - |H|)`.
2. **Conway-99 Specialization & Cauchy-Schwarz Ceiling (`conway99_outer_deg_shifted_quad_bound`):**
   Because `λ - μ + 1 = 0` in Conway-99 (`v = 99, k = 14, λ = 1, μ = 2`),
   `0 ≤ 2|H|(|H|-1) - ∑_{u ∈ H} d_H(u)² - 2t(14|H| - 2|E(H)|) + t(t+1)(99 - |H|)` and
   `(2|E(H)|)² ≤ |H| · (2|H|(|H|-1) - 2t(14|H| - 2|E(H)|) + t(t+1)(99 - |H|))`.
3. **Unconditional Subgraph Edge Bounds for `|H| ∈ {6..12}` (`conway99_subset_edge_bounds_6_to_12`):**
   - `|H| = 6 ⇒ |E(H)| ≤ 9` (vs Rayleigh `11`),
   - `|H| = 7 ⇒ |E(H)| ≤ 12` (vs Rayleigh `13`),
   - `|H| = 8 ⇒ |E(H)| ≤ 14` (vs Rayleigh `15`),
   - `|H| = 9 ⇒ |E(H)| ≤ 18`,
   - **`|H| = 10 ⇒ |E(H)| ≤ 19`** (vs Rayleigh `20`!) and `|E(H)| = 19 ⇒ ∑ d_H(u)² ≤ 154`,
   - `|H| = 11 ⇒ |E(H)| ≤ 22` (vs Rayleigh `23`),
   - `|H| = 12 ⇒ |E(H)| ≤ 24` (vs Rayleigh `26`).
4. **Unconditional `10`-Vertex `20`-Edge & Wave-36 `K₁₀` Impossibility
   (`conway99_no_ten_vertex_twenty_edges`, `conway99_no_w36_killed_k10`):**
   No Conway-99 graph contains ANY `10`-vertex subgraph with `≥ 20` edges (or any `4`-regular
   `10`-vertex subgraph); in particular, BOTH literal Wave-36 `4`-regular `20`-edge Conway-local
   valid `K₁₀` graphs (`w36K10_0`, `5` triangles, mask `1044695044620`, and `w36K10_1`, `4`
   triangles, mask `1044661872288`) are pairwise non-isomorphic AND unconditionally absent from
   every Conway-99 graph!
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: Universal SRG `t`-Shifted `2`-Path Outer-Degree Identity -/

section ShiftedOuterDeg

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma handshaking_subset (H : Finset V) :
    dirEdgeCount G H H = 2 * inducedEdgeCard G H := by
  have h1 : dirEdgeCount G H H = ∑ u : (H : Set V), (G.induce (H : Set V)).degree u := by
    dsimp only [dirEdgeCount]
    rw [← Finset.sum_attach H (fun x => (G.neighborFinset x ∩ H).card)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hux, hxH⟩
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.mem_neighborFinset G _ _).mp hux)
    · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
    · intro y hy
      exact ⟨y.1, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
          ((SimpleGraph.mem_neighborFinset (G.induce (H : Set V)) _ _).mp hy), y.2⟩, rfl⟩
  rw [h1, SimpleGraph.sum_degrees_eq_twice_card_edges]
  rfl

private lemma sum_outer_deg_eq {k lam mu : ℕ} (hG : IsStronglyRegular G k lam mu) (H : Finset V) :
    ∑ w ∈ Finset.univ \ H, (G.neighborFinset w ∩ H).card =
      k * H.card - 2 * inducedEdgeCard G H := by
  have hswap : ∑ w ∈ Finset.univ \ H, (G.neighborFinset w ∩ H).card =
      ∑ u ∈ H, (G.neighborFinset u \ H).card := by
    have hL : ∀ w ∈ Finset.univ \ H, (G.neighborFinset w ∩ H).card =
        ∑ u ∈ H, if G.Adj w u then 1 else 0 := fun w _ => by
      rw [Finset.sum_boole]
      congr 1; ext u; simp [SimpleGraph.mem_neighborFinset, and_comm]
    have hR : ∀ u ∈ H, (G.neighborFinset u \ H).card =
        ∑ w ∈ Finset.univ \ H, if G.Adj w u then 1 else 0 := fun u _ => by
      rw [Finset.sum_boole]
      congr 1; ext w; simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    exact Finset.sum_congr rfl fun u hu => (hR u hu).symm
  have hsum_add : (∑ u ∈ H, (G.neighborFinset u \ H).card) + dirEdgeCount G H H = k * H.card := by
    dsimp only [dirEdgeCount]
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ u ∈ H, (G.neighborFinset u \ H).card + (G.neighborFinset u ∩ H).card = k := by
      intro u _
      rw [Finset.card_sdiff_add_card_inter, hG.deg u]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [handshaking_subset H] at hsum_add
  omega

private lemma sum_outer_deg_falling_eq {k lam mu : ℕ} (hG : IsStronglyRegular G k lam mu)
    (H : Finset V) :
    (∑ w ∈ Finset.univ \ H, (G.neighborFinset w ∩ H).card * ((G.neighborFinset w ∩ H).card - 1)) +
      (∑ u ∈ H, (G.neighborFinset u ∩ H).card * ((G.neighborFinset u ∩ H).card - 1)) =
    2 * inducedEdgeCard G H * lam + (H.card * (H.card - 1) - 2 * inducedEdgeCard G H) * mu := by
  -- Double count ordered 2-paths `(u, v, z)` with `u ∈ H, v ∈ H, u ≠ v, z ~ u, z ~ v`.
  have hL : (∑ w ∈ Finset.univ \ H, (G.neighborFinset w ∩ H).card * ((G.neighborFinset w ∩ H).card - 1)) +
      (∑ u ∈ H, (G.neighborFinset u ∩ H).card * ((G.neighborFinset u ∩ H).card - 1)) =
      ∑ z : V, (G.neighborFinset z ∩ H).card * ((G.neighborFinset z ∩ H).card - 1) := by
    rw [add_comm, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ H)]
  rw [hL]
  have hper_z : ∀ z : V, (G.neighborFinset z ∩ H).card * ((G.neighborFinset z ∩ H).card - 1) =
      ∑ u ∈ H, ∑ v ∈ H.erase u, if G.Adj z u ∧ G.Adj z v then 1 else 0 := by
    intro z
    let Nz := G.neighborFinset z ∩ H
    have h1 : Nz.card * (Nz.card - 1) = ∑ u ∈ Nz, (Nz.erase u).card := by
      have hpt : ∀ u ∈ Nz, (Nz.erase u).card = Nz.card - 1 := fun u hu =>
        Finset.card_erase_of_mem hu
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
    rw [h1]
    have h2 : ∑ u ∈ Nz, (Nz.erase u).card =
        ∑ u ∈ H, if G.Adj z u then (Nz.erase u).card else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext u; simp [Nz, SimpleGraph.mem_neighborFinset, and_comm]
    rw [h2]
    refine Finset.sum_congr rfl fun u hu => ?_
    by_cases hzu : G.Adj z u
    · rw [ite_eq_left hzu]
      have h3 : (Nz.erase u).card = ∑ v ∈ H.erase u, if G.Adj z v then 1 else 0 := by
        rw [Finset.sum_boole]
        congr 1; ext v; simp only [Nz, Finset.mem_erase, Finset.mem_inter,
          SimpleGraph.mem_neighborFinset, Finset.mem_filter]; tauto
      rw [h3]
      refine Finset.sum_congr rfl fun v _ => by simp [hzu]
    · rw [ite_eq_right hzu]
      symm; exact Finset.sum_eq_zero fun v _ => by simp [hzu]
  simp_rw [hper_z]
  rw [Finset.sum_comm]
  have hswap2 : (∑ u ∈ H, ∑ z : V, ∑ v ∈ H.erase u, if G.Adj z u ∧ G.Adj z v then 1 else 0) =
      ∑ u ∈ H, ∑ v ∈ H.erase u, (G.neighborFinset u ∩ G.neighborFinset v).card := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Finset.sum_boole, Nat.cast_id]
    congr 1; ext z; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
  rw [hswap2]
  have hsplit : ∀ u ∈ H, (∑ v ∈ H.erase u, (G.neighborFinset u ∩ G.neighborFinset v).card) =
      (G.neighborFinset u ∩ H).card * lam +
      ((H.card - 1) - (G.neighborFinset u ∩ H).card) * mu := by
    intro u hu
    have hpt : ∀ v ∈ H.erase u, (G.neighborFinset u ∩ G.neighborFinset v).card =
        if G.Adj u v then lam else mu := by
      intro v hv
      have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
      by_cases huv : G.Adj u v
      · rw [ite_eq_left huv, hG.adj_common huv]
      · rw [ite_eq_right huv, hG.nonadj_common hne huv]
    rw [Finset.sum_congr rfl hpt]
    have hsub : G.neighborFinset u ∩ H ⊆ H.erase u := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨huv, hvH⟩
      exact Finset.mem_erase.mpr
        ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G _ _).mp huv)).symm, hvH⟩
    have hpart : (H.erase u) = (G.neighborFinset u ∩ H) ∪ ((H.erase u) \ (G.neighborFinset u ∩ H)) :=
      (Finset.union_sdiff_of_subset hsub).symm
    rw [hpart, Finset.sum_union Finset.disjoint_sdiff]
    have hA : ∑ v ∈ G.neighborFinset u ∩ H, (if G.Adj u v then lam else mu) =
        (G.neighborFinset u ∩ H).card * lam := by
      rw [Finset.sum_congr rfl fun v hv => ite_eq_left ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hv).1),
        Finset.sum_const, smul_eq_mul]
    have hB : ∑ v ∈ (H.erase u) \ (G.neighborFinset u ∩ H), (if G.Adj u v then lam else mu) =
        ((H.card - 1) - (G.neighborFinset u ∩ H).card) * mu := by
      have hna : ∀ v ∈ (H.erase u) \ (G.neighborFinset u ∩ H), ¬ G.Adj u v := fun v hv hadj => by
        rcases Finset.mem_sdiff.mp hv with ⟨hve, hni⟩
        exact hni (Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, (Finset.mem_erase.mp hve).2⟩)
      rw [Finset.sum_congr rfl fun v hv => ite_eq_right (hna v hv), Finset.sum_const, smul_eq_mul,
        Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem hu]
    rw [hA, hB]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hdir : ∑ u ∈ H, (G.neighborFinset u ∩ H).card = 2 * inducedEdgeCard G H :=
    handshaking_subset H
  have hrem : ∑ u ∈ H, (H.card - 1 - (G.neighborFinset u ∩ H).card) =
      H.card * (H.card - 1) - 2 * inducedEdgeCard G H := by
    have hle : ∀ u ∈ H, (G.neighborFinset u ∩ H).card ≤ H.card - 1 := by
      intro u hu
      have hsub : G.neighborFinset u ∩ H ⊆ H.erase u := by
        intro v hv
        rcases Finset.mem_inter.mp hv with ⟨huv, hvH⟩
        exact Finset.mem_erase.mpr
          ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G _ _).mp huv)).symm, hvH⟩
      calc (G.neighborFinset u ∩ H).card ≤ (H.erase u).card := Finset.card_le_card hsub
        _ = H.card - 1 := Finset.card_erase_of_mem hu
    have hadd : (∑ u ∈ H, (H.card - 1 - (G.neighborFinset u ∩ H).card)) +
        (∑ u ∈ H, (G.neighborFinset u ∩ H).card) = H.card * (H.card - 1) := by
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun u hu => Nat.sub_add_cancel (hle u hu),
        Finset.sum_const, smul_eq_mul]
    rw [hdir] at hadd; omega
  rw [hdir, hrem]

/-- **Universal SRG `t`-Shifted `2`-Path Outer-Degree Identity (`srg_outer_deg_shifted_quad_eq`):**
For ANY strongly regular graph `IsStronglyRegular G k lam mu`, ANY vertex subset `H : Finset V`,
and ANY integer shift `t : ℤ`:
`0 ≤ ∑_{w ∉ H} (d_H(w) - t)(d_H(w) - t - 1) = |H|(|H|-1)μ + 2|E(H)|(λ - μ + 1) - ∑_{u ∈ H} d_H(u)² - 2t(k|H| - 2|E(H)|) + t(t+1)(|V| - |H|)`. -/
theorem srg_outer_deg_shifted_quad_eq {k lam mu : ℕ} (hG : IsStronglyRegular G k lam mu)
    (H : Finset V) (t : ℤ) :
    0 ≤ ∑ w ∈ Finset.univ \ H,
          (((G.neighborFinset w ∩ H).card : ℤ) - t) *
          (((G.neighborFinset w ∩ H).card : ℤ) - t - 1) ∧
    (∑ w ∈ Finset.univ \ H,
        (((G.neighborFinset w ∩ H).card : ℤ) - t) *
        (((G.neighborFinset w ∩ H).card : ℤ) - t - 1)) =
      (H.card : ℤ) * ((H.card : ℤ) - 1) * (mu : ℤ) +
      2 * (inducedEdgeCard G H : ℤ) * ((lam : ℤ) - (mu : ℤ) + 1) -
      (∑ u ∈ H, ((G.neighborFinset u ∩ H).card : ℤ) ^ 2) -
      2 * t * ((k : ℤ) * (H.card : ℤ) - 2 * (inducedEdgeCard G H : ℤ)) +
      t * (t + 1) * ((Fintype.card V : ℤ) - (H.card : ℤ)) := by
  have hnn : 0 ≤ ∑ w ∈ Finset.univ \ H,
      (((G.neighborFinset w ∩ H).card : ℤ) - t) *
      (((G.neighborFinset w ∩ H).card : ℤ) - t - 1) := by
    refine Finset.sum_nonneg fun w _ => ?_
    set x : ℤ := ((G.neighborFinset w ∩ H).card : ℤ) - t
    have hcases : x ≤ 0 ∨ 1 ≤ x := by omega
    rcases hcases with h | h <;> nlinarith
  refine ⟨hnn, ?_⟩
  -- Cast `n * (n - 1)` to `ℤ` safely for every `n : ℕ` (works even when `n = 0`!)
  have hfall_cast : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    intro n; cases n with | zero => simp | succ m => push_cast; ring
  have h2E_le_H : 2 * inducedEdgeCard G H ≤ H.card * (H.card - 1) := by
    rw [← handshaking_subset H]
    calc dirEdgeCount G H H
        ≤ ∑ _u ∈ H, (H.card - 1) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hsub : G.neighborFinset u ∩ H ⊆ H.erase u := by
            intro v hv
            rcases Finset.mem_inter.mp hv with ⟨huv, hvH⟩
            exact Finset.mem_erase.mpr
              ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G _ _).mp huv)).symm, hvH⟩
          calc (G.neighborFinset u ∩ H).card ≤ (H.erase u).card := Finset.card_le_card hsub
            _ = H.card - 1 := Finset.card_erase_of_mem hu
      _ = H.card * (H.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have h2E_le_kH : 2 * inducedEdgeCard G H ≤ k * H.card := by
    rw [← handshaking_subset H]
    calc dirEdgeCount G H H
        ≤ ∑ _u ∈ H, k := Finset.sum_le_sum fun u _ => by
          calc (G.neighborFinset u ∩ H).card ≤ (G.neighborFinset u).card :=
                Finset.card_le_card Finset.inter_subset_left
            _ = k := hG.deg u
      _ = k * H.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum1 : ∑ w ∈ Finset.univ \ H, ((G.neighborFinset w ∩ H).card : ℤ) =
      (k : ℤ) * (H.card : ℤ) - 2 * (inducedEdgeCard G H : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (sum_outer_deg_eq hG H)
    push_cast [h2E_le_kH] at h
    exact h
  have hsum2 : (∑ w ∈ Finset.univ \ H,
        ((G.neighborFinset w ∩ H).card : ℤ) * (((G.neighborFinset w ∩ H).card : ℤ) - 1)) =
      (H.card : ℤ) * ((H.card : ℤ) - 1) * (mu : ℤ) +
      2 * (inducedEdgeCard G H : ℤ) * ((lam : ℤ) - (mu : ℤ) + 1) -
      ∑ u ∈ H, ((G.neighborFinset u ∩ H).card : ℤ) ^ 2 := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (sum_outer_deg_falling_eq hG H)
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_sub h2E_le_H] at h
    simp_rw [hfall_cast] at h
    have hH_sum : ∑ u ∈ H, ((G.neighborFinset u ∩ H).card : ℤ) =
        2 * (inducedEdgeCard G H : ℤ) := by
      have hh := congrArg (Nat.cast : ℕ → ℤ) (handshaking_subset (G := G) H)
      dsimp only [dirEdgeCount] at hh
      push_cast at hh; exact hh
    have hH_fall : ∑ u ∈ H, ((G.neighborFinset u ∩ H).card : ℤ) *
        (((G.neighborFinset u ∩ H).card : ℤ) - 1) =
        (∑ u ∈ H, ((G.neighborFinset u ∩ H).card : ℤ) ^ 2) - 2 * (inducedEdgeCard G H : ℤ) := by
      rw [← hH_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hH_fall] at h
    push_cast at h
    linarith
  have hcard_sdiff : ((Finset.univ \ H).card : ℤ) = (Fintype.card V : ℤ) - (H.card : ℤ) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ,
      Nat.cast_sub (Finset.card_le_univ H)]
  have hexpand : ∀ w ∈ Finset.univ \ H,
      (((G.neighborFinset w ∩ H).card : ℤ) - t) * (((G.neighborFinset w ∩ H).card : ℤ) - t - 1) =
      ((G.neighborFinset w ∩ H).card : ℤ) * (((G.neighborFinset w ∩ H).card : ℤ) - 1) -
      2 * t * ((G.neighborFinset w ∩ H).card : ℤ) + t * (t + 1) := fun _ _ => by ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hsum1, hsum2, hcard_sdiff]
  ring

/-- **Conway-99 `t`-Shifted `2`-Path Variance & Cauchy-Schwarz Ceiling (`conway99_outer_deg_shifted_quad_bound`):**
In ANY Conway-99 graph `G = srg(99, 14, 1, 2)`, every `H : Finset V` and every `t : ℤ` satisfy:
1. `∑_{u ∈ H} d_H(u)² ≤ 2|H|(|H|-1) - 2t(14|H| - 2|E(H)|) + t(t+1)(99 - |H|)`, and
2. `(2|E(H)|)² ≤ |H| · (2|H|(|H|-1) - 2t(14|H| - 2|E(H)|) + t(t+1)(99 - |H|))`. -/
theorem conway99_outer_deg_shifted_quad_bound (hG : IsConway99 G) (H : Finset V) (t : ℤ) :
    (∑ u ∈ H, ((G.neighborFinset u ∩ H).card : ℤ) ^ 2) ≤
      2 * (H.card : ℤ) * ((H.card : ℤ) - 1) -
      2 * t * (14 * (H.card : ℤ) - 2 * (inducedEdgeCard G H : ℤ)) +
      t * (t + 1) * (99 - (H.card : ℤ)) ∧
    (2 * (inducedEdgeCard G H : ℤ)) ^ 2 ≤
      (H.card : ℤ) * (2 * (H.card : ℤ) * ((H.card : ℤ) - 1) -
        2 * t * (14 * (H.card : ℤ) - 2 * (inducedEdgeCard G H : ℤ)) +
        t * (t + 1) * (99 - (H.card : ℤ))) := by
  have ⟨hnn, heq⟩ := srg_outer_deg_shifted_quad_eq hG.toIsStronglyRegular H t
  rw [hG.card_eq] at heq
  have h1 : (∑ u ∈ H, ((G.neighborFinset u ∩ H).card : ℤ) ^ 2) ≤
      2 * (H.card : ℤ) * ((H.card : ℤ) - 1) -
      2 * t * (14 * (H.card : ℤ) - 2 * (inducedEdgeCard G H : ℤ)) +
      t * (t + 1) * (99 - (H.card : ℤ)) := by
    push_cast at heq; linarith
  -- Cauchy-Schwarz: `0 ≤ ∑ u ∈ H, ∑ v ∈ H, (d u - d v)² = 2 |H| ∑ d² - 2 (∑ d)²`
  have hcs : (2 * (inducedEdgeCard G H : ℤ)) ^ 2 ≤
      (H.card : ℤ) * (∑ u ∈ H, ((G.neighborFinset u ∩ H).card : ℤ) ^ 2) := by
    let d : V → ℤ := fun u => ((G.neighborFinset u ∩ H).card : ℤ)
    have hsum_d : ∑ u ∈ H, d u = 2 * (inducedEdgeCard G H : ℤ) := by
      have hh := congrArg (Nat.cast : ℕ → ℤ) (handshaking_subset (G := G) H)
      dsimp only [dirEdgeCount] at hh; push_cast at hh; exact hh
    have hsq_nn : 0 ≤ ∑ u ∈ H, ∑ v ∈ H, (d u - d v) ^ 2 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
    have hexp : ∑ u ∈ H, ∑ v ∈ H, (d u - d v) ^ 2 =
        2 * (H.card : ℤ) * (∑ u ∈ H, d u ^ 2) - 2 * (∑ u ∈ H, d u) ^ 2 := by
      have hpt : ∀ u ∈ H, ∑ v ∈ H, (d u - d v) ^ 2 =
          (H.card : ℤ) * d u ^ 2 - 2 * d u * (∑ v ∈ H, d v) + ∑ v ∈ H, d v ^ 2 := by
        intro u _
        have hp : ∀ v ∈ H, (d u - d v) ^ 2 = d u ^ 2 - 2 * d u * d v + d v ^ 2 := fun _ _ => by ring
        rw [Finset.sum_congr rfl hp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hmid : ∑ u ∈ H, 2 * d u * (∑ v ∈ H, d v) = 2 * (∑ u ∈ H, d u) ^ 2 := by
        rw [← Finset.sum_mul]
        have h2 : ∑ u ∈ H, 2 * d u = 2 * ∑ u ∈ H, d u := (Finset.mul_sum ..).symm
        rw [h2]; ring
      rw [hmid]; ring
    rw [hsum_d] at hexp
    linarith
  have hH_nn : (0 : ℤ) ≤ (H.card : ℤ) := Int.natCast_nonneg _
  exact ⟨h1, le_trans hcs (mul_le_mul_of_nonneg_left h1 hH_nn)⟩

/-- **Unconditional Conway-99 Subgraph Edge Bounds for `|H| ∈ {6..12}`
(`conway99_subset_edge_bounds_6_to_12`):**
Strictly sharpens the spectral subset Rayleigh bound at `|H| ∈ {6, 7, 8, 10, 11, 12}` in ANY
Conway-99 graph (zero symmetry, zero `#L₂(3) = 0`):
- `|H| = 6 ⇒ |E(H)| ≤ 9` (Rayleigh `11`);
- `|H| = 7 ⇒ |E(H)| ≤ 12` (Rayleigh `13`);
- `|H| = 8 ⇒ |E(H)| ≤ 14` (Rayleigh `15`);
- `|H| = 9 ⇒ |E(H)| ≤ 18`;
- **`|H| = 10 ⇒ |E(H)| ≤ 19`** (Rayleigh `20`!) and `|E(H)| = 19 ⇒ ∑_{u ∈ H} d_H(u)² ≤ 154`;
- `|H| = 11 ⇒ |E(H)| ≤ 22` (Rayleigh `23`);
- `|H| = 12 ⇒ |E(H)| ≤ 24` (Rayleigh `26`). -/
theorem conway99_subset_edge_bounds_6_to_12 (hG : IsConway99 G) (H : Finset V) :
    (H.card = 6 → inducedEdgeCard G H ≤ 9) ∧
    (H.card = 7 → inducedEdgeCard G H ≤ 12) ∧
    (H.card = 8 → inducedEdgeCard G H ≤ 14) ∧
    (H.card = 9 → inducedEdgeCard G H ≤ 18) ∧
    (H.card = 10 → inducedEdgeCard G H ≤ 19) ∧
    (H.card = 10 → inducedEdgeCard G H = 19 →
      ∑ u ∈ H, (G.neighborFinset u ∩ H).card ^ 2 ≤ 154) ∧
    (H.card = 11 → inducedEdgeCard G H ≤ 22) ∧
    (H.card = 12 → inducedEdgeCard G H ≤ 24) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h6
    have h := (conway99_outer_deg_shifted_quad_bound hG H 0).2
    rw [h6] at h; norm_num at h
    set E : ℤ := (inducedEdgeCard G H : ℤ)
    have : E ≤ 9 := by nlinarith
    exact Int.ofNat_le.mp this
  · intro h7
    have h := (conway99_outer_deg_shifted_quad_bound hG H 0).2
    rw [h7] at h; norm_num at h
    set E : ℤ := (inducedEdgeCard G H : ℤ)
    have : E ≤ 12 := by nlinarith
    exact Int.ofNat_le.mp this
  · intro h8
    have h := (conway99_outer_deg_shifted_quad_bound hG H 0).2
    rw [h8] at h; norm_num at h
    set E : ℤ := (inducedEdgeCard G H : ℤ)
    have : E ≤ 14 := by nlinarith
    exact Int.ofNat_le.mp this
  · intro h9
    have h := (conway99_outer_deg_shifted_quad_bound hG H 0).2
    rw [h9] at h; norm_num at h
    set E : ℤ := (inducedEdgeCard G H : ℤ)
    have : E ≤ 18 := by nlinarith
    exact Int.ofNat_le.mp this
  · intro h10
    have h := (conway99_outer_deg_shifted_quad_bound hG H 1).2
    rw [h10] at h; norm_num at h
    set E : ℤ := (inducedEdgeCard G H : ℤ)
    have : E ≤ 19 := by nlinarith
    exact Int.ofNat_le.mp this
  · intro h10 h19
    have h := (conway99_outer_deg_shifted_quad_bound hG H 1).1
    rw [h10, h19] at h; norm_num at h
    have hcast : ((∑ u ∈ H, (G.neighborFinset u ∩ H).card ^ 2 : ℕ) : ℤ) ≤ 154 := by
      push_cast; exact h
    exact Int.ofNat_le.mp hcast
  · intro h11
    have h := (conway99_outer_deg_shifted_quad_bound hG H 1).2
    rw [h11] at h; norm_num at h
    set E : ℤ := (inducedEdgeCard G H : ℤ)
    have : E ≤ 22 := by nlinarith
    exact Int.ofNat_le.mp this
  · intro h12
    have h := (conway99_outer_deg_shifted_quad_bound hG H 1).2
    rw [h12] at h; norm_num at h
    set E : ℤ := (inducedEdgeCard G H : ℤ)
    have : E ≤ 24 := by nlinarith
    exact Int.ofNat_le.mp this

/-- **Unconditional Impossibility of Any `10`-Vertex `≥ 20`-Edge or `4`-Regular Subgraph
(`conway99_no_ten_vertex_twenty_edges`):**
In ANY Conway-99 graph `G = srg(99, 14, 1, 2)`, every `10`-vertex induced subgraph `H` has at most
`19` edges; hence NO `10`-vertex subgraph with `≥ 20` edges and NO `4`-regular `10`-vertex
subgraph exists! -/
theorem conway99_no_ten_vertex_twenty_edges (hG : IsConway99 G) (H : Finset V) (h10 : H.card = 10) :
    inducedEdgeCard G H ≤ 19 ∧
    ¬ (20 ≤ inducedEdgeCard G H) ∧
    ¬ (∀ u ∈ H, (G.neighborFinset u ∩ H).card = 4) := by
  have hle := (conway99_subset_edge_bounds_6_to_12 hG H).2.2.2.2.1 h10
  refine ⟨hle, by omega, fun hreg => ?_⟩
  have hdir : dirEdgeCount G H H = 40 := by
    dsimp only [dirEdgeCount]
    rw [Finset.sum_congr rfl hreg, Finset.sum_const, smul_eq_mul, h10]
  have hshake := handshaking_subset (G := G) H
  omega

end ShiftedOuterDeg

/-! ### Section 2: Concrete Wave-36 Killed `20`-Edge `K₁₀` Graphs (`N_{K₁₀} == 0`) -/

section Wave36K10

/-- First unique `4`-regular `20`-edge `10`-vertex Conway-local valid graph killed in Wave 36
(`cert_w36_spectral_profile_refutations.json`, `witness_j9 = 5306`, `k_local_idx = 9`, `5` triangles). -/
def w36K10_0 : SimpleGraph (Fin 10) := maskGraph 10 1044695044620

/-- Second unique `4`-regular `20`-edge `10`-vertex Conway-local valid graph killed in Wave 36
(`cert_w36_spectral_profile_refutations.json`, `witness_j9 = 5302`, `k_local_idx = 11`, `4` triangles). -/
def w36K10_1 : SimpleGraph (Fin 10) := maskGraph 10 1044661872288

instance : DecidableRel w36K10_0.Adj := by unfold w36K10_0; infer_instance
instance : DecidableRel w36K10_1.Adj := by unfold w36K10_1; infer_instance

/-- Ordered triangle count `∑_{u,v,w} [u ~ v ∧ v ~ w ∧ u ~ w]` of a `10`-vertex mask graph. -/
private def orderedTriangles10 (adjMask : ℕ) : ℕ :=
  sumRangeNat 10 fun u => sumRangeNat 10 fun v => sumRangeNat 10 fun w =>
    if maskAdj adjMask u v && maskAdj adjMask v w && maskAdj adjMask u w then 1 else 0

private lemma orderedTriangles10_eq_card (adjMask : ℕ) :
    orderedTriangles10 adjMask =
      (Finset.univ.filter fun t : Fin 10 × Fin 10 × Fin 10 =>
        (maskGraph 10 adjMask).Adj t.1 t.2.1 ∧
        (maskGraph 10 adjMask).Adj t.2.1 t.2.2 ∧
        (maskGraph 10 adjMask).Adj t.1 t.2.2).card := by
  dsimp only [orderedTriangles10]
  simp_rw [sumRangeNat_eq_fin_sum]
  rw [Finset.card_filter]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => ?_
  exact if_congr (by simp [maskGraph, Bool.and_eq_true, and_assoc]) rfl rfl

private lemma w36_no_4reg_10 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsConway99 G) (H : Finset V) (adjMask : ℕ)
    (hdeg : allRange 10 (fun u => degM 10 adjMask u == 4) = true) :
    IsEmpty (maskGraph 10 adjMask ≃g G.induce (H : Set V)) := by
  refine ⟨fun e => ?_⟩
  have hH10 : H.card = 10 := by
    have h1 := Fintype.card_congr e.toEquiv
    simpa using h1.symm
  have hall := (allRange_eq_true_iff 10 _).mp hdeg
  refine (conway99_no_ten_vertex_twenty_edges hG H hH10).2.2 fun x hx => ?_
  set u : Fin 10 := e.symm ⟨x, hx⟩
  have hdu : ((maskGraph 10 adjMask).neighborFinset u).card = 4 := by
    have hu4 : degM 10 adjMask u.val = 4 := beq_iff_eq.mp (hall u)
    rw [← hu4, degM, sumRangeNat_indicator_eq_filter_card]
    congr 1; ext v; rw [SimpleGraph.mem_neighborFinset]; simp [maskGraph]
  have hbij : (G.neighborFinset x ∩ H).card = ((maskGraph 10 adjMask).neighborFinset u).card := by
    refine Finset.card_bij (fun y hy => e.symm ⟨y, (Finset.mem_inter.mp hy).2⟩) ?_ ?_ ?_
    · intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hxy, hyH⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact e.map_rel_iff.mp (by simpa [u] using (SimpleGraph.mem_neighborFinset G _ _).mp hxy)
    · intro y₁ _ y₂ _ h
      have := congrArg (fun z => (e z).1) h; simpa using this
    · intro v hv
      have huv : G.Adj x (e v).1 := by
        have := e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)
        simpa [u] using this
      exact ⟨(e v).1, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr huv, (e v).2⟩, by simp⟩
  rw [hbij, hdu]

/-- **Wave-36 Headline Unconditional `K₁₀ == 0` Theorem (`conway99_no_w36_killed_k10`):**
Certifies ALL properties of both Wave-36 killed `20`-edge `10`-vertex graphs `w36K10_0` and `w36K10_1`:
1. Both are `4`-regular (`20` edges) and Conway-local valid (`cn ≤ 1` for adjacent pairs, `cn ≤ 2`
   for non-adjacent pairs);
2. They are genuinely **non-isomorphic** (`IsEmpty (w36K10_0 ≃g w36K10_1)`, distinguished by
   `30` vs `24` ordered triangles, i.e., `5` vs `4` triangles);
3. For **ANY** Conway-99 graph `G = srg(99, 14, 1, 2)` and **ANY** `H : Finset V`, NEITHER graph
   appears as an induced subgraph (`IsEmpty (w36K10_0 ≃g G.induce H) ∧ IsEmpty (w36K10_1 ≃g G.induce H)`). -/
theorem conway99_no_w36_killed_k10 :
    -- Both are 4-regular and Conway-local valid
    (allRange 10 (fun u => degM 10 1044695044620 u == 4) = true) ∧
    (allRange 10 (fun u => allRange 10 (fun v =>
      !(u < v) || (cnM 10 1044695044620 u v ≤ if maskAdj 1044695044620 u v then 1 else 2))) = true) ∧
    (allRange 10 (fun u => degM 10 1044661872288 u == 4) = true) ∧
    (allRange 10 (fun u => allRange 10 (fun v =>
      !(u < v) || (cnM 10 1044661872288 u v ≤ if maskAdj 1044661872288 u v then 1 else 2))) = true) ∧
    -- Pairwise non-isomorphic (5 vs 4 triangles)
    IsEmpty (w36K10_0 ≃g w36K10_1) ∧
    -- Both are unconditionally impossible as induced subgraphs of ANY Conway-99 graph
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      IsConway99 G → ∀ (H : Finset V),
        IsEmpty (w36K10_0 ≃g G.induce (H : Set V)) ∧
        IsEmpty (w36K10_1 ≃g G.induce (H : Set V)) := by
  have hdeg0 : allRange 10 (fun u => degM 10 1044695044620 u == 4) = true := by decide
  have hcn0 : allRange 10 (fun u => allRange 10 (fun v =>
      !(u < v) || (cnM 10 1044695044620 u v ≤ if maskAdj 1044695044620 u v then 1 else 2))) = true := by
    decide
  have hdeg1 : allRange 10 (fun u => degM 10 1044661872288 u == 4) = true := by decide
  have hcn1 : allRange 10 (fun u => allRange 10 (fun v =>
      !(u < v) || (cnM 10 1044661872288 u v ≤ if maskAdj 1044661872288 u v then 1 else 2))) = true := by
    decide
  have hnoniso : IsEmpty (w36K10_0 ≃g w36K10_1) := ⟨fun iso => by
    have htri0 : orderedTriangles10 1044695044620 = 30 := by decide
    have htri1 : orderedTriangles10 1044661872288 = 24 := by decide
    have hbij : (Finset.univ.filter fun t : Fin 10 × Fin 10 × Fin 10 =>
        (maskGraph 10 1044695044620).Adj t.1 t.2.1 ∧
        (maskGraph 10 1044695044620).Adj t.2.1 t.2.2 ∧
        (maskGraph 10 1044695044620).Adj t.1 t.2.2).card =
      (Finset.univ.filter fun t : Fin 10 × Fin 10 × Fin 10 =>
        (maskGraph 10 1044661872288).Adj t.1 t.2.1 ∧
        (maskGraph 10 1044661872288).Adj t.2.1 t.2.2 ∧
        (maskGraph 10 1044661872288).Adj t.1 t.2.2).card := by
      refine Finset.card_bij (fun t _ => (iso t.1, iso t.2.1, iso t.2.2)) ?_ ?_ ?_
      · intro t ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2, h3⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          iso.map_rel_iff.mpr h1, iso.map_rel_iff.mpr h2, iso.map_rel_iff.mpr h3⟩
      · intro t₁ _ t₂ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (iso.injective h.1) (Prod.ext (iso.injective h.2.1) (iso.injective h.2.2))
      · intro t ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2, h3⟩
        refine ⟨(iso.symm t.1, iso.symm t.2.1, iso.symm t.2.2), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, by simp⟩
        · exact iso.symm.map_rel_iff.mpr h1
        · exact iso.symm.map_rel_iff.mpr h2
        · exact iso.symm.map_rel_iff.mpr h3
    rw [← orderedTriangles10_eq_card, ← orderedTriangles10_eq_card] at hbij
    omega⟩
  exact ⟨hdeg0, hcn0, hdeg1, hcn1, hnoniso, fun hG H =>
    ⟨w36_no_4reg_10 hG H 1044695044620 hdeg0, w36_no_4reg_10 hG H 1044661872288 hdeg1⟩⟩

end Wave36K10

end Graphs.Conway99
