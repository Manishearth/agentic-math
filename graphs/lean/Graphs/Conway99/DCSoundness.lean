import Graphs.Conway99.P2V0Kernel50
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact `REC_DC = 6` Pure-SRG Twin Double-Counting Soundness (`dc_deg_s_min_exact` & `eval_dc_exact`)

Formalizes the exact integer soundness of the `REC_DC = 6` twin-pair double-counting certificate
verifier (`moore57/conway99/g8915/src/srg_theory.rs`: `dc_deg_s_min_exact` and
`eval_dc_exact_i128`) for **ANY** strongly regular graph `srg(v, k, λ, μ)` and **ANY**
Conway-99 graph `srg(99, 14, 1, 2)` — in pure `ℕ`/`ℤ` arithmetic (**zero floating point, zero
`native_decide`, zero extra axioms**):

1. **General Strongly Regular Graph Parameters (`IsStronglyRegular`)**:
   Bridges `IsConwayFamily G k` (`srg(v, k, 1, 2)`) and `IsConway99 G` (`srg(99, 14, 1, 2)`) to
   general `(k, λ, μ)` strongly regular graphs so every soundness theorem applies uniformly to
   all SRGs (including `srg(99, 14, 1, 2)`).
2. **Pairwise-Disjoint Contained-Anchor Degree Lower Bound (`srg_dc_deg_s_min_declarative_sound`,
   `srg_dc_deg_s_min_exact_sound`)**:
   For any sound partial assignment `adjT u ⊆ N_G(u) ⊆ adjP u`, anchor set `S`, and vertex `w`,
   every contained anchor `p ∈ S \ {w}` with `adjP p ⊆ S` traps `N_G(w) ∩ N_G(p)` inside
   `M_p = (adjP p ∩ adjP w ∩ S) \ {w, p}`, yielding
   `|N_G(w) ∩ M_p| ≥ max(tgt_min(w, p), |adjT w ∩ M_p|)`. Proves both the declarative
   pairwise-disjoint finset bound AND the literal `List.foldl` greedy algorithm
   (`dcDegSMinExact`, matching `srg_theory.rs` `dc_deg_s_min_exact` line-for-line).
3. **Exact `eval_dc_exact_i128` Soundness & Conway-99 UNSAT Certification
   (`srg_dc_disjoint_compl_of_cn_s_min`, `srg_eval_dc_exact_sound`,
   `conway99_rec_dc_unsat_sound`)**:
   Reusing `twin_pair_double_count_and_zero_slack` from `Graphs.Conway99.P2V0Kernel50`, proves
   that for ANY sound partial assignment `(adjT, adjP)` of ANY `IsStronglyRegular G k lam mu`
   (and ANY `IsConway99 G`), any witness tuple `(S, (w₁, w₂), X, extraV)` with
   `cn_S_min(w₁, w₂) ≥ tgt_max(w₁, w₂)` satisfies:
   - `Disjoint (N_G(w₁) ∩ Sᶜ) (N_G(w₂) ∩ Sᶜ)` (so `u_lo(v) > 1` on any `v ∈ extraV` is an
     immediate contradiction);
   - `lhs_min + ∑_{v ∈ extraV} delta_min(v) ≤ rhs_max` (both in coordinate-free doubled form and
     in the exact `Fin m`-indexed unordered-pair form of `eval_dc_exact_i128`), so
     `lhs_min + sum_delta_min > rhs_max` unconditionally certifies **UNSAT** over every SRG /
     Conway-99 completion!
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: General Strongly Regular Graph Parameters & Sound Partial Assignments -/

section StronglyRegular

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A finite simple graph `G` is strongly regular with parameters `(k, lam, mu)` if every vertex
has degree `k`, every adjacent pair has `lam` common neighbors, and every distinct non-adjacent
pair has `mu` common neighbors. -/
structure IsStronglyRegular (G : SimpleGraph V) [DecidableRel G.Adj] (k lam mu : ℕ) : Prop where
  deg : ∀ v : V, (G.neighborFinset v).card = k
  adj_common : ∀ ⦃u v : V⦄, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card = lam
  nonadj_common : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
    (G.neighborFinset u ∩ G.neighborFinset v).card = mu

/-- Every Conway-family graph `srg(v, k, 1, 2)` is strongly regular with `(k, 1, 2)`. -/
lemma IsConwayFamily.toIsStronglyRegular {k : ℕ} (h : IsConwayFamily G k) :
    IsStronglyRegular G k 1 2 where
  deg := h.deg
  adj_common := h.adj_common
  nonadj_common := h.nonadj_common

/-- Every Conway-99 graph is strongly regular with `(14, 1, 2)`. -/
lemma IsConway99.toIsStronglyRegular (h : IsConway99 G) :
    IsStronglyRegular G 14 1 2 :=
  h.srg.toIsStronglyRegular

/-- Common-neighbor count lower bound `tgt_min(a, b)` under partial assignment `(adjT, adjP)`
(matching `srg_theory.rs` lines 346–352 and 442–448). -/
def dcTgtMin (adjT adjP : V → Finset V) (lam mu : ℕ) (a b : V) : ℕ :=
  if b ∈ adjT a then lam
  else if b ∉ adjP a then mu
  else min lam mu

/-- Common-neighbor count upper bound `tgt_max(a, b)` under partial assignment `(adjT, adjP)`
(matching `srg_theory.rs` lines 427–433 and 454–460). -/
def dcTgtMax (adjT adjP : V → Finset V) (lam mu : ℕ) (a b : V) : ℕ :=
  if b ∈ adjT a then lam
  else if b ∉ adjP a then mu
  else max lam mu

private lemma dcTgtMin_le_cn {k lam mu : ℕ} (hG : IsStronglyRegular G k lam mu)
    {adjT adjP : V → Finset V}
    (hT : ∀ u, adjT u ⊆ G.neighborFinset u) (hP : ∀ u, G.neighborFinset u ⊆ adjP u)
    {a b : V} (hab : a ≠ b) :
    dcTgtMin adjT adjP lam mu a b ≤ (G.neighborFinset a ∩ G.neighborFinset b).card := by
  dsimp only [dcTgtMin]
  by_cases htb : b ∈ adjT a
  · rw [ite_eq_left htb]
    have hadj : G.Adj a b := (SimpleGraph.mem_neighborFinset G _ _).mp (hT a htb)
    rw [hG.adj_common hadj]
  · rw [ite_eq_right htb]
    by_cases hpb : b ∉ adjP a
    · rw [ite_eq_left hpb]
      have hna : ¬ G.Adj a b := fun hadj =>
        hpb (hP a ((SimpleGraph.mem_neighborFinset G _ _).mpr hadj))
      rw [hG.nonadj_common hab hna]
    · rw [ite_eq_right hpb]
      by_cases hadj : G.Adj a b
      · rw [hG.adj_common hadj]; exact Nat.min_le_left lam mu
      · rw [hG.nonadj_common hab hadj]; exact Nat.min_le_right lam mu

private lemma cn_le_dcTgtMax {k lam mu : ℕ} (hG : IsStronglyRegular G k lam mu)
    {adjT adjP : V → Finset V}
    (hT : ∀ u, adjT u ⊆ G.neighborFinset u) (hP : ∀ u, G.neighborFinset u ⊆ adjP u)
    {a b : V} (hab : a ≠ b) :
    (G.neighborFinset a ∩ G.neighborFinset b).card ≤ dcTgtMax adjT adjP lam mu a b := by
  dsimp only [dcTgtMax]
  by_cases htb : b ∈ adjT a
  · rw [ite_eq_left htb]
    have hadj : G.Adj a b := (SimpleGraph.mem_neighborFinset G _ _).mp (hT a htb)
    rw [hG.adj_common hadj]
  · rw [ite_eq_right htb]
    by_cases hpb : b ∉ adjP a
    · rw [ite_eq_left hpb]
      have hna : ¬ G.Adj a b := fun hadj =>
        hpb (hP a ((SimpleGraph.mem_neighborFinset G _ _).mpr hadj))
      rw [hG.nonadj_common hab hna]
    · rw [ite_eq_right hpb]
      by_cases hadj : G.Adj a b
      · rw [hG.adj_common hadj]; exact Nat.le_max_left lam mu
      · rw [hG.nonadj_common hab hadj]; exact Nat.le_max_right lam mu

end StronglyRegular

/-! ### Section 2: Pairwise-Disjoint Contained-Anchor Degree Lower Bound (`dc_deg_s_min_exact`) -/

section DcDegSMin

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Contained-anchor candidate region `M_p = (adjP p ∩ adjP w ∩ S) \ {w, p}`
(matching `srg_theory.rs` line 342: `adj_p[p] & adj_p[w] & s_mask & !(bw | (1u128 << p))`). -/
def dcMp (adjP : V → Finset V) (S : Finset V) (w p : V) : Finset V :=
  ((adjP p ∩ adjP w ∩ S).erase w).erase p

/-- One greedy step of `dc_deg_s_min_exact` (matching `srg_theory.rs` lines 338–357). -/
def dcDegSMinStep (adjT adjP : V → Finset V) (lam mu : ℕ) (S : Finset V) (w : V)
    (acc : Finset V × ℕ) (p : V) : Finset V × ℕ :=
  if p = w ∨ ¬ (adjP p ⊆ S) then acc
  else
    let mp := dcMp adjP S w p
    if mp = ∅ ∨ ¬ Disjoint mp acc.1 then acc
    else
      (acc.1 ∪ mp, acc.2 + max (dcTgtMin adjT adjP lam mu w p) (adjT w ∩ mp).card)

/-- Exact literal `List.foldl` formalization of `dc_deg_s_min_exact`
(`srg_theory.rs` lines 326–360). -/
def dcDegSMinExact (adjT adjP : V → Finset V) (lam mu : ℕ) (sVerts : List V)
    (S : Finset V) (w : V) : ℕ :=
  let res := sVerts.foldl (dcDegSMinStep adjT adjP lam mu S w) ({w}, 0)
  res.2 + (adjT w ∩ (S \ res.1)).card

omit [Fintype V] in
private lemma dcMp_subset_S (adjP : V → Finset V) (S : Finset V) (w p : V) :
    dcMp adjP S w p ⊆ S := by
  intro x hx
  have hx1 := (Finset.mem_erase.mp hx).2
  have hx2 := (Finset.mem_erase.mp hx1).2
  exact (Finset.mem_inter.mp hx2).2

omit [Fintype V] in
private lemma w_notMem_dcMp (adjP : V → Finset V) (S : Finset V) (w p : V) :
    w ∉ dcMp adjP S w p := by
  intro hx
  exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 rfl

private lemma cn_subset_dcMp {adjP : V → Finset V} (hP : ∀ u, G.neighborFinset u ⊆ adjP u)
    {S : Finset V} {w p : V} (hpS : adjP p ⊆ S) :
    G.neighborFinset w ∩ G.neighborFinset p ⊆ dcMp adjP S w p := by
  intro x hx
  obtain ⟨hxw, hxp⟩ := Finset.mem_inter.mp hx
  have hne_w : x ≠ w := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G _ _).mp hxw)).symm
  have hne_p : x ≠ p := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G _ _).mp hxp)).symm
  have hxp' : x ∈ adjP p := hP p hxp
  have hxw' : x ∈ adjP w := hP w hxw
  have hxS : x ∈ S := hpS hxp'
  exact Finset.mem_erase.mpr ⟨hne_p, Finset.mem_erase.mpr ⟨hne_w,
    Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hxp', hxw'⟩, hxS⟩⟩⟩

private lemma max_tgtMin_tr_le_nb_inter_dcMp {k lam mu : ℕ} (hG : IsStronglyRegular G k lam mu)
    {adjT adjP : V → Finset V}
    (hT : ∀ u, adjT u ⊆ G.neighborFinset u) (hP : ∀ u, G.neighborFinset u ⊆ adjP u)
    {S : Finset V} {w p : V} (hpw : p ≠ w) (hpS : adjP p ⊆ S) :
    max (dcTgtMin adjT adjP lam mu w p) (adjT w ∩ dcMp adjP S w p).card ≤
      (G.neighborFinset w ∩ dcMp adjP S w p).card := by
  refine max_le ?_ ?_
  · have hsub : G.neighborFinset w ∩ G.neighborFinset p ⊆ G.neighborFinset w ∩ dcMp adjP S w p :=
      fun x hx => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, cn_subset_dcMp hP hpS hx⟩
    exact le_trans (dcTgtMin_le_cn hG hT hP hpw.symm) (Finset.card_le_card hsub)
  · exact Finset.card_le_card (Finset.inter_subset_inter_right (hT w))

/-- **Declarative Contained-Anchor Degree Lower Bound (`REC_DC`):**
For **ANY** strongly regular graph `IsStronglyRegular G k lam mu`, **ANY** sound partial
assignment `adjT u ⊆ N_G(u) ⊆ adjP u`, **ANY** subset `S : Finset V`, **ANY** `w : V`, and
**ANY** finset `P : Finset V` of contained anchors (`∀ p ∈ P, p ≠ w ∧ adjP p ⊆ S`) whose
candidate sets `M_p = dcMp adjP S w p` are pairwise disjoint:
`(∑ p ∈ P, max (dcTgtMin adjT adjP lam mu w p) (adjT w ∩ M_p).card) + |adjT w ∩ (S \ ⋃ M_p)| ≤ |N_G(w) ∩ S|`. -/
theorem srg_dc_deg_s_min_declarative_sound {k lam mu : ℕ} (hG : IsStronglyRegular G k lam mu)
    {adjT adjP : V → Finset V}
    (hT : ∀ u, adjT u ⊆ G.neighborFinset u) (hP : ∀ u, G.neighborFinset u ⊆ adjP u)
    (S P : Finset V) (w : V)
    (hP_valid : ∀ p ∈ P, p ≠ w ∧ adjP p ⊆ S)
    (hP_disj : Set.PairwiseDisjoint (P : Set V) (dcMp adjP S w)) :
    (∑ p ∈ P, max (dcTgtMin adjT adjP lam mu w p) (adjT w ∩ dcMp adjP S w p).card) +
      (adjT w ∩ (S \ P.biUnion (dcMp adjP S w))).card ≤
      (G.neighborFinset w ∩ S).card := by
  let U : Finset V := P.biUnion (dcMp adjP S w)
  have hU_sub_S : U ⊆ S := Finset.biUnion_subset.mpr fun p _ => dcMp_subset_S adjP S w p
  have hsum_le :
      (∑ p ∈ P, max (dcTgtMin adjT adjP lam mu w p) (adjT w ∩ dcMp adjP S w p).card) ≤
        (G.neighborFinset w ∩ U).card := by
    have hdisj_nb : Set.PairwiseDisjoint (P : Set V)
        (fun p => G.neighborFinset w ∩ dcMp adjP S w p) := by
      intro p₁ hp₁ p₂ hp₂ hne
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
        (hP_disj hp₁ hp₂ hne)
    have hbiU : G.neighborFinset w ∩ U = P.biUnion (fun p => G.neighborFinset w ∩ dcMp adjP S w p) := by
      ext x
      simp only [U, Finset.mem_inter, Finset.mem_biUnion]
      exact ⟨fun ⟨h1, a, ha, h2⟩ => ⟨a, ha, h1, h2⟩, fun ⟨a, ha, h1, h2⟩ => ⟨h1, a, ha, h2⟩⟩
    rw [hbiU, Finset.card_biUnion hdisj_nb]
    exact Finset.sum_le_sum fun p hp =>
      max_tgtMin_tr_le_nb_inter_dcMp hG hT hP (hP_valid p hp).1 (hP_valid p hp).2
  have hrem_le : (adjT w ∩ (S \ U)).card ≤ (G.neighborFinset w ∩ (S \ U)).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right (hT w))
  have hdisj_US : Disjoint (G.neighborFinset w ∩ U) (G.neighborFinset w ∩ (S \ U)) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right Finset.disjoint_sdiff
  have hunion_sub : (G.neighborFinset w ∩ U) ∪ (G.neighborFinset w ∩ (S \ U)) ⊆
      G.neighborFinset w ∩ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).1, hU_sub_S (Finset.mem_inter.mp h1).2⟩
    · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h2).1,
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).1⟩
  calc
    (∑ p ∈ P, max (dcTgtMin adjT adjP lam mu w p) (adjT w ∩ dcMp adjP S w p).card) +
        (adjT w ∩ (S \ U)).card
      ≤ (G.neighborFinset w ∩ U).card + (G.neighborFinset w ∩ (S \ U)).card :=
        Nat.add_le_add hsum_le hrem_le
    _ = ((G.neighborFinset w ∩ U) ∪ (G.neighborFinset w ∩ (S \ U))).card :=
        (Finset.card_union_of_disjoint hdisj_US).symm
    _ ≤ (G.neighborFinset w ∩ S).card := Finset.card_le_card hunion_sub

/-- **Exact `dc_deg_s_min_exact` Soundness (`srg_theory.rs` lines 326–360):**
For **ANY** strongly regular graph `IsStronglyRegular G k lam mu`, **ANY** sound partial
assignment `adjT u ⊆ N_G(u) ⊆ adjP u`, **ANY** vertex list `sVerts : List V`, **ANY** subset
`S : Finset V`, and **ANY** `w : V`, the greedy `List.foldl` bound `dcDegSMinExact` is a sound
lower bound on `|N_G(w) ∩ S|`. -/
theorem srg_dc_deg_s_min_exact_sound {k lam mu : ℕ} (hG : IsStronglyRegular G k lam mu)
    {adjT adjP : V → Finset V}
    (hT : ∀ u, adjT u ⊆ G.neighborFinset u) (hP : ∀ u, G.neighborFinset u ⊆ adjP u)
    (sVerts : List V) (S : Finset V) (w : V) :
    dcDegSMinExact adjT adjP lam mu sVerts S w ≤ (G.neighborFinset w ∩ S).card := by
  let inv : Finset V × ℕ → Prop := fun acc =>
    w ∈ acc.1 ∧ acc.1 ⊆ insert w S ∧ acc.2 ≤ (G.neighborFinset w ∩ acc.1.erase w).card
  have hstep : ∀ acc p, inv acc → inv (dcDegSMinStep adjT adjP lam mu S w acc p) := by
    intro acc p ⟨hw_acc, hsub_acc, hlb_acc⟩
    dsimp only [dcDegSMinStep]
    split_ifs with h1 h2
    · exact ⟨hw_acc, hsub_acc, hlb_acc⟩
    · exact ⟨hw_acc, hsub_acc, hlb_acc⟩
    · push Not at h1 h2
      obtain ⟨hpw, hpS⟩ := h1
      obtain ⟨_, hdisj⟩ := h2
      have hmp_sub_S : dcMp adjP S w p ⊆ S := dcMp_subset_S adjP S w p
      have hw_not_mp : w ∉ dcMp adjP S w p := w_notMem_dcMp adjP S w p
      refine ⟨Finset.mem_union_left _ hw_acc, ?_, ?_⟩
      · exact Finset.union_subset hsub_acc (hmp_sub_S.trans (Finset.subset_insert w S))
      · have herase_eq : (acc.1 ∪ dcMp adjP S w p).erase w = acc.1.erase w ∪ dcMp adjP S w p := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_union]
          constructor
          · rintro ⟨hxw, h1 | h2⟩
            · exact Or.inl ⟨hxw, h1⟩
            · exact Or.inr h2
          · rintro (⟨hxw, h1⟩ | h2)
            · exact ⟨hxw, Or.inl h1⟩
            · exact ⟨fun h => hw_not_mp (h ▸ h2), Or.inr h2⟩
        have hdisj_er : Disjoint (acc.1.erase w) (dcMp adjP S w p) :=
          Disjoint.mono_left (Finset.erase_subset w acc.1) hdisj.symm
        have hdisj_nb : Disjoint (G.neighborFinset w ∩ acc.1.erase w)
            (G.neighborFinset w ∩ dcMp adjP S w p) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_er
        have hinter_union : G.neighborFinset w ∩ (acc.1 ∪ dcMp adjP S w p).erase w =
            (G.neighborFinset w ∩ acc.1.erase w) ∪ (G.neighborFinset w ∩ dcMp adjP S w p) := by
          rw [herase_eq, Finset.inter_union_distrib_left]
        rw [hinter_union, Finset.card_union_of_disjoint hdisj_nb]
        exact Nat.add_le_add hlb_acc (max_tgtMin_tr_le_nb_inter_dcMp hG hT hP hpw hpS)
  have hfold : ∀ (l : List V) (acc : Finset V × ℕ), inv acc →
      inv (l.foldl (dcDegSMinStep adjT adjP lam mu S w) acc) := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons p ps ih => intro acc h; exact ih _ (hstep acc p h)
  have hinit : inv ({w}, 0) :=
    ⟨Finset.mem_singleton_self w, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self w S),
      Nat.zero_le _⟩
  obtain ⟨_, hres_sub, hres_lb⟩ := hfold sVerts ({w}, 0) hinit
  set res := sVerts.foldl (dcDegSMinStep adjT adjP lam mu S w) ({w}, 0)
  have hrem_le : (adjT w ∩ (S \ res.1)).card ≤ (G.neighborFinset w ∩ (S \ res.1)).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right (hT w))
  have hdisj_fin : Disjoint (G.neighborFinset w ∩ res.1.erase w)
      (G.neighborFinset w ∩ (S \ res.1)) := by
    refine Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right ?_
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_erase.mp hx1).2
  have hunion_sub : (G.neighborFinset w ∩ res.1.erase w) ∪ (G.neighborFinset w ∩ (S \ res.1)) ⊆
      G.neighborFinset w ∩ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · obtain ⟨hxw, hxr⟩ := Finset.mem_inter.mp h1
      obtain ⟨hxne, hxin⟩ := Finset.mem_erase.mp hxr
      have hxins := hres_sub hxin
      rcases Finset.mem_insert.mp hxins with rfl | hxS
      · exact (hxne rfl).elim
      · exact Finset.mem_inter.mpr ⟨hxw, hxS⟩
    · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h2).1,
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).1⟩
  dsimp only [dcDegSMinExact]
  calc
    res.2 + (adjT w ∩ (S \ res.1)).card
      ≤ (G.neighborFinset w ∩ res.1.erase w).card + (G.neighborFinset w ∩ (S \ res.1)).card :=
        Nat.add_le_add hres_lb hrem_le
    _ = ((G.neighborFinset w ∩ res.1.erase w) ∪ (G.neighborFinset w ∩ (S \ res.1))).card :=
        (Finset.card_union_of_disjoint hdisj_fin).symm
    _ ≤ (G.neighborFinset w ∩ S).card := Finset.card_le_card hunion_sub

end DcDegSMin

/-! ### Section 3: Exact `eval_dc_exact_i128` Soundness & Conway-99 `REC_DC = 6` UNSAT Theorem -/

section EvalDcExact

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Exact lower bound `cn_out_min(a, b) = max(0, tgt_min(a, b) - cn_S_max(a, b))`
(matching `srg_theory.rs` lines 440–451). -/
def dcCnOutMin (adjT adjP : V → Finset V) (lam mu : ℕ) (S : Finset V) (a b : V) : ℤ :=
  max 0 ((dcTgtMin adjT adjP lam mu a b : ℤ) -
    ((((adjP a ∩ adjP b ∩ S).erase a).erase b).card : ℤ))

/-- Exact upper bound `cn_out_max(a, b) = tgt_max(a, b) - cn_S_min(a, b)`
(matching `srg_theory.rs` lines 452–463). -/
def dcCnOutMax (adjT adjP : V → Finset V) (lam mu : ℕ) (S : Finset V) (a b : V) : ℤ :=
  (dcTgtMax adjT adjP lam mu a b : ℤ) -
    ((((adjT a ∩ adjT b ∩ S).erase a).erase b).card : ℤ)

/-- Individual vertex slack `delta(u, d) = C(d, 2) - u * (d - 1)` in exact `ℤ` arithmetic
(matching `srg_theory.rs` line 508: `(d * (d - 1)) / 2 - u * (d - 1)`). -/
def dcDelta (u d : ℕ) : ℤ :=
  ((d * (d - 1) / 2 : ℕ) : ℤ) - (u : ℤ) * ((d : ℤ) - 1)

/-- Exact minimum of `dcDelta u d` over `(u, d) ∈ [uLo, min 1 uHi] × [dLo, dHi]`
(matching `srg_theory.rs` lines 505–513). -/
def dcDeltaMin (uLo uHi dLo dHi : ℕ) : ℤ :=
  let box := Finset.Icc uLo (min 1 uHi) ×ˢ Finset.Icc dLo dHi
  if h : box.Nonempty then
    (box.image fun p => dcDelta p.1 p.2).min' (h.image _)
  else 0

/-- Exact `lhs_min` computed by `eval_dc_exact_i128` (`srg_theory.rs` lines 466–478). -/
def dcLhsMin (adjT adjP : V → Finset V) (k lam mu : ℕ) (sVerts : List V)
    (S X : Finset V) (w₁ w₂ : V) : ℤ :=
  (∑ x ∈ X, (dcCnOutMin adjT adjP lam mu S w₁ x + dcCnOutMin adjT adjP lam mu S w₂ x)) -
    (((k : ℤ) - (dcDegSMinExact adjT adjP lam mu sVerts S w₁ : ℤ)) +
     ((k : ℤ) - (dcDegSMinExact adjT adjP lam mu sVerts S w₂ : ℤ)))

/-- Exact `sum_delta_min` over `extraV` computed by `eval_dc_exact_i128`
(`srg_theory.rs` lines 492–515). -/
def dcSumDeltaMin (adjT adjP : V → Finset V) (X extraV : Finset V) (w₁ w₂ : V) : ℤ :=
  ∑ v ∈ extraV,
    dcDeltaMin
      ((if w₁ ∈ adjT v then 1 else 0) + (if w₂ ∈ adjT v then 1 else 0))
      ((if w₁ ∈ adjP v then 1 else 0) + (if w₂ ∈ adjP v then 1 else 0))
      (adjT v ∩ X).card
      (adjP v ∩ X).card

private lemma two_mul_dcDelta (u d : ℕ) :
    2 * dcDelta u d = (d : ℤ) * ((d : ℤ) - 1) - 2 * (u : ℤ) * ((d : ℤ) - 1) := by
  dsimp only [dcDelta]
  have heven : 2 * (d * (d - 1) / 2) = d * (d - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
  have hcast : (2 : ℤ) * ((d * (d - 1) / 2 : ℕ) : ℤ) = (d : ℤ) * ((d : ℤ) - 1) := by
    rcases d with _ | d'
    · norm_num
    · have h1 : (2 : ℤ) * ((Nat.succ d' * d' / 2 : ℕ) : ℤ) =
          ((2 * (Nat.succ d' * d' / 2) : ℕ) : ℤ) := by push_cast; rfl
      rw [Nat.succ_sub_one] at heven ⊢
      rw [h1, heven]
      push_cast
      ring
  linarith

private lemma dcDelta_nonneg_of_le_one {u d : ℕ} (hu : u ≤ 1) : 0 ≤ dcDelta u d := by
  have h2 := two_mul_dcDelta u d
  have hnn : 0 ≤ (d : ℤ) * ((d : ℤ) - 1) - 2 * (u : ℤ) * ((d : ℤ) - 1) := by
    rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
    · rcases d with _ | d'
      · norm_num
      · simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero]
        exact mul_nonneg (by omega) (by omega)
    · have hfac : (d : ℤ) * ((d : ℤ) - 1) - 2 * (1 : ℤ) * ((d : ℤ) - 1) =
          ((d : ℤ) - 1) * ((d : ℤ) - 2) := by ring
      rw [Nat.cast_one, hfac]
      rcases d with _ | _ | d'
      · norm_num
      · norm_num
      · exact mul_nonneg (by omega) (by omega)
  linarith

private lemma dcDeltaMin_le_dcDelta {uLo uHi dLo dHi u d : ℕ}
    (hu1 : uLo ≤ u) (hu2 : u ≤ min 1 uHi) (hd1 : dLo ≤ d) (hd2 : d ≤ dHi) :
    dcDeltaMin uLo uHi dLo dHi ≤ dcDelta u d := by
  dsimp only [dcDeltaMin]
  have hmem : (u, d) ∈ Finset.Icc uLo (min 1 uHi) ×ˢ Finset.Icc dLo dHi :=
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hu2⟩, Finset.mem_Icc.mpr ⟨hd1, hd2⟩⟩
  have hne : (Finset.Icc uLo (min 1 uHi) ×ˢ Finset.Icc dLo dHi).Nonempty := ⟨(u, d), hmem⟩
  rw [dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(u, d), hmem, rfl⟩)

private lemma cn_compl_split (S : Finset V) (a b : V) :
    (G.neighborFinset a ∩ G.neighborFinset b ∩ S).card +
      (G.neighborFinset a ∩ G.neighborFinset b ∩ Sᶜ).card =
      (G.neighborFinset a ∩ G.neighborFinset b).card := by
  rw [← Finset.card_union_of_disjoint
    (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right),
    ← Finset.inter_union_distrib_left, Finset.union_compl, Finset.inter_univ]

private lemma deg_compl_split (S : Finset V) (w : V) :
    (G.neighborFinset w ∩ S).card + (G.neighborFinset w ∩ Sᶜ).card =
      (G.neighborFinset w).card := by
  rw [← Finset.card_union_of_disjoint
    (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right),
    ← Finset.inter_union_distrib_left, Finset.union_compl, Finset.inter_univ]

private lemma dcCnOutMin_le {k lam mu : ℕ} (hG : IsStronglyRegular G k lam mu)
    {adjT adjP : V → Finset V}
    (hT : ∀ u, adjT u ⊆ G.neighborFinset u) (hP : ∀ u, G.neighborFinset u ⊆ adjP u)
    (S : Finset V) {a b : V} (hab : a ≠ b) :
    dcCnOutMin adjT adjP lam mu S a b ≤ ((G.neighborFinset a ∩ G.neighborFinset b ∩ Sᶜ).card : ℤ) := by
  dsimp only [dcCnOutMin]
  refine max_le (Nat.cast_nonneg _) ?_
  have htot := dcTgtMin_le_cn hG hT hP hab
  have hsp := cn_compl_split (G := G) S a b
  have hsub : G.neighborFinset a ∩ G.neighborFinset b ∩ S ⊆ ((adjP a ∩ adjP b ∩ S).erase a).erase b := by
    intro x hx
    obtain ⟨hxab, hxS⟩ := Finset.mem_inter.mp hx
    obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hxab
    have hnea : x ≠ a := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G _ _).mp hxa)).symm
    have hneb : x ≠ b := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G _ _).mp hxb)).symm
    exact Finset.mem_erase.mpr ⟨hneb, Finset.mem_erase.mpr ⟨hnea,
      Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hP a hxa, hP b hxb⟩, hxS⟩⟩⟩
  have hle_s : (G.neighborFinset a ∩ G.neighborFinset b ∩ S).card ≤
      (((adjP a ∩ adjP b ∩ S).erase a).erase b).card := Finset.card_le_card hsub
  omega

private lemma le_dcCnOutMax {k lam mu : ℕ} (hG : IsStronglyRegular G k lam mu)
    {adjT adjP : V → Finset V}
    (hT : ∀ u, adjT u ⊆ G.neighborFinset u) (hP : ∀ u, G.neighborFinset u ⊆ adjP u)
    (S : Finset V) {a b : V} (hab : a ≠ b) :
    ((G.neighborFinset a ∩ G.neighborFinset b ∩ Sᶜ).card : ℤ) ≤ dcCnOutMax adjT adjP lam mu S a b := by
  dsimp only [dcCnOutMax]
  have htot := cn_le_dcTgtMax hG hT hP hab
  have hsp := cn_compl_split (G := G) S a b
  have hsub : ((adjT a ∩ adjT b ∩ S).erase a).erase b ⊆ G.neighborFinset a ∩ G.neighborFinset b ∩ S := by
    intro x hx
    have hx1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
    obtain ⟨hxab, hxS⟩ := Finset.mem_inter.mp hx1
    obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hxab
    exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hT a hxa, hT b hxb⟩, hxS⟩
  have hle_s : (((adjT a ∩ adjT b ∩ S).erase a).erase b).card ≤
      (G.neighborFinset a ∩ G.neighborFinset b ∩ S).card := Finset.card_le_card hsub
  omega

/-- **Step 1 of `eval_dc_exact_i128` (`srg_theory.rs` lines 424–438):**
If `cn_S_min(w₁, w₂) ≥ tgt_max(w₁, w₂)` under a sound partial assignment `(adjT, adjP)` of any
strongly regular graph `IsStronglyRegular G k lam mu`, then `w₁` and `w₂` have **zero** common
neighbors outside `S`: `Disjoint (G.neighborFinset w₁ ∩ Sᶜ) (G.neighborFinset w₂ ∩ Sᶜ)`. -/
theorem srg_dc_disjoint_compl_of_cn_s_min {k lam mu : ℕ} (hG : IsStronglyRegular G k lam mu)
    {adjT adjP : V → Finset V}
    (hT : ∀ u, adjT u ⊆ G.neighborFinset u) (hP : ∀ u, G.neighborFinset u ⊆ adjP u)
    (S : Finset V) {w₁ w₂ : V} (hne : w₁ ≠ w₂)
    (hcn_s : dcTgtMax adjT adjP lam mu w₁ w₂ ≤ (((adjT w₁ ∩ adjT w₂ ∩ S).erase w₁).erase w₂).card) :
    Disjoint (G.neighborFinset w₁ ∩ Sᶜ) (G.neighborFinset w₂ ∩ Sᶜ) := by
  have hle := le_dcCnOutMax hG hT hP S hne
  dsimp only [dcCnOutMax] at hle
  have hcard0 : (G.neighborFinset w₁ ∩ G.neighborFinset w₂ ∩ Sᶜ).card = 0 := by omega
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have hmem : v ∈ G.neighborFinset w₁ ∩ G.neighborFinset w₂ ∩ Sᶜ :=
    Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hv1).1, (Finset.mem_inter.mp hv2).1⟩, (Finset.mem_inter.mp hv1).2⟩
  exact Finset.notMem_empty v (Finset.card_eq_zero.mp hcard0 ▸ hmem)

/-- Exact double-counting identity with pointwise `dcDelta` slack over `U` (matching
`twin_pair_double_count_and_zero_slack` in `Graphs.Conway99.P2V0Kernel50`). -/
private lemma twin_pair_exact_gap_sum (w₁ w₂ : V) (X U : Finset V)
    (hdisj : Disjoint (G.neighborFinset w₁ ∩ U) (G.neighborFinset w₂ ∩ U)) :
    let lhs : ℤ :=
      (∑ x ∈ X, ((G.neighborFinset w₁ ∩ G.neighborFinset x ∩ U).card : ℤ)) +
      (∑ x ∈ X, ((G.neighborFinset w₂ ∩ G.neighborFinset x ∩ U).card : ℤ)) -
      (((G.neighborFinset w₁ ∩ U).card : ℤ) + ((G.neighborFinset w₂ ∩ U).card : ℤ))
    let rhs2 : ℤ :=
      ∑ a ∈ X, ∑ b ∈ X.erase a, ((G.neighborFinset a ∩ G.neighborFinset b ∩ U).card : ℤ)
    rhs2 - 2 * lhs =
      ∑ v ∈ U, 2 * dcDelta
        ((if G.Adj v w₁ then 1 else 0) + (if G.Adj v w₂ then 1 else 0))
        (G.neighborFinset v ∩ X).card := by
  intro lhs rhs2
  let uVal : V → ℤ := fun v => (if G.Adj v w₁ then 1 else 0) + (if G.Adj v w₂ then 1 else 0)
  let dVal : V → ℤ := fun v => ((G.neighborFinset v ∩ X).card : ℤ)
  have hsum_cn : ∀ w : V,
      ∑ x ∈ X, ((G.neighborFinset w ∩ G.neighborFinset x ∩ U).card : ℤ) =
        ∑ v ∈ U, (if G.Adj v w then (1 : ℤ) else 0) * dVal v := by
    intro w
    have hL : ∀ x : V, ((G.neighborFinset w ∩ G.neighborFinset x ∩ U).card : ℤ) =
        ∑ v ∈ U, if G.Adj v w ∧ G.Adj v x then (1 : ℤ) else 0 := by
      intro x
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1; ext v
      simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨⟨hwv, hxv⟩, hvU⟩ => ⟨hvU, hwv.symm, hxv.symm⟩,
        fun ⟨hvU, hvw, hvx⟩ => ⟨⟨hvw.symm, hvx.symm⟩, hvU⟩⟩
    simp_rw [hL]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [dVal]
    by_cases hvw : G.Adj v w
    · simp only [hvw, true_and, ↓reduceIte, one_mul]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1; ext x
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    · simp [hvw]
  have hsum_deg : ∀ w : V,
      ((G.neighborFinset w ∩ U).card : ℤ) = ∑ v ∈ U, if G.Adj v w then (1 : ℤ) else 0 := by
    intro w
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1; congr 1; ext v
    simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨hwv, hvU⟩ => ⟨hvU, hwv.symm⟩, fun ⟨hvU, hvw⟩ => ⟨hvw.symm, hvU⟩⟩
  have hlhs_eq : lhs = ∑ v ∈ U, uVal v * (dVal v - 1) := by
    dsimp only [lhs, uVal]
    rw [hsum_cn w₁, hsum_cn w₂, hsum_deg w₁, hsum_deg w₂,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hrhs2_eq : rhs2 = ∑ v ∈ U, dVal v * (dVal v - 1) := by
    have hpair : ∀ a ∈ X, ∀ b ∈ X.erase a,
        ((G.neighborFinset a ∩ G.neighborFinset b ∩ U).card : ℤ) =
          ∑ v ∈ U, if G.Adj v a ∧ G.Adj v b then (1 : ℤ) else 0 := by
      intro a _ b _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1; ext v
      simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨⟨hav, hbv⟩, hvU⟩ => ⟨hvU, hav.symm, hbv.symm⟩,
        fun ⟨hvU, hva, hvb⟩ => ⟨⟨hva.symm, hvb.symm⟩, hvU⟩⟩
    dsimp only [rhs2]
    calc
      ∑ a ∈ X, ∑ b ∈ X.erase a, ((G.neighborFinset a ∩ G.neighborFinset b ∩ U).card : ℤ)
          = ∑ a ∈ X, ∑ b ∈ X.erase a, ∑ v ∈ U, if G.Adj v a ∧ G.Adj v b then (1 : ℤ) else 0 :=
            Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hpair a ha b hb
      _ = ∑ a ∈ X, ∑ v ∈ U, ∑ b ∈ X.erase a, if G.Adj v a ∧ G.Adj v b then (1 : ℤ) else 0 :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ v ∈ U, ∑ a ∈ X, ∑ b ∈ X.erase a, if G.Adj v a ∧ G.Adj v b then (1 : ℤ) else 0 :=
            Finset.sum_comm
      _ = ∑ v ∈ U, dVal v * (dVal v - 1) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            have hinner : ∀ a ∈ X,
                (∑ b ∈ X.erase a, if G.Adj v a ∧ G.Adj v b then (1 : ℤ) else 0) =
                  if a ∈ G.neighborFinset v ∩ X then dVal v - 1 else 0 := by
              intro a ha
              by_cases hva : G.Adj v a
              · have ham : a ∈ G.neighborFinset v ∩ X :=
                  Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hva, ha⟩
                simp only [hva, true_and, ham, ↓reduceIte]
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                have hflt : (X.erase a).filter (fun b => G.Adj v b) = (G.neighborFinset v ∩ X).erase a := by
                  ext b; simp [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]; tauto
                rw [hflt, Finset.card_erase_of_mem ham]
                have hpos : 1 ≤ (G.neighborFinset v ∩ X).card := Finset.card_pos.mpr ⟨a, ham⟩
                dsimp only [dVal]; omega
              · have ham : a ∉ G.neighborFinset v ∩ X := fun h =>
                  hva ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp h).1)
                simp [hva, ham]
            rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
            have hflt : X.filter (fun a => a ∈ G.neighborFinset v ∩ X) = G.neighborFinset v ∩ X := by
              ext a; simp only [Finset.mem_filter, Finset.mem_inter]; exact ⟨fun h => h.2, fun h => ⟨h.2, h⟩⟩
            rw [hflt, Finset.sum_const, nsmul_eq_mul]
  have _ := (twin_pair_double_count_and_zero_slack w₁ w₂ X U hdisj).1
  rw [hrhs2_eq, hlhs_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [two_mul_dcDelta]
  dsimp only [uVal, dVal]
  push_cast
  split_ifs <;> ring

omit [Fintype V] in
private lemma ordered_pair_sum_eq_two_mul_unordered {m : ℕ} (xVerts : Fin m → V)
    (hinj : Function.Injective xVerts) (f : V → V → ℤ) (hsym : ∀ a b, f a b = f b a) :
    ∑ a ∈ Finset.univ.image xVerts, ∑ b ∈ (Finset.univ.image xVerts).erase a, f a b =
      2 * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j), f (xVerts i) (xVerts j) := by
  have himg_erase : ∀ i : Fin m,
      (Finset.univ.image xVerts).erase (xVerts i) = (Finset.univ.erase i).image xVerts := by
    intro i; ext v
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
    constructor
    · rintro ⟨hne, j, rfl⟩; exact ⟨j, fun h => hne (congrArg xVerts h), rfl⟩
    · rintro ⟨j, hji, rfl⟩; exact ⟨fun h => hji (hinj h), j, rfl⟩
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
  have hinner : ∀ i : Fin m,
      ∑ b ∈ (Finset.univ.image xVerts).erase (xVerts i), f (xVerts i) b =
        (∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j), f (xVerts i) (xVerts j)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m => j < i), f (xVerts i) (xVerts j)) := by
    intro i
    rw [himg_erase i, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    have hsplit : Finset.univ.erase i =
        (Finset.univ.filter (fun j : Fin m => i < j)) ∪
        (Finset.univ.filter (fun j : Fin m => j < i)) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => by
        rcases h with h | h
        · exact ne_of_gt h
        · exact ne_of_lt h⟩
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => i < j))
        (Finset.univ.filter (fun j : Fin m => j < i)) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      have hlt1 := (Finset.mem_filter.mp h1).2
      have hlt2 := (Finset.mem_filter.mp h2).2
      exact lt_asymm hlt1 hlt2
    rw [hsplit, Finset.sum_union hdisj]
  simp_rw [hinner, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j < i), f (xVerts i) (xVerts j)) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j), f (xVerts i) (xVerts j) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [hsym]
  rw [hswap]; ring

/-- **Master Exact `eval_dc_exact_i128` Soundness Theorem (`srg_theory.rs` lines 369–517):**
For **ANY** strongly regular graph `IsStronglyRegular G k lam mu`, **ANY** sound partial
assignment `adjT u ⊆ N_G(u) ⊆ adjP u`, **ANY** anchor `S : Finset V` (with enumeration
`sVerts : List V`), **ANY** twin pair `w₁ ≠ w₂` with `cn_S_min(w₁, w₂) ≥ tgt_max(w₁, w₂)`,
**ANY** subset `X : Finset V` (`w₁ ∉ X`, `w₂ ∉ X`), and **ANY** `extraV ⊆ Sᶜ`:
1. `Disjoint (G.neighborFinset w₁ ∩ Sᶜ) (G.neighborFinset w₂ ∩ Sᶜ)`;
2. **Direct `u_lo > 1` contradiction exclusion:** no `v ∈ extraV` can have both `w₁ ∈ adjT v` and
   `w₂ ∈ adjT v`;
3. **Coordinate-free doubled inequality:**
   `2 * (dcLhsMin + dcSumDeltaMin) ≤ ∑ a ∈ X, ∑ b ∈ X.erase a, dcCnOutMax ... a b`;
4. **Exact `Fin m`-indexed unordered-pair inequality matching `eval_dc_exact_i128` verbatim:**
   for any injective enumeration `xVerts : Fin m → V` with `X = Finset.univ.image xVerts`,
   `dcLhsMin + dcSumDeltaMin ≤ ∑_{i < j} dcCnOutMax ... (xVerts i) (xVerts j)`. -/
theorem srg_eval_dc_exact_sound {k lam mu : ℕ} (hG : IsStronglyRegular G k lam mu)
    {adjT adjP : V → Finset V}
    (hT : ∀ u, adjT u ⊆ G.neighborFinset u) (hP : ∀ u, G.neighborFinset u ⊆ adjP u)
    (sVerts : List V) (S X extraV : Finset V) {w₁ w₂ : V}
    (hne : w₁ ≠ w₂) (hw₁X : w₁ ∉ X) (hw₂X : w₂ ∉ X) (hextra : extraV ⊆ Sᶜ)
    (hcn_s : dcTgtMax adjT adjP lam mu w₁ w₂ ≤ (((adjT w₁ ∩ adjT w₂ ∩ S).erase w₁).erase w₂).card) :
    Disjoint (G.neighborFinset w₁ ∩ Sᶜ) (G.neighborFinset w₂ ∩ Sᶜ) ∧
    (∀ v ∈ extraV, ¬ (w₁ ∈ adjT v ∧ w₂ ∈ adjT v)) ∧
    2 * (dcLhsMin adjT adjP k lam mu sVerts S X w₁ w₂ +
         dcSumDeltaMin adjT adjP X extraV w₁ w₂) ≤
      ∑ a ∈ X, ∑ b ∈ X.erase a, dcCnOutMax adjT adjP lam mu S a b ∧
    (∀ {m : ℕ} (xVerts : Fin m → V), Function.Injective xVerts → X = Finset.univ.image xVerts →
      dcLhsMin adjT adjP k lam mu sVerts S X w₁ w₂ +
        dcSumDeltaMin adjT adjP X extraV w₁ w₂ ≤
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
          dcCnOutMax adjT adjP lam mu S (xVerts i) (xVerts j)) := by
  have hdisj := srg_dc_disjoint_compl_of_cn_s_min hG hT hP S hne hcn_s
  -- For every `v ∈ Sᶜ`, `¬ (G.Adj v w₁ ∧ G.Adj v w₂)` so `u_v ≤ 1`
  have hu_le_one : ∀ v ∈ Sᶜ,
      (if G.Adj v w₁ then 1 else 0) + (if G.Adj v w₂ then 1 else 0) ≤ 1 := by
    intro v hv
    by_cases h1 : G.Adj v w₁
    · have h2 : ¬ G.Adj v w₂ := fun h2' =>
        Finset.disjoint_left.mp hdisj
          (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h1.symm, hv⟩)
          (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h2'.symm, hv⟩)
      simp [h1, h2]
    · by_cases h2 : G.Adj v w₂ <;> simp [h1, h2]
  -- (2) Direct `u_lo > 1` contradiction exclusion
  have hno_ulo2 : ∀ v ∈ extraV, ¬ (w₁ ∈ adjT v ∧ w₂ ∈ adjT v) := by
    intro v hv ⟨h1, h2⟩
    have ha1 : G.Adj v w₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (hT v h1)
    have ha2 : G.Adj v w₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (hT v h2)
    have hle := hu_le_one v (hextra hv)
    simp [ha1, ha2] at hle
  -- True `lhs` and `rhs2` on `U = Sᶜ`
  let lhsTrue : ℤ :=
    (∑ x ∈ X, ((G.neighborFinset w₁ ∩ G.neighborFinset x ∩ Sᶜ).card : ℤ)) +
    (∑ x ∈ X, ((G.neighborFinset w₂ ∩ G.neighborFinset x ∩ Sᶜ).card : ℤ)) -
    (((G.neighborFinset w₁ ∩ Sᶜ).card : ℤ) + ((G.neighborFinset w₂ ∩ Sᶜ).card : ℤ))
  let rhs2True : ℤ :=
    ∑ a ∈ X, ∑ b ∈ X.erase a, ((G.neighborFinset a ∩ G.neighborFinset b ∩ Sᶜ).card : ℤ)
  -- Step A: `dcLhsMin ≤ lhsTrue`
  have hlhs_le : dcLhsMin adjT adjP k lam mu sVerts S X w₁ w₂ ≤ lhsTrue := by
    dsimp only [dcLhsMin, lhsTrue]
    have hcn_sum :
        ∑ x ∈ X, (dcCnOutMin adjT adjP lam mu S w₁ x + dcCnOutMin adjT adjP lam mu S w₂ x) ≤
          (∑ x ∈ X, ((G.neighborFinset w₁ ∩ G.neighborFinset x ∩ Sᶜ).card : ℤ)) +
          (∑ x ∈ X, ((G.neighborFinset w₂ ∩ G.neighborFinset x ∩ Sᶜ).card : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x hx =>
        add_le_add
          (dcCnOutMin_le hG hT hP S (fun h => hw₁X (h ▸ hx)))
          (dcCnOutMin_le hG hT hP S (fun h => hw₂X (h ▸ hx)))
    have hdeg_le : ∀ w : V,
        ((G.neighborFinset w ∩ Sᶜ).card : ℤ) ≤
          (k : ℤ) - (dcDegSMinExact adjT adjP lam mu sVerts S w : ℤ) := by
      intro w
      have hsp := deg_compl_split (G := G) S w
      rw [hG.deg w] at hsp
      have hlb := srg_dc_deg_s_min_exact_sound hG hT hP sVerts S w
      omega
    have hd1 := hdeg_le w₁
    have hd2 := hdeg_le w₂
    linarith
  -- Step B: `2 * dcSumDeltaMin ≤ rhs2True - 2 * lhsTrue`
  have hdelta_le : 2 * dcSumDeltaMin adjT adjP X extraV w₁ w₂ ≤ rhs2True - 2 * lhsTrue := by
    rw [twin_pair_exact_gap_sum w₁ w₂ X Sᶜ hdisj]
    have hsub_sum :
        (∑ v ∈ extraV, 2 * dcDelta
          ((if G.Adj v w₁ then 1 else 0) + (if G.Adj v w₂ then 1 else 0))
          (G.neighborFinset v ∩ X).card) ≤
        (∑ v ∈ Sᶜ, 2 * dcDelta
          ((if G.Adj v w₁ then 1 else 0) + (if G.Adj v w₂ then 1 else 0))
          (G.neighborFinset v ∩ X).card) :=
      Finset.sum_le_sum_of_subset_of_nonneg hextra fun v hv _ =>
        mul_nonneg (by norm_num) (dcDelta_nonneg_of_le_one (hu_le_one v hv))
    refine le_trans ?_ hsub_sum
    dsimp only [dcSumDeltaMin]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have hle1 : dcDeltaMin
        ((if w₁ ∈ adjT v then 1 else 0) + (if w₂ ∈ adjT v then 1 else 0))
        ((if w₁ ∈ adjP v then 1 else 0) + (if w₂ ∈ adjP v then 1 else 0))
        (adjT v ∩ X).card (adjP v ∩ X).card ≤
      dcDelta ((if G.Adj v w₁ then 1 else 0) + (if G.Adj v w₂ then 1 else 0))
        (G.neighborFinset v ∩ X).card := by
      have hind_T : ∀ w : V, (if w ∈ adjT v then 1 else 0) ≤ (if G.Adj v w then 1 else 0) := by
        intro w
        by_cases htw : w ∈ adjT v
        · have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G _ _).mp (hT v htw)
          simp [htw, hadj]
        · simp [htw]
      have hind_P : ∀ w : V, (if G.Adj v w then 1 else 0) ≤ (if w ∈ adjP v then 1 else 0) := by
        intro w
        by_cases hadj : G.Adj v w
        · have hpw : w ∈ adjP v := hP v ((SimpleGraph.mem_neighborFinset G _ _).mpr hadj)
          simp [hadj, hpw]
        · simp [hadj]
      refine dcDeltaMin_le_dcDelta
        (Nat.add_le_add (hind_T w₁) (hind_T w₂))
        (le_min (hu_le_one v (hextra hv)) (Nat.add_le_add (hind_P w₁) (hind_P w₂)))
        (Finset.card_le_card (Finset.inter_subset_inter_right (hT v)))
        (Finset.card_le_card (Finset.inter_subset_inter_right (hP v)))
    linarith
  have hmain_true :
      2 * (dcLhsMin adjT adjP k lam mu sVerts S X w₁ w₂ +
           dcSumDeltaMin adjT adjP X extraV w₁ w₂) ≤ rhs2True := by
    linarith
  -- Step C: `rhs2True ≤ ∑ a ∈ X, ∑ b ∈ X.erase a, dcCnOutMax ... a b`
  have hrhs2_le : rhs2True ≤ ∑ a ∈ X, ∑ b ∈ X.erase a, dcCnOutMax adjT adjP lam mu S a b :=
    Finset.sum_le_sum fun a _ =>
      Finset.sum_le_sum fun b hb => le_dcCnOutMax hG hT hP S (Finset.mem_erase.mp hb).1.symm
  refine ⟨hdisj, hno_ulo2, le_trans hmain_true hrhs2_le, ?_⟩
  -- Step D: Exact `Fin m`-indexed unordered-pair form
  intro m xVerts hinj hXeq
  have hrhs2_unord :
      rhs2True = 2 * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
        ((G.neighborFinset (xVerts i) ∩ G.neighborFinset (xVerts j) ∩ Sᶜ).card : ℤ) := by
    dsimp only [rhs2True]
    rw [hXeq]
    exact ordered_pair_sum_eq_two_mul_unordered xVerts hinj
      (fun a b => ((G.neighborFinset a ∩ G.neighborFinset b ∩ Sᶜ).card : ℤ))
      (fun a b => by rw [Finset.inter_comm (G.neighborFinset a)])
  have hunord_le :
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
        ((G.neighborFinset (xVerts i) ∩ G.neighborFinset (xVerts j) ∩ Sᶜ).card : ℤ)) ≤
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
        dcCnOutMax adjT adjP lam mu S (xVerts i) (xVerts j)) :=
    Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j hj =>
        le_dcCnOutMax hG hT hP S (fun h => ne_of_lt (Finset.mem_filter.mp hj).2 (hinj h))
  linarith

/-- **Conway-99 `REC_DC = 6` UNSAT Certificate Soundness Theorem (`srg(99, 14, 1, 2)`):**
If a partial assignment `(adjT, adjP)` is compatible with ANY Conway-99 graph `G`
(`adjT u ⊆ N_G(u) ⊆ adjP u`), and a valid `REC_DC` witness tuple `(S, (w₁, w₂), xVerts, extraV)`
has `cn_S_min(w₁, w₂) ≥ tgt_max(w₁, w₂)` and triggers **either** the direct `u_lo > 1` branch
**or** `lhs_min + sum_delta_min > rhs_max` (matching `eval_dc_exact_i128` verbatim), then `False`! -/
theorem conway99_rec_dc_unsat_sound (hG : IsConway99 G)
    {adjT adjP : V → Finset V}
    (hT : ∀ u, adjT u ⊆ G.neighborFinset u) (hP : ∀ u, G.neighborFinset u ⊆ adjP u)
    {m : ℕ} (sVerts : List V) (S extraV : Finset V) (xVerts : Fin m → V)
    (hinj : Function.Injective xVerts)
    {w₁ w₂ : V} (hne : w₁ ≠ w₂)
    (hw₁X : w₁ ∉ Finset.univ.image xVerts) (hw₂X : w₂ ∉ Finset.univ.image xVerts)
    (hextra : extraV ⊆ Sᶜ)
    (hcn_s : dcTgtMax adjT adjP 1 2 w₁ w₂ ≤ (((adjT w₁ ∩ adjT w₂ ∩ S).erase w₁).erase w₂).card)
    (hunsat :
      (∃ v ∈ extraV, w₁ ∈ adjT v ∧ w₂ ∈ adjT v) ∨
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
        dcCnOutMax adjT adjP 1 2 S (xVerts i) (xVerts j) <
      dcLhsMin adjT adjP 14 1 2 sVerts S (Finset.univ.image xVerts) w₁ w₂ +
        dcSumDeltaMin adjT adjP (Finset.univ.image xVerts) extraV w₁ w₂) :
    False := by
  obtain ⟨_, hno_ulo2, _, hle_unord⟩ :=
    srg_eval_dc_exact_sound hG.toIsStronglyRegular hT hP sVerts S (Finset.univ.image xVerts)
      extraV hne hw₁X hw₂X hextra hcn_s
  rcases hunsat with ⟨v, hv, h1, h2⟩ | hlt
  · exact hno_ulo2 v hv ⟨h1, h2⟩
  · exact not_lt_of_ge (hle_unord xVerts hinj rfl) hlt

end EvalDcExact

end Graphs.Conway99
