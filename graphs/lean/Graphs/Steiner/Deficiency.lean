import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Finite Projective 3-Spaces, Deficiency-1 Line Lemma, 1-Plane Switches, and Singer Coset Spreads

This module formalizes:

1. `PG3 q`: abstract axiomatization of a finite projective 3-space of order `q ≥ 2`.
2. `PG3.deficiency_one_line_lemma`: removing any `q^2` pairwise-skew lines of `PG3 q` leaves
   `q + 1` uncovered points forming a genuine line of `PG3 q`.
3. **Theorem A1 (1-Plane Switch Obstruction)**:
   - `PG3.switched_spread_unique_in_plane`: every spread of a 1-plane-switched design contains a
     unique block inside `π₀`, and that switched block must be a genuine line of `PG3 q`.
   - `PG3.plane_switch_no_spread_moved`: every switched block inside `π₀` that is not a genuine
     line of `PG3 q` lies in `0` spreads.
   - `PG3.plane_switch_no_spreads_of_no_fixed`: if no switched block of `π₀` is a genuine line
     of `PG3 q`, then no spread exists at all.
   - `PG3.plane_switch_no_spread_covering_all_of_not_collineation`: any non-collineation 1-plane
     switch has a block lying in `0` spreads (ruling out any Moore spread system).
4. **Theorem C (Singer-Cycle Coset Spreads on `ZMod (8 * m)`)**:
   - `shortOrbitSpread_isValid`: the short-orbit spread `{S₀ + r : r ∈ ZMod m}` is an `m`-block
     spread of size-8 blocks.
   - `cosetSpread_isValid` & `cosetSpread_neg_isValid`: any size-8 block `b ⊂ ZMod (8 * m)`
     whose pairwise differences avoid nonzero multiples of `m` (equivalently, 8 distinct residues
     mod `m`) generates valid `m`-block spreads for both `b` and `-b`.
   - Specialization to `m = 50` (`S(2, 8, 400)` on `ZMod 400`).
-/

namespace Graphs.Steiner

open scoped BigOperators

/-! ### Abstract Finite Projective 3-Space `PG3 q` -/

/-- Axiomatization of a finite projective 3-space `PG(3, q)` of order `q ≥ 2`. -/
structure PG3 (q : ℕ) where
  hq : 2 ≤ q
  Point : Type*
  [fintypePoint : Fintype Point]
  [decEqPoint : DecidableEq Point]
  Line : Type*
  [fintypeLine : Fintype Line]
  [decEqLine : DecidableEq Line]
  Plane : Type*
  [fintypePlane : Fintype Plane]
  [decEqPlane : DecidableEq Plane]
  linePts : Line → Finset Point
  planePts : Plane → Finset Point
  card_points : Fintype.card Point = (q + 1) * (q ^ 2 + 1)
  card_lines : Fintype.card Line = (q ^ 2 + 1) * (q ^ 2 + q + 1)
  card_linePts : ∀ L : Line, (linePts L).card = q + 1
  card_planePts : ∀ π : Plane, (planePts π).card = q ^ 2 + q + 1
  card_planeLines : ∀ π : Plane,
    (Finset.univ.filter fun L : Line => linePts L ⊆ planePts π).card = q ^ 2 + q + 1
  unique_line : ∀ {p₁ p₂ : Point}, p₁ ≠ p₂ → ∃! L : Line, p₁ ∈ linePts L ∧ p₂ ∈ linePts L
  unique_plane_of_line_point : ∀ (L : Line) (p : Point), p ∉ linePts L →
    ∃! π : Plane, linePts L ⊆ planePts π ∧ p ∈ planePts π
  plane_inter_plane : ∀ {π₁ π₂ : Plane}, π₁ ≠ π₂ →
    ∃ L : Line, planePts π₁ ∩ planePts π₂ = linePts L
  line_subset_plane_of_two_pts : ∀ {L : Line} {π : Plane} {p₁ p₂ : Point},
    p₁ ≠ p₂ → p₁ ∈ linePts L → p₂ ∈ linePts L →
    p₁ ∈ planePts π → p₂ ∈ planePts π → linePts L ⊆ planePts π

attribute [instance] PG3.fintypePoint PG3.decEqPoint
  PG3.fintypeLine PG3.decEqLine
  PG3.fintypePlane PG3.decEqPlane

namespace PG3

variable {q : ℕ} (P : PG3 q)

lemma eq_of_two_pts_mem_line {L₁ L₂ : P.Line} {p₁ p₂ : P.Point} (hne : p₁ ≠ p₂)
    (h1₁ : p₁ ∈ P.linePts L₁) (h2₁ : p₂ ∈ P.linePts L₁)
    (h1₂ : p₁ ∈ P.linePts L₂) (h2₂ : p₂ ∈ P.linePts L₂) : L₁ = L₂ := by
  obtain ⟨L, _, huniq⟩ := P.unique_line hne
  exact (huniq L₁ ⟨h1₁, h2₁⟩).trans (huniq L₂ ⟨h1₂, h2₂⟩).symm

lemma line_ext {L₁ L₂ : P.Line} (h : P.linePts L₁ = P.linePts L₂) : L₁ = L₂ := by
  have hcard : 2 ≤ (P.linePts L₁).card := by
    rw [P.card_linePts]; have := P.hq; omega
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (P.linePts L₁).card)
  exact P.eq_of_two_pts_mem_line hne hp₁ hp₂ (h ▸ hp₁) (h ▸ hp₂)

lemma plane_ext {π₁ π₂ : P.Plane} (h : P.planePts π₁ = P.planePts π₂) : π₁ = π₂ := by
  by_contra hne
  obtain ⟨L, hL⟩ := P.plane_inter_plane hne
  rw [h, Finset.inter_self] at hL
  have hcard := congrArg Finset.card hL
  rw [P.card_planePts, P.card_linePts] at hcard
  have := P.hq
  nlinarith

/-- Any two lines contained in the same plane intersect in at least one point. -/
theorem lines_in_plane_not_disjoint {π : P.Plane} {L₁ L₂ : P.Line}
    (h₁ : P.linePts L₁ ⊆ P.planePts π) (h₂ : P.linePts L₂ ⊆ P.planePts π) :
    ¬ Disjoint (P.linePts L₁) (P.linePts L₂) := by
  intro hdisj
  have hcard₂ : 2 ≤ (P.linePts L₂).card := by
    rw [P.card_linePts]; have := P.hq; omega
  obtain ⟨p, hp, p', hp', hpp'⟩ := Finset.one_lt_card.mp (by omega : 1 < (P.linePts L₂).card)
  have hp_not : p ∉ P.linePts L₁ := fun h => Finset.disjoint_left.mp hdisj h hp
  have hne_y : ∀ y ∈ P.linePts L₁, p ≠ y := fun y hy hpy => hp_not (hpy ▸ hy)
  let M : (y : P.Point) → y ∈ P.linePts L₁ → P.Line :=
    fun y hy => (P.unique_line (hne_y y hy)).choose
  have hM_mem : ∀ (y : P.Point) (hy : y ∈ P.linePts L₁),
      p ∈ P.linePts (M y hy) ∧ y ∈ P.linePts (M y hy) :=
    fun y hy => (P.unique_line (hne_y y hy)).choose_spec.1
  have hM_sub : ∀ (y : P.Point) (hy : y ∈ P.linePts L₁), P.linePts (M y hy) ⊆ P.planePts π :=
    fun y hy => P.line_subset_plane_of_two_pts (hne_y y hy)
      (hM_mem y hy).1 (hM_mem y hy).2 (h₂ hp) (h₁ hy)
  set U := (P.linePts L₁).attach.biUnion (fun y => (P.linePts (M y.1 y.2)).erase p)
  have hU_sub : U ⊆ (P.planePts π).erase p := by
    intro x hx
    simp only [U, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_erase] at hx ⊢
    rcases hx with ⟨y, hxp, hxM⟩
    exact ⟨hxp, hM_sub y.1 y.2 hxM⟩
  have hU_disj : Set.PairwiseDisjoint ((P.linePts L₁).attach : Set {y // y ∈ P.linePts L₁})
      (fun y => (P.linePts (M y.1 y.2)).erase p) := by
    intro y₁ _ y₂ _ hne
    change Disjoint ((P.linePts (M y₁.1 y₁.2)).erase p) ((P.linePts (M y₂.1 y₂.2)).erase p)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_erase] at hx₁ hx₂
    have hMeq : M y₁.1 y₁.2 = M y₂.1 y₂.2 :=
      P.eq_of_two_pts_mem_line hx₁.1 hx₁.2 (hM_mem y₁.1 y₁.2).1 hx₂.2 (hM_mem y₂.1 y₂.2).1
    have hy12 : y₁.1 ≠ y₂.1 := fun h => hne (Subtype.ext h)
    have hML1 : M y₁.1 y₁.2 = L₁ :=
      P.eq_of_two_pts_mem_line hy12 (hM_mem y₁.1 y₁.2).2 (hMeq ▸ (hM_mem y₂.1 y₂.2).2) y₁.2 y₂.2
    exact hp_not (hML1 ▸ (hM_mem y₁.1 y₁.2).1)
  have hU_card : U.card = ((P.planePts π).erase p).card := by
    rw [Finset.card_biUnion hU_disj]
    have hterm : ∀ y ∈ (P.linePts L₁).attach, ((P.linePts (M y.1 y.2)).erase p).card = q := by
      intro y _
      rw [Finset.card_erase_of_mem (hM_mem y.1 y.2).1, P.card_linePts]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_attach,
      P.card_linePts, Finset.card_erase_of_mem (h₂ hp), P.card_planePts]
    have : (q + 1) * q = q ^ 2 + q := by ring
    omega
  have hU_eq : U = (P.planePts π).erase p :=
    Finset.eq_of_subset_of_card_le hU_sub (by omega)
  have hp'_in : p' ∈ U := by
    rw [hU_eq, Finset.mem_erase]
    exact ⟨hpp'.symm, h₂ hp'⟩
  simp only [U, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_erase] at hp'_in
  rcases hp'_in with ⟨y, _, hp'M⟩
  have hL2M : L₂ = M y.1 y.2 :=
    P.eq_of_two_pts_mem_line hpp' hp hp' (hM_mem y.1 y.2).1 hp'M
  have hyL2 : y.1 ∈ P.linePts L₂ := hL2M ▸ (hM_mem y.1 y.2).2
  exact Finset.disjoint_left.mp hdisj y.2 hyL2

/-- A line not contained in a plane intersects that plane in exactly one point. -/
theorem card_inter_line_plane_of_not_sub {L : P.Line} {π : P.Plane}
    (hnot : ¬ P.linePts L ⊆ P.planePts π) :
    (P.linePts L ∩ P.planePts π).card = 1 := by
  have hle : (P.linePts L ∩ P.planePts π).card ≤ 1 := by
    by_contra hgt
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (P.linePts L ∩ P.planePts π).card)
    rw [Finset.mem_inter] at hp₁ hp₂
    exact hnot (P.line_subset_plane_of_two_pts hne hp₁.1 hp₂.1 hp₁.2 hp₂.2)
  have hpos : 0 < (P.linePts L ∩ P.planePts π).card := by
    have hlt : (P.linePts L).card < (P.planePts π).card := by
      rw [P.card_linePts, P.card_planePts]
      have := P.hq; nlinarith
    have hne_sdiff : (P.planePts π \ P.linePts L).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have := Finset.card_le_card hempty
      omega
    obtain ⟨x, hx⟩ := hne_sdiff
    rw [Finset.mem_sdiff] at hx
    obtain ⟨π', ⟨hLπ', _⟩, _⟩ := P.unique_plane_of_line_point L x hx.2
    have hπne : π' ≠ π := fun heq => hnot (heq ▸ hLπ')
    obtain ⟨L', hL'⟩ := P.plane_inter_plane hπne
    have hL'sub : P.linePts L' ⊆ P.planePts π' := by
      rw [← hL']; exact Finset.inter_subset_left
    have hmeet := P.lines_in_plane_not_disjoint hLπ' hL'sub
    rw [Finset.not_disjoint_iff] at hmeet
    obtain ⟨z, hzL, hzL'⟩ := hmeet
    rw [← hL', Finset.mem_inter] at hzL'
    exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hzL, hzL'.2⟩⟩
  omega

/-- Every line lies in at least two distinct planes. -/
lemma exists_two_planes_containing_line (L : P.Line) :
    ∃ π₁ π₂ : P.Plane, π₁ ≠ π₂ ∧ P.linePts L ⊆ P.planePts π₁ ∧ P.linePts L ⊆ P.planePts π₂ := by
  have hq := P.hq
  have h1 : (Finset.univ \ P.linePts L).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    have hsub : (Finset.univ : Finset P.Point) ⊆ P.linePts L :=
      Finset.sdiff_eq_empty_iff_subset.mp h
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, P.card_points, P.card_linePts] at hcard
    nlinarith
  obtain ⟨p₁, hp₁⟩ := h1
  rw [Finset.mem_sdiff] at hp₁
  obtain ⟨π₁, ⟨hL₁, _⟩, _⟩ := P.unique_plane_of_line_point L p₁ hp₁.2
  have h2 : (Finset.univ \ P.planePts π₁).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    have hsub : (Finset.univ : Finset P.Point) ⊆ P.planePts π₁ :=
      Finset.sdiff_eq_empty_iff_subset.mp h
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, P.card_points, P.card_planePts] at hcard
    nlinarith
  obtain ⟨p₂, hp₂⟩ := h2
  rw [Finset.mem_sdiff] at hp₂
  have hp₂_notL : p₂ ∉ P.linePts L := fun h => hp₂.2 (hL₁ h)
  obtain ⟨π₂, ⟨hL₂, hp₂π₂⟩, _⟩ := P.unique_plane_of_line_point L p₂ hp₂_notL
  have hne : π₁ ≠ π₂ := fun heq => hp₂.2 (heq ▸ hp₂π₂)
  exact ⟨π₁, π₂, hne, hL₁, hL₂⟩

/-! ### Deficiency-1 Line Lemma -/

/-- **Deficiency-1 Line Lemma**: Removing any `q^2` pairwise-skew lines of `PG3 q` leaves
`q + 1` uncovered points that form a genuine line of `PG3 q`. -/
theorem deficiency_one_line_lemma (S : Finset P.Line) (hcard : S.card = q ^ 2)
    (hdisj : Set.PairwiseDisjoint (S : Set P.Line) P.linePts) :
    ∃ L : P.Line, (Finset.univ \ S.biUnion P.linePts) = P.linePts L := by
  set U := Finset.univ \ S.biUnion P.linePts
  have hcov_card : (S.biUnion P.linePts).card = q ^ 2 * (q + 1) := by
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ L ∈ S, (P.linePts L).card = q + 1 := fun L _ => P.card_linePts L
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hcard]
  have hU_card : U.card = q + 1 := by
    have hsub : S.biUnion P.linePts ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, P.card_points, hcov_card]
    have : (q + 1) * (q ^ 2 + 1) = q ^ 2 * (q + 1) + (q + 1) := by ring
    omega
  have hplane_dichot : ∀ π : P.Plane, 2 ≤ (U ∩ P.planePts π).card → U ⊆ P.planePts π := by
    intro π h2
    set Sin := S.filter fun L => P.linePts L ⊆ P.planePts π
    set Sout := S.filter fun L => ¬ P.linePts L ⊆ P.planePts π
    have hSin_le : Sin.card ≤ 1 := by
      by_contra hgt
      obtain ⟨L₁, hL₁, L₂, hL₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Sin.card)
      simp only [Sin, Finset.mem_filter] at hL₁ hL₂
      exact P.lines_in_plane_not_disjoint hL₁.2 hL₂.2 (hdisj hL₁.1 hL₂.1 hne)
    have hpart_S : Sin.card + Sout.card = q ^ 2 := by
      rw [← hcard]
      exact Finset.card_filter_add_card_filter_not (s := S)
        (p := fun L => P.linePts L ⊆ P.planePts π)
    have hcov_plane : ((S.biUnion P.linePts) ∩ P.planePts π).card =
        Sin.card * (q + 1) + Sout.card := by
      have heq : (S.biUnion P.linePts) ∩ P.planePts π =
          S.biUnion (fun L => P.linePts L ∩ P.planePts π) := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · rintro ⟨⟨L, hL, hxL⟩, hxπ⟩; exact ⟨L, hL, hxL, hxπ⟩
        · rintro ⟨L, hL, hxL, hxπ⟩; exact ⟨⟨L, hL, hxL⟩, hxπ⟩
      have hdisj' : Set.PairwiseDisjoint (S : Set P.Line)
          (fun L => P.linePts L ∩ P.planePts π) := by
        intro L₁ hL₁ L₂ hL₂ hne
        exact (hdisj hL₁ hL₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
      rw [heq, Finset.card_biUnion hdisj']
      have hsplit := (Finset.sum_filter_add_sum_filter_not S
        (fun L => P.linePts L ⊆ P.planePts π)
        (fun L => (P.linePts L ∩ P.planePts π).card)).symm
      rw [hsplit]
      have h1 : ∑ L ∈ Sin, (P.linePts L ∩ P.planePts π).card = Sin.card * (q + 1) := by
        have ht : ∀ L ∈ Sin, (P.linePts L ∩ P.planePts π).card = q + 1 := by
          intro L hL
          simp only [Sin, Finset.mem_filter] at hL
          rw [Finset.inter_eq_left.mpr hL.2, P.card_linePts]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul]
      have h2 : ∑ L ∈ Sout, (P.linePts L ∩ P.planePts π).card = Sout.card := by
        have ht : ∀ L ∈ Sout, (P.linePts L ∩ P.planePts π).card = 1 := by
          intro L hL
          simp only [Sout, Finset.mem_filter] at hL
          exact P.card_inter_line_plane_of_not_sub hL.2
        rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul, mul_one]
      change ∑ L ∈ Sin, (P.linePts L ∩ P.planePts π).card +
          ∑ L ∈ Sout, (P.linePts L ∩ P.planePts π).card = _
      rw [h1, h2]
    have hplane_split : (U ∩ P.planePts π).card + ((S.biUnion P.linePts) ∩ P.planePts π).card =
        (P.planePts π).card := by
      have hdisj_u : Disjoint (U ∩ P.planePts π) ((S.biUnion P.linePts) ∩ P.planePts π) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [U, Finset.mem_inter, Finset.mem_sdiff] at hx₁ hx₂
        exact hx₁.1.2 hx₂.1
      have hunion_u : (U ∩ P.planePts π) ∪ ((S.biUnion P.linePts) ∩ P.planePts π) =
          P.planePts π := by
        ext x
        simp only [U, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj_u, hunion_u]
    rw [P.card_planePts, hcov_plane] at hplane_split
    have hSin_zero : Sin.card = 0 := by
      have hq := P.hq
      interval_cases hSin : Sin.card
      · rfl
      · simp only [one_mul] at hplane_split
        omega
    have hUπ_card : (U ∩ P.planePts π).card = U.card := by
      simp only [hSin_zero, zero_mul, zero_add] at hplane_split hpart_S
      omega
    have hEq : U ∩ P.planePts π = U :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    rw [← hEq]
    exact Finset.inter_subset_right
  have hU_gt1 : 1 < U.card := by have := P.hq; omega
  obtain ⟨x, hxU, y, hyU, hxy⟩ := Finset.one_lt_card.mp hU_gt1
  obtain ⟨L₀, ⟨hxL₀, hyL₀⟩, _⟩ := P.unique_line hxy
  obtain ⟨π₁, π₂, hπne, hL₁, hL₂⟩ := P.exists_two_planes_containing_line L₀
  have hU_sub₁ : U ⊆ P.planePts π₁ := by
    apply hplane_dichot π₁
    have hpair : ({x, y} : Finset P.Point) ⊆ U ∩ P.planePts π₁ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxU, hL₁ hxL₀⟩
      · exact Finset.mem_inter.mpr ⟨hyU, hL₁ hyL₀⟩
    have := Finset.card_le_card hpair
    rw [Finset.card_pair hxy] at this
    exact this
  have hU_sub₂ : U ⊆ P.planePts π₂ := by
    apply hplane_dichot π₂
    have hpair : ({x, y} : Finset P.Point) ⊆ U ∩ P.planePts π₂ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxU, hL₂ hxL₀⟩
      · exact Finset.mem_inter.mpr ⟨hyU, hL₂ hyL₀⟩
    have := Finset.card_le_card hpair
    rw [Finset.card_pair hxy] at this
    exact this
  obtain ⟨L', hL'⟩ := P.plane_inter_plane hπne
  have hU_sub_L' : U ⊆ P.linePts L' := by
    rw [← hL']
    exact Finset.subset_inter hU_sub₁ hU_sub₂
  have hU_eq_L' : U = P.linePts L' :=
    Finset.eq_of_subset_of_card_le hU_sub_L' (by rw [P.card_linePts, hU_card])
  exact ⟨L', hU_eq_L'⟩

/-! ### Theorem A1: 1-Plane Switch Obstruction -/

/-- The block point-set of a 1-plane-switched design obtained by applying a permutation `σ`
of the points of a plane `π₀` to all lines contained in `π₀`, while leaving all other lines
unchanged. -/
def switchedPts (π₀ : P.Plane) (σ : Equiv.Perm P.Point) (L : P.Line) : Finset P.Point :=
  if P.linePts L ⊆ P.planePts π₀ then (P.linePts L).image σ else P.linePts L

/-- A spread of the 1-plane-switched design: `q^2 + 1` pairwise-disjoint switched blocks. -/
def IsSwitchedSpread (π₀ : P.Plane) (σ : Equiv.Perm P.Point) (S : Finset P.Line) : Prop :=
  S.card = q ^ 2 + 1 ∧ Set.PairwiseDisjoint (S : Set P.Line) (P.switchedPts π₀ σ)

lemma card_switchedPts (π₀ : P.Plane) (σ : Equiv.Perm P.Point) (L : P.Line) :
    (P.switchedPts π₀ σ L).card = q + 1 := by
  unfold switchedPts
  split_ifs
  · rw [Finset.card_image_of_injective _ σ.injective, P.card_linePts]
  · exact P.card_linePts L

lemma switched_spread_biUnion_eq_univ {π₀ : P.Plane} {σ : Equiv.Perm P.Point} {S : Finset P.Line}
    (hS : P.IsSwitchedSpread π₀ σ S) :
    S.biUnion (P.switchedPts π₀ σ) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_biUnion hS.2]
  have hterm : ∀ L ∈ S, (P.switchedPts π₀ σ L).card = q + 1 :=
    fun L _ => P.card_switchedPts π₀ σ L
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hS.1, P.card_points]
  ring

/-- Every spread of a 1-plane-switched design contains a unique block inside `π₀`, and that
switched block MUST equal a genuine line of `PG3 q`. -/
theorem switched_spread_unique_in_plane {π₀ : P.Plane} {σ : Equiv.Perm P.Point}
    {S : Finset P.Line} (hS : P.IsSwitchedSpread π₀ σ S) :
    ∃! L₀ : P.Line, L₀ ∈ S ∧ P.linePts L₀ ⊆ P.planePts π₀ ∧
      ∃ M : P.Line, P.linePts M = (P.linePts L₀).image σ := by
  set Sin := S.filter fun L => P.linePts L ⊆ P.planePts π₀
  have hSin_le : Sin.card ≤ 1 := by
    by_contra hgt
    obtain ⟨L₁, hL₁, L₂, hL₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Sin.card)
    simp only [Sin, Finset.mem_filter] at hL₁ hL₂
    have hmeet := P.lines_in_plane_not_disjoint hL₁.2 hL₂.2
    rw [Finset.not_disjoint_iff] at hmeet
    obtain ⟨z, hz₁, hz₂⟩ := hmeet
    have hdisj := hS.2 hL₁.1 hL₂.1 hne
    have h1 : σ z ∈ P.switchedPts π₀ σ L₁ := by
      simp only [switchedPts, hL₁.2, ↓reduceIte]
      exact Finset.mem_image_of_mem σ hz₁
    have h2 : σ z ∈ P.switchedPts π₀ σ L₂ := by
      simp only [switchedPts, hL₂.2, ↓reduceIte]
      exact Finset.mem_image_of_mem σ hz₂
    exact Finset.disjoint_left.mp hdisj h1 h2
  have hSin_pos : 0 < Sin.card := by
    by_contra hzero
    have hSin_empty : Sin = ∅ := Finset.card_eq_zero.mp (by omega)
    have hall_out : ∀ L ∈ S, ¬ P.linePts L ⊆ P.planePts π₀ := by
      intro L hL hsub
      have : L ∈ Sin := Finset.mem_filter.mpr ⟨hL, hsub⟩
      rw [hSin_empty] at this
      exact Finset.notMem_empty L this
    have hcov : P.planePts π₀ = S.biUnion (fun L => P.linePts L ∩ P.planePts π₀) := by
      have huniv := P.switched_spread_biUnion_eq_univ hS
      ext x
      constructor
      · intro hx
        have hxU : x ∈ S.biUnion (P.switchedPts π₀ σ) := huniv ▸ Finset.mem_univ x
        rw [Finset.mem_biUnion] at hxU ⊢
        rcases hxU with ⟨L, hLS, hxL⟩
        simp only [switchedPts, hall_out L hLS, ↓reduceIte] at hxL
        exact ⟨L, hLS, Finset.mem_inter.mpr ⟨hxL, hx⟩⟩
      · intro hx
        rw [Finset.mem_biUnion] at hx
        rcases hx with ⟨L, _, hxL⟩
        exact (Finset.mem_inter.mp hxL).2
    have hcard_le : (P.planePts π₀).card ≤ S.card := by
      rw [hcov]
      calc
        (S.biUnion fun L => P.linePts L ∩ P.planePts π₀).card
            ≤ ∑ L ∈ S, (P.linePts L ∩ P.planePts π₀).card := Finset.card_biUnion_le
        _ = ∑ L ∈ S, 1 := Finset.sum_congr rfl fun L hL =>
            P.card_inter_line_plane_of_not_sub (hall_out L hL)
        _ = S.card := by simp
    rw [P.card_planePts, hS.1] at hcard_le
    have := P.hq
    omega
  have hSin_eq1 : Sin.card = 1 := by omega
  obtain ⟨L₀, hL₀_eq⟩ := Finset.card_eq_one.mp hSin_eq1
  have hL₀_mem : L₀ ∈ Sin := by rw [hL₀_eq]; exact Finset.mem_singleton_self L₀
  simp only [Sin, Finset.mem_filter] at hL₀_mem
  set S' := S.erase L₀
  have hS'_out : ∀ L ∈ S', ¬ P.linePts L ⊆ P.planePts π₀ := by
    intro L hL hsub
    rw [Finset.mem_erase] at hL
    have : L ∈ Sin := Finset.mem_filter.mpr ⟨hL.2, hsub⟩
    rw [hL₀_eq, Finset.mem_singleton] at this
    exact hL.1 this
  have hS'_card : S'.card = q ^ 2 := by
    rw [Finset.card_erase_of_mem hL₀_mem.1, hS.1]
    omega
  have hS'_disj : Set.PairwiseDisjoint (S' : Set P.Line) P.linePts := by
    intro L₁ hL₁ L₂ hL₂ hne
    have hL₁' : L₁ ∈ S' := hL₁
    have hL₂' : L₂ ∈ S' := hL₂
    have hsw : Disjoint (P.switchedPts π₀ σ L₁) (P.switchedPts π₀ σ L₂) :=
      hS.2 (Finset.mem_of_mem_erase hL₁') (Finset.mem_of_mem_erase hL₂') hne
    change Disjoint (P.linePts L₁) (P.linePts L₂)
    simpa only [switchedPts, hS'_out L₁ hL₁', hS'_out L₂ hL₂', ↓reduceIte] using hsw
  obtain ⟨M, hM⟩ := P.deficiency_one_line_lemma S' hS'_card hS'_disj
  have hU_eq_sw : Finset.univ \ S'.biUnion P.linePts = (P.linePts L₀).image σ := by
    have huniv := P.switched_spread_biUnion_eq_univ hS
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hnot
      have hxU : x ∈ S.biUnion (P.switchedPts π₀ σ) := huniv ▸ Finset.mem_univ x
      rw [Finset.mem_biUnion] at hxU
      rcases hxU with ⟨L, hLS, hxL⟩
      by_cases hLL₀ : L = L₀
      · subst hLL₀
        simpa only [switchedPts, hL₀_mem.2, ↓reduceIte] using hxL
      · exfalso
        have hLS' : L ∈ S' := Finset.mem_erase.mpr ⟨hLL₀, hLS⟩
        simp only [switchedPts, hS'_out L hLS', ↓reduceIte] at hxL
        exact hnot ⟨L, hLS', hxL⟩
    · intro hxσ ⟨L, hLS', hxL⟩
      have hdisj := hS.2 hL₀_mem.1 (Finset.mem_of_mem_erase hLS') (Finset.ne_of_mem_erase hLS').symm
      have h1 : x ∈ P.switchedPts π₀ σ L₀ := by
        simpa only [switchedPts, hL₀_mem.2, ↓reduceIte] using hxσ
      have h2 : x ∈ P.switchedPts π₀ σ L := by
        simpa only [switchedPts, hS'_out L hLS', ↓reduceIte] using hxL
      exact Finset.disjoint_left.mp hdisj h1 h2
  refine ⟨L₀, ⟨hL₀_mem.1, hL₀_mem.2, M, hM.symm.trans hU_eq_sw⟩, ?_⟩
  intro L ⟨hLS, hLsub, _⟩
  have hLin : L ∈ Sin := Finset.mem_filter.mpr ⟨hLS, hLsub⟩
  rw [hL₀_eq, Finset.mem_singleton] at hLin
  exact hLin

/-- **Theorem A1 (Part 1)**: Every moved block of a 1-plane switch — i.e., a switched block
`σ(L₀)` inside `π₀` that is not a genuine line of `PG3 q` — lies in **0 spreads**. -/
theorem plane_switch_no_spread_moved {π₀ : P.Plane} {σ : Equiv.Perm P.Point}
    {L₀ : P.Line} (hL₀ : P.linePts L₀ ⊆ P.planePts π₀)
    (hmoved : ∀ M : P.Line, P.linePts M ≠ (P.linePts L₀).image σ)
    {S : Finset P.Line} (hS : P.IsSwitchedSpread π₀ σ S) :
    L₀ ∉ S := by
  intro hL₀S
  obtain ⟨L₁, ⟨hL₁S, hL₁sub, M, hM⟩, _⟩ := P.switched_spread_unique_in_plane hS
  have heq : L₀ = L₁ := by
    by_contra hne
    have hmeet := P.lines_in_plane_not_disjoint hL₀ hL₁sub
    rw [Finset.not_disjoint_iff] at hmeet
    obtain ⟨z, hz₀, hz₁⟩ := hmeet
    have hdisj := hS.2 hL₀S hL₁S hne
    have h1 : σ z ∈ P.switchedPts π₀ σ L₀ := by
      simp only [switchedPts, hL₀, ↓reduceIte]
      exact Finset.mem_image_of_mem σ hz₀
    have h2 : σ z ∈ P.switchedPts π₀ σ L₁ := by
      simp only [switchedPts, hL₁sub, ↓reduceIte]
      exact Finset.mem_image_of_mem σ hz₁
    exact Finset.disjoint_left.mp hdisj h1 h2
  subst heq
  exact hmoved M hM

/-- **Theorem A1 (Part 2)**: If a 1-plane switch preserves `0` lines of `π₀` as genuine lines
of `PG3 q` (i.e. `σ(Lines(π₀)) ∩ Lines(π₀) = ∅`), then **no spread exists at all**. -/
theorem plane_switch_no_spreads_of_no_fixed {π₀ : P.Plane} {σ : Equiv.Perm P.Point}
    (hno : ∀ L : P.Line, P.linePts L ⊆ P.planePts π₀ →
      ∀ M : P.Line, P.linePts M ≠ (P.linePts L).image σ)
    (S : Finset P.Line) :
    ¬ P.IsSwitchedSpread π₀ σ S := by
  intro hS
  obtain ⟨L₀, ⟨_, hL₀sub, M, hM⟩, _⟩ := P.switched_spread_unique_in_plane hS
  exact hno L₀ hL₀sub M hM

/-- **Theorem A1 (Corollary)**: For any non-collineation 1-plane switch (at least one line `L₀`
of `π₀` maps to a non-line `σ(L₀)`), there exists a block lying in `0` spreads, so no spread
system covering all blocks (and in particular no Moore spread system) can exist. -/
theorem plane_switch_no_spread_covering_all_of_not_collineation
    {π₀ : P.Plane} {σ : Equiv.Perm P.Point}
    (hnotcoll : ∃ L₀ : P.Line, P.linePts L₀ ⊆ P.planePts π₀ ∧
      ∀ M : P.Line, P.linePts M ≠ (P.linePts L₀).image σ) :
    ∃ L₀ : P.Line, ∀ S : Finset P.Line, P.IsSwitchedSpread π₀ σ S → L₀ ∉ S := by
  obtain ⟨L₀, hL₀sub, hmoved⟩ := hnotcoll
  exact ⟨L₀, fun _ hS => P.plane_switch_no_spread_moved hL₀sub hmoved hS⟩

end PG3

/-! ### Theorem C: Singer-Cycle Coset Spreads on `ZMod (8 * m)` -/

section SingerCosetSpreads

local instance neZero_eight_mul (m : ℕ) [NeZero m] : NeZero (8 * m) :=
  ⟨by have := NeZero.ne m; omega⟩

/-- A valid `m`-block spread of size-8 blocks partitioning `ZMod (8 * m)`. -/
def IsZMod8Spread (m : ℕ) [NeZero m] (S : Finset (Finset (ZMod (8 * m)))) : Prop :=
  S.card = m ∧
  (∀ B ∈ S, B.card = 8) ∧
  Set.PairwiseDisjoint (S : Set (Finset (ZMod (8 * m)))) id ∧
  S.biUnion id = Finset.univ

/-- Canonical reduction ring homomorphism `ZMod (8 * m) →+* ZMod m`. -/
def modM (m : ℕ) : ZMod (8 * m) →+* ZMod m :=
  ZMod.castHom (dvd_mul_left m 8) (ZMod m)

/-- The short orbit `S₀ = {m * k : k ∈ Fin 8} ⊂ ZMod (8 * m)`. -/
def shortOrbit (m : ℕ) : Finset (ZMod (8 * m)) :=
  Finset.univ.image fun k : Fin 8 => ((m * k.val : ℕ) : ZMod (8 * m))

/-- The translated short orbit `S₀ + r` for a residue `r : ZMod m`. -/
def shortOrbitCoset (m : ℕ) (r : ZMod m) : Finset (ZMod (8 * m)) :=
  (shortOrbit m).image fun x => x + (r.val : ZMod (8 * m))

/-- The short-orbit spread `{S₀ + r : r ∈ ZMod m}` on `ZMod (8 * m)`. -/
def shortOrbitSpread (m : ℕ) [NeZero m] : Finset (Finset (ZMod (8 * m))) :=
  Finset.univ.image (shortOrbitCoset m)

/-- A block `b ⊂ ZMod (8 * m)` avoids nonzero multiples of `m` in its pairwise differences. -/
def AvoidsMultiplesOfM (m : ℕ) (b : Finset (ZMod (8 * m))) : Prop :=
  ∀ x ∈ b, ∀ y ∈ b, (∃ k : Fin 8, x - y = ((m * k.val : ℕ) : ZMod (8 * m))) → x = y

/-- The Singer-cycle coset spread generated by a qualifying size-8 block `b ⊂ ZMod (8 * m)`:
`{b + m * k : k ∈ Fin 8} ∪ {S₀ + r : r ∉ b mod m}`. -/
def cosetSpread (m : ℕ) [NeZero m] (b : Finset (ZMod (8 * m))) : Finset (Finset (ZMod (8 * m))) :=
  (Finset.univ.image fun k : Fin 8 => b.image (· + ((m * k.val : ℕ) : ZMod (8 * m)))) ∪
    ((Finset.univ \ b.image (modM m)).image (shortOrbitCoset m))

lemma modM_mul_m (m : ℕ) (k : ℕ) : modM m ((m * k : ℕ) : ZMod (8 * m)) = 0 := by
  rw [modM, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]

lemma mem_shortOrbitCoset_iff {m : ℕ} [NeZero m] (r : ZMod m) (z : ZMod (8 * m)) :
    z ∈ shortOrbitCoset m r ↔ modM m z = r := by
  constructor
  · intro hz
    simp only [shortOrbitCoset, shortOrbit, Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [map_add, modM_mul_m, zero_add]
    simp [modM]
  · intro hmod
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hz_lt : z.val < 8 * m := z.val_lt
    have hk_lt : z.val / m < 8 := Nat.div_lt_of_lt_mul (by omega)
    have hrem : z.val % m = r.val := by
      have hcast : ((z.val : ℕ) : ZMod m) = r := by
        simpa [modM] using hmod
      rw [← hcast, ZMod.val_natCast]
    refine Finset.mem_image.mpr ⟨((m * (z.val / m) : ℕ) : ZMod (8 * m)),
      Finset.mem_image.mpr ⟨⟨z.val / m, hk_lt⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    have hdiv : m * (z.val / m) + r.val = z.val := by
      rw [← hrem]
      exact Nat.div_add_mod z.val m
    calc
      ((m * (z.val / m) : ℕ) : ZMod (8 * m)) + (r.val : ZMod (8 * m))
          = ((m * (z.val / m) + r.val : ℕ) : ZMod (8 * m)) := by push_cast; rfl
      _ = (z.val : ZMod (8 * m)) := by rw [hdiv]
      _ = z := ZMod.natCast_zmod_val z

lemma card_shortOrbit {m : ℕ} [NeZero m] : (shortOrbit m).card = 8 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [shortOrbit, Finset.card_image_of_injective]
  · simp
  · intro k₁ k₂ heq
    have h1 : m * k₁.val < 8 * m :=
      (Nat.mul_lt_mul_of_pos_left k₁.isLt hm_pos).trans_eq (Nat.mul_comm m 8)
    have h2 : m * k₂.val < 8 * m :=
      (Nat.mul_lt_mul_of_pos_left k₂.isLt hm_pos).trans_eq (Nat.mul_comm m 8)
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm_pos hval)

lemma card_shortOrbitCoset {m : ℕ} [NeZero m] (r : ZMod m) :
    (shortOrbitCoset m r).card = 8 := by
  rw [shortOrbitCoset, Finset.card_image_of_injective _ (add_left_injective _), card_shortOrbit]

lemma shortOrbitCoset_injective {m : ℕ} [NeZero m] :
    Function.Injective (shortOrbitCoset m) := by
  intro r₁ r₂ heq
  have hne : (shortOrbitCoset m r₁).Nonempty := by
    rw [← Finset.card_pos, card_shortOrbitCoset]; omega
  obtain ⟨z, hz⟩ := hne
  have h1 := (mem_shortOrbitCoset_iff r₁ z).mp hz
  have h2 := (mem_shortOrbitCoset_iff r₂ z).mp (heq ▸ hz)
  exact h1.symm.trans h2

/-- **Theorem C (Short-Orbit Spread)**: `{S₀ + r : r ∈ ZMod m}` is a valid `m`-block spread of
size-8 blocks partitioning `ZMod (8 * m)`. -/
theorem shortOrbitSpread_isValid (m : ℕ) [NeZero m] :
    IsZMod8Spread m (shortOrbitSpread m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [shortOrbitSpread, Finset.card_image_of_injective _ shortOrbitCoset_injective,
      Finset.card_univ, ZMod.card]
  · intro B hB
    simp only [shortOrbitSpread, Finset.mem_image, Finset.mem_univ, true_and] at hB
    rcases hB with ⟨r, rfl⟩
    exact card_shortOrbitCoset r
  · intro B₁ hB₁ B₂ hB₂ hne
    simp only [Finset.mem_coe, shortOrbitSpread, Finset.mem_image, Finset.mem_univ,
      true_and] at hB₁ hB₂
    rcases hB₁ with ⟨r₁, rfl⟩
    rcases hB₂ with ⟨r₂, rfl⟩
    change Disjoint (shortOrbitCoset m r₁) (shortOrbitCoset m r₂)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have h1 := (mem_shortOrbitCoset_iff r₁ z).mp hz₁
    have h2 := (mem_shortOrbitCoset_iff r₂ z).mp hz₂
    exact hne (by rw [← h1, h2])
  · ext z
    simp only [Finset.mem_biUnion, id_eq, shortOrbitSpread, Finset.mem_image, Finset.mem_univ,
      true_and, iff_true]
    exact ⟨shortOrbitCoset m (modM m z), ⟨modM m z, rfl⟩,
      (mem_shortOrbitCoset_iff (modM m z) z).mpr rfl⟩

/-- Avoiding nonzero multiples of `m` in pairwise differences is equivalent to having distinct
residues modulo `m`. -/
lemma avoidsMultiplesOfM_iff_injOn_modM {m : ℕ} [NeZero m] (b : Finset (ZMod (8 * m))) :
    AvoidsMultiplesOfM m b ↔ Set.InjOn (modM m) (b : Set (ZMod (8 * m))) := by
  constructor
  · intro hav x hx y hy hmod
    have hsub0 : modM m (x - y) = 0 := by rw [map_sub, hmod, sub_self]
    have hmem : x - y ∈ shortOrbitCoset m 0 := (mem_shortOrbitCoset_iff 0 (x - y)).mpr hsub0
    simp only [shortOrbitCoset, shortOrbit, Finset.mem_image, Finset.mem_univ, true_and,
      ZMod.val_zero, Nat.cast_zero, add_zero] at hmem
    rcases hmem with ⟨_, ⟨k, rfl⟩, hk⟩
    exact hav x hx y hy ⟨k, hk.symm⟩
  · intro hinj x hx y hy ⟨k, hk⟩
    apply hinj hx hy
    have hsub0 : modM m (x - y) = 0 := by rw [hk, modM_mul_m]
    rw [map_sub, sub_eq_zero] at hsub0
    exact hsub0

/-- **Theorem C (Coset Spread)**: For any size-8 block `b ⊂ ZMod (8 * m)` whose pairwise
differences avoid nonzero multiples of `m` (equivalently, 8 distinct residues mod `m`),
`cosetSpread m b = {b + m * k : k ∈ Fin 8} ∪ {S₀ + r : r ∉ b mod m}` is a valid `m`-block
spread partitioning `ZMod (8 * m)`. -/
theorem cosetSpread_isValid (m : ℕ) [NeZero m] (b : Finset (ZMod (8 * m)))
    (hb_card : b.card = 8) (hb_diff : AvoidsMultiplesOfM m b) :
    IsZMod8Spread m (cosetSpread m b) := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hinj : Set.InjOn (modM m) (b : Set (ZMod (8 * m))) :=
    (avoidsMultiplesOfM_iff_injOn_modM b).mp hb_diff
  set F₁ : Finset (Finset (ZMod (8 * m))) :=
    Finset.univ.image fun k : Fin 8 => b.image (· + ((m * k.val : ℕ) : ZMod (8 * m)))
  set F₂ : Finset (Finset (ZMod (8 * m))) :=
    (Finset.univ \ b.image (modM m)).image (shortOrbitCoset m)
  have hcoset : cosetSpread m b = F₁ ∪ F₂ := rfl
  have hF₁_card_blk : ∀ B ∈ F₁, B.card = 8 := by
    intro B hB
    simp only [F₁, Finset.mem_image, Finset.mem_univ, true_and] at hB
    rcases hB with ⟨k, rfl⟩
    rw [Finset.card_image_of_injective _ (add_left_injective _), hb_card]
  have hF₂_card_blk : ∀ B ∈ F₂, B.card = 8 := by
    intro B hB
    simp only [F₂, Finset.mem_image] at hB
    rcases hB with ⟨r, _, rfl⟩
    exact card_shortOrbitCoset r
  have hF₁_mod : ∀ k : Fin 8, ∀ z ∈ b.image (· + ((m * k.val : ℕ) : ZMod (8 * m))),
      modM m z ∈ b.image (modM m) := by
    intro k z hz
    rcases Finset.mem_image.mp hz with ⟨x, hxb, rfl⟩
    rw [map_add, modM_mul_m, add_zero]
    exact Finset.mem_image_of_mem (modM m) hxb
  have hF₁_disj : ∀ k₁ k₂ : Fin 8, k₁ ≠ k₂ →
      Disjoint (b.image (· + ((m * k₁.val : ℕ) : ZMod (8 * m))))
               (b.image (· + ((m * k₂.val : ℕ) : ZMod (8 * m)))) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_image.mp hz₁ with ⟨x, hxb, hzx⟩
    rcases Finset.mem_image.mp hz₂ with ⟨y, hyb, hzy⟩
    have heq_z : x + ((m * k₁.val : ℕ) : ZMod (8 * m)) = y + ((m * k₂.val : ℕ) : ZMod (8 * m)) :=
      hzx.trans hzy.symm
    have hmod : modM m x = modM m y := by
      have h := congrArg (modM m) heq_z
      simp only [map_add, modM_mul_m, add_zero] at h
      exact h
    have hxy : x = y := hinj hxb hyb hmod
    subst hxy
    have hmk : ((m * k₁.val : ℕ) : ZMod (8 * m)) = ((m * k₂.val : ℕ) : ZMod (8 * m)) :=
      add_left_cancel heq_z
    have h1 : m * k₁.val < 8 * m :=
      (Nat.mul_lt_mul_of_pos_left k₁.isLt hm_pos).trans_eq (Nat.mul_comm m 8)
    have h2 : m * k₂.val < 8 * m :=
      (Nat.mul_lt_mul_of_pos_left k₂.isLt hm_pos).trans_eq (Nat.mul_comm m 8)
    have hval := congrArg ZMod.val hmk
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_left hm_pos hval))
  have hblk_card : ∀ B ∈ cosetSpread m b, B.card = 8 := by
    intro B hB
    rw [hcoset] at hB
    rcases Finset.mem_union.mp hB with h1 | h2
    · exact hF₁_card_blk B h1
    · exact hF₂_card_blk B h2
  have hpw_disj : Set.PairwiseDisjoint (cosetSpread m b : Set (Finset (ZMod (8 * m)))) id := by
    intro B₁ hB₁ B₂ hB₂ hne
    change Disjoint B₁ B₂
    have hB₁' : B₁ ∈ F₁ ∪ F₂ := hB₁
    have hB₂' : B₂ ∈ F₁ ∪ F₂ := hB₂
    rcases Finset.mem_union.mp hB₁' with h1₁ | h2₁ <;>
    rcases Finset.mem_union.mp hB₂' with h1₂ | h2₂
    · simp only [F₁, Finset.mem_image, Finset.mem_univ, true_and] at h1₁ h1₂
      rcases h1₁ with ⟨k₁, rfl⟩
      rcases h1₂ with ⟨k₂, rfl⟩
      exact hF₁_disj k₁ k₂ (fun h => hne (by rw [h]))
    · simp only [F₁, Finset.mem_image, Finset.mem_univ, true_and] at h1₁
      simp only [F₂, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and] at h2₂
      rcases h1₁ with ⟨k, rfl⟩
      rcases h2₂ with ⟨r, hr_not, rfl⟩
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      have hm1 := hF₁_mod k z hz₁
      have hm2 := (mem_shortOrbitCoset_iff r z).mp hz₂
      exact hr_not (Finset.mem_image.mp (hm2 ▸ hm1))
    · simp only [F₂, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and] at h2₁
      simp only [F₁, Finset.mem_image, Finset.mem_univ, true_and] at h1₂
      rcases h2₁ with ⟨r, hr_not, rfl⟩
      rcases h1₂ with ⟨k, rfl⟩
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      have hm1 := (mem_shortOrbitCoset_iff r z).mp hz₁
      have hm2 := hF₁_mod k z hz₂
      exact hr_not (Finset.mem_image.mp (hm1 ▸ hm2))
    · simp only [F₂, Finset.mem_image] at h2₁ h2₂
      rcases h2₁ with ⟨r₁, _, rfl⟩
      rcases h2₂ with ⟨r₂, _, rfl⟩
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      have hm1 := (mem_shortOrbitCoset_iff r₁ z).mp hz₁
      have hm2 := (mem_shortOrbitCoset_iff r₂ z).mp hz₂
      exact hne (by rw [← hm1, hm2])
  have hunion : (cosetSpread m b).biUnion id = Finset.univ := by
    ext z
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    by_cases hmod : modM m z ∈ b.image (modM m)
    · rcases Finset.mem_image.mp hmod with ⟨x, hxb, hxmod⟩
      have hdiff0 : modM m (z - x) = 0 := by rw [map_sub, hxmod, sub_self]
      have hmem0 := (mem_shortOrbitCoset_iff 0 (z - x)).mpr hdiff0
      simp only [shortOrbitCoset, shortOrbit, Finset.mem_image, Finset.mem_univ, true_and,
        ZMod.val_zero, Nat.cast_zero, add_zero] at hmem0
      rcases hmem0 with ⟨_, ⟨k, rfl⟩, hk⟩
      refine ⟨b.image (· + ((m * k.val : ℕ) : ZMod (8 * m))),
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩), ?_⟩
      refine Finset.mem_image.mpr ⟨x, hxb, ?_⟩
      rw [hk]
      abel
    · refine ⟨shortOrbitCoset m (modM m z),
        Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨modM m z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmod⟩, rfl⟩),
        (mem_shortOrbitCoset_iff (modM m z) z).mpr rfl⟩
  have hcard_total : (cosetSpread m b).card = m := by
    have hcov := congrArg Finset.card hunion
    rw [Finset.card_biUnion hpw_disj, Finset.card_univ, ZMod.card] at hcov
    have hsum : ∑ B ∈ cosetSpread m b, (id B).card = (cosetSpread m b).card * 8 := by
      simp only [id_eq]
      rw [Finset.sum_congr rfl (fun B hB => hblk_card B hB), Finset.sum_const, smul_eq_mul]
    rw [hsum] at hcov
    omega
  exact ⟨hcard_total, hblk_card, hpw_disj, hunion⟩

/-- Negating a qualifying block preserves its cardinality and the difference-avoidance property,
yielding a second valid `m`-block spread `cosetSpread m (-b)`. -/
theorem cosetSpread_neg_isValid (m : ℕ) [NeZero m] (b : Finset (ZMod (8 * m)))
    (hb_card : b.card = 8) (hb_diff : AvoidsMultiplesOfM m b) :
    IsZMod8Spread m (cosetSpread m (b.image (-·))) := by
  apply cosetSpread_isValid m (b.image (-·))
  · rw [Finset.card_image_of_injective _ neg_injective, hb_card]
  · rw [avoidsMultiplesOfM_iff_injOn_modM] at hb_diff ⊢
    intro x hx y hy hmod
    rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y₀, hy₀, rfl⟩
    simp only [map_neg, neg_inj] at hmod
    rw [hb_diff hx₀ hy₀ hmod]

/-! ### Specialization to `m = 50` (`S(2, 8, 400)` on `ZMod 400`) -/

theorem shortOrbitSpread_50_isValid :
    IsZMod8Spread 50 (shortOrbitSpread 50) :=
  shortOrbitSpread_isValid 50

theorem cosetSpread_50_isValid (b : Finset (ZMod (8 * 50)))
    (hb_card : b.card = 8) (hb_diff : AvoidsMultiplesOfM 50 b) :
    IsZMod8Spread 50 (cosetSpread 50 b) :=
  cosetSpread_isValid 50 b hb_card hb_diff

theorem cosetSpread_50_neg_isValid (b : Finset (ZMod (8 * 50)))
    (hb_card : b.card = 8) (hb_diff : AvoidsMultiplesOfM 50 b) :
    IsZMod8Spread 50 (cosetSpread 50 (b.image (-·))) :=
  cosetSpread_neg_isValid 50 b hb_card hb_diff

end SingerCosetSpreads

end Graphs.Steiner
