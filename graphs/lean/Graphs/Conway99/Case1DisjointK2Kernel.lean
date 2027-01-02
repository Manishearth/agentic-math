import Graphs.Conway99.P3Q2TriangleKernel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway-99 `p = 3` Case-1 Disjoint-`K₂` (`2 K₂ ⊂ H₆`) `M₋` Kernel & `H#2` Double Kernel

Formalizes the zero-computer `p = 3` Case-1 (`P3Case1Frame`) `M₋` spectral kernel theorems in pure
integer arithmetic (**zero floating point, zero `ℝ`, zero `√3`, zero `native_decide`, zero
`sorry`, zero extra axioms**):

1. **General `2 K₂ ⊂ H₆` Global `M₋` Kernel (`p3Case1_disjoint_k2_kernel`):**
   For **ANY** `P3Case1Frame G g` of **ANY** Conway-99 graph `G` and **ANY** induced `2 K₂`
   `{{a, b}, {c, d}} ⊂ F.h6Graph hg3` (four pairwise-distinct triangle orbits with `a ~ b`,
   `c ~ d`, and no cross-edges between `{a, b}` and `{c, d}`), the `g`-invariant vector
   `v = 1_{T_a ∪ T_b} - 1_{T_c ∪ T_d}` satisfies `∑ v = 0` and `M₋ v = 0` globally on all `99`
   vertices (`3 v_x = (A v)_x`), forcing:
   - `F.qTI a j + F.qTI b j = F.qTI c j + F.qTI d j` for **all `27`** independent orbits `j`
     (`40 / 64` `X`-column elimination, leaving `24 / 64`);
   - `|N_{H₆}(e) ∩ {a, b}| = |N_{H₆}(e) ∩ {c, d}|` for every outside `T`-orbit `e ∉ {a, b, c, d}`.
2. **Concrete `H#2 ≅ 2 K₂ ⊔ 2 K₁` (`h2Graph`, edges `{0, 3}, {4, 5}`, isolated `{1, 2}`):**
   - Exact finite `X`-column survival counts (`p3Case1_h2_column_counts`): `24 / 64` columns
     survive `x₀ + x₃ = x₄ + x₅`, and under `q = 1 - (x₀ + x₃ + x₄ + x₅) + x₁ + x₂`, exactly
     `8 / 24` (`q = 0`), `5 / 24` (`q = 1`), and `2 / 24` (`q = 2`) survive (`16, 19, 22` killed).
   - Unique forced `wt ≥ 4` orbit & `1 + 20 + 6 = 27` partition (`p3Case1_h2_unique_wt4_and_partition`):
     proves `G[0, 3] = G[4, 5] = 1` (`∑_j X[0, j] X[3, j] = 1`), so there exists a **unique**
     `jStar : Fin 27` with `X[0] = X[3] = X[4] = X[5] = 1`, alongside exactly `20` orbits with
     `X[0] + X[3] = X[4] + X[5] = 1` and `6` orbits with `X[0] = X[3] = X[4] = X[5] = 0`.
   - Second exact `M₋` kernel `u_{j*}` in the `(0, 0)` branch (`p3Case1_h2_jstar_kernel`):
     when `X[·, jStar] = (1, 0, 0, 1, 1, 1)`, the vector
     `u_{j*} = 1_{T_0 ∪ T_3 ∪ T_4 ∪ T_5} - 1_{T_1 ∪ T_2} + 1_{I_{j*}}` has orbit-coordinate sum `3`
     and `99`-vertex sum `S = 9`, lies globally in `ker(M₋)` (`9 (3 u_x - (A u)_x) + 9 = 0`), and
     linearly fixes **all `26`** entries `j ≠ jStar` of row `Q[jStar, j]`:
     `Q[jStar, j] = 1 - (X[0, j] + X[3, j] + X[4, j] + X[5, j]) + X[1, j] + X[2, j]`
     `= 1 - 2 (X[0, j] + X[3, j]) + X[1, j] + X[2, j]`,
     forbidding `(X[1], X[2]) = (0, 0)` on the `20` weight-`1` orbits and `(1, 1)` on the `6`
     weight-`0` orbits.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section H2Graph

/-- Adjacency predicate of `H#2 ≅ 2 K₂ ⊔ 2 K₁` with edges `{0, 3}` and `{4, 5}` and isolated
vertices `{1, 2}`. -/
def h2Adj : Fin 6 → Fin 6 → Bool
  | 0, 3 | 3, 0 | 4, 5 | 5, 4 => true
  | _, _ => false

/-- Concrete `6`-vertex graph `H#2 ≅ 2 K₂ ⊔ 2 K₁` (edges `{0, 3}` and `{4, 5}`). -/
def h2Graph : SimpleGraph (Fin 6) where
  Adj a b := h2Adj a b = true
  symm := ⟨by intro a b; fin_cases a <;> fin_cases b <;> decide⟩
  loopless := ⟨by intro a; fin_cases a <;> decide⟩

instance : DecidableRel h2Graph.Adj := fun a b =>
  inferInstanceAs (Decidable (h2Adj a b = true))

/-- Exact finite `X`-column survival counts on `{0, 1}⁶` (`64` columns) for `H#2`:
- `24 / 64` survive the `2 K₂` parity equation `x₀ + x₃ = x₄ + x₅` (`40` killed);
- conditioned on `1 - (x₀ + x₃ + x₄ + x₅) + x₁ + x₂ = q`, exactly `8` survive for `q = 0`,
  `5` for `q = 1`, and `2` for `q = 2` (`16, 19, 22` killed out of `24`). -/
theorem p3Case1_h2_column_counts :
    let b2i : Bool → ℤ := fun b => if b then 1 else 0
    let ok2K2 : Bool × Bool × Bool × Bool × Bool × Bool → Bool :=
      fun ⟨x0, _, _, x3, x4, x5⟩ =>
        decide (b2i x0 + b2i x3 = b2i x4 + b2i x5)
    let rhs : Bool × Bool × Bool × Bool × Bool × Bool → ℤ :=
      fun ⟨x0, x1, x2, x3, x4, x5⟩ =>
        1 - (b2i x0 + b2i x3 + b2i x4 + b2i x5) + b2i x1 + b2i x2
    (Finset.univ.filter fun c => ok2K2 c = true).card = 24 ∧
    (Finset.univ.filter fun c => ok2K2 c = true ∧ rhs c = 0).card = 8 ∧
    (Finset.univ.filter fun c => ok2K2 c = true ∧ rhs c = 1).card = 5 ∧
    (Finset.univ.filter fun c => ok2K2 c = true ∧ rhs c = 2).card = 2 := by
  decide

end H2Graph

section Case1V0Lift

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {g : G ≃g G}

/-- Lift a `33`-orbit `g`-invariant weight vector `(y : Fin 6 → ℤ, z : Fin 27 → ℤ)` on
`P3Case1Frame G g` to all `99` vertices of `V`. -/
noncomputable def case1LiftV0 (F : P3Case1Frame G g) (y : Fin 6 → ℤ) (z : Fin 27 → ℤ) (v : V) : ℤ :=
  (∑ a : Fin 6, if v ∈ F.tOrbit a then y a else 0) +
  (∑ u : Fin 27, if v ∈ F.iOrbit u then z u else 0)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma gPow_add (hg3 : g ^ 3 = 1) (r s : Fin 3) (v : V) :
    (g ^ r.val) ((g ^ s.val) v) = (g ^ (r + s).val) v := by
  have h : g ^ (r.val + s.val) = g ^ (r + s).val := by
    rw [Fin.val_add, ← Nat.div_add_mod (r.val + s.val) 3, pow_add, pow_mul, hg3, one_pow, one_mul,
      Nat.div_add_mod]
  change (g ^ r.val * g ^ s.val) v = _
  rw [← pow_add, h]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma gPow_shift_adj (hg3 : g ^ 3 = 1) (r s k : Fin 3) (x y : V) :
    G.Adj ((g ^ r.val) x) ((g ^ s.val) y) ↔
      G.Adj ((g ^ (r + k).val) x) ((g ^ (s + k).val) y) := by
  rw [← (g ^ k.val).map_rel_iff, gPow_add hg3, gPow_add hg3, add_comm k r, add_comm k s]

omit [DecidableRel G.Adj] in
private lemma case1_sum_univ (F : P3Case1Frame G g) (h : V → ℤ) :
    ∑ v : V, h v =
      (∑ a : Fin 6, ∑ r : Fin 3, h (F.tVert a r)) +
      (∑ u : Fin 27, ∑ r : Fin 3, h (F.iVert u r)) := by
  let e : (Fin 6 ⊕ Fin 27) × Fin 3 ≃ V := Equiv.ofBijective _ F.vert_bij
  rw [← Fintype.sum_equiv e (fun x => h (e x)) h (fun _ => rfl),
    Fintype.sum_prod_type, Fintype.sum_sum_type]
  rfl

omit [DecidableRel G.Adj] in
private lemma case1LiftV0_tVert (F : P3Case1Frame G g) (y : Fin 6 → ℤ) (z : Fin 27 → ℤ)
    (a : Fin 6) (r : Fin 3) :
    case1LiftV0 F y z (F.tVert a r) = y a := by
  dsimp only [case1LiftV0]
  have h1 : (∑ b : Fin 6, if F.tVert a r ∈ F.tOrbit b then y b else 0) = y a := by
    rw [Finset.sum_eq_single a]
    · simp [P3Case1Frame.tOrbit]
    · intro b _ hba
      have hnm : F.tVert a r ∉ F.tOrbit b := fun hm => by
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hm; exact hba (F.tVert_inj h).1
      simp [hnm]
    · intro ha; exact (ha (Finset.mem_univ _)).elim
  have h2 : (∑ u : Fin 27, if F.tVert a r ∈ F.iOrbit u then z u else 0) = 0 :=
    Finset.sum_eq_zero fun u _ => by
      have hnm : F.tVert a r ∉ F.iOrbit u := fun hm => by
        obtain ⟨s, _, h⟩ := Finset.mem_image.mp hm; exact F.tVert_ne_iVert a u r s h.symm
      simp [hnm]
  rw [h1, h2, add_zero]

omit [DecidableRel G.Adj] in
private lemma case1LiftV0_iVert (F : P3Case1Frame G g) (y : Fin 6 → ℤ) (z : Fin 27 → ℤ)
    (u : Fin 27) (r : Fin 3) :
    case1LiftV0 F y z (F.iVert u r) = z u := by
  dsimp only [case1LiftV0]
  have h1 : (∑ a : Fin 6, if F.iVert u r ∈ F.tOrbit a then y a else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => by
      have hnm : F.iVert u r ∉ F.tOrbit a := fun hm => by
        obtain ⟨s, _, h⟩ := Finset.mem_image.mp hm; exact F.tVert_ne_iVert a u s r h
      simp [hnm]
  have h2 : (∑ v : Fin 27, if F.iVert u r ∈ F.iOrbit v then z v else 0) = z u := by
    rw [Finset.sum_eq_single u]
    · simp [P3Case1Frame.iOrbit]
    · intro v _ hvu
      have hnm : F.iVert u r ∉ F.iOrbit v := fun hm => by
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hm; exact hvu (F.iVert_inj h).1
      simp [hnm]
    · intro hu; exact (hu (Finset.mem_univ _)).elim
  rw [h1, h2, zero_add]

private lemma tVert_adj_tOrbit_card (hG : IsConway99 G) (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    (a b : Fin 6) (r : Fin 3) :
    (Finset.univ.filter fun s : Fin 3 => G.Adj (F.tVert a r) (F.tVert b s)).card =
      if a = b then 2 else if (F.h6Graph hg3).Adj a b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl]
    have hflt : (Finset.univ.filter fun s : Fin 3 => G.Adj (F.tVert a r) (F.tVert a s)) =
        Finset.univ.filter fun s : Fin 3 => r ≠ s := by
      ext s; simp [F.tVert_adj_self hg3 a]
    rw [hflt]
    exact (by decide : ∀ k : Fin 3, (Finset.univ.filter fun s : Fin 3 => k ≠ s).card = 2) r
  · rw [ite_eq_right hab]
    have hshift : (Finset.univ.filter fun s : Fin 3 => G.Adj (F.tVert a r) (F.tVert b s)).card =
        (Finset.univ.filter fun s : Fin 3 => G.Adj (F.tVert a 0) (F.tVert b s)).card := by
      refine (Finset.card_bij (fun s _ => s + r) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_).symm
      · intro s hs
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h := (gPow_shift_adj hg3 0 s r (F.tRep a) (F.tRep b)).mp (Finset.mem_filter.mp hs).2
        rwa [zero_add] at h
      · intro s hs
        refine ⟨s + -r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by abel⟩
        have h := (gPow_shift_adj hg3 r s (-r) (F.tRep a) (F.tRep b)).mp (Finset.mem_filter.mp hs).2
        rwa [add_neg_cancel] at h
    rw [hshift]
    have hle1 : (Finset.univ.filter fun s : Fin 3 => G.Adj (F.tVert a 0) (F.tVert b s)).card ≤ 1 :=
      F.tVert_adj_card_le_one hG hg3 a (F.tRep b) (F.tVert_notMem_other hab)
    by_cases hadj : (F.h6Graph hg3).Adj a b
    · rw [ite_eq_left hadj]
      obtain ⟨_, s, hs⟩ := hadj
      have hpos : 0 < (Finset.univ.filter fun s : Fin 3 => G.Adj (F.tVert a 0) (F.tVert b s)).card :=
        Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
      omega
    · rw [ite_eq_right hadj, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro s hs
      exact hadj ⟨hab, s, (Finset.mem_filter.mp hs).2⟩

private lemma qTI_eq_filter (F : P3Case1Frame G g) (a : Fin 6) (u : Fin 27) :
    F.qTI a u = (Finset.univ.filter fun s : Fin 3 => G.Adj (F.tVert a 0) (F.iVert u s)).card := by
  rw [P3Case1Frame.qTI]
  refine (Finset.card_bij (fun s _ => F.iVert u s)
    (fun s hs => Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hs).2,
       Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    (fun _ _ _ _ h => (F.iVert_inj h).2)
    (fun w hw => by
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
      exact ⟨s, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw).1⟩,
        rfl⟩)).symm

private lemma tVert_adj_iOrbit_card (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    (a : Fin 6) (u : Fin 27) (r : Fin 3) :
    (Finset.univ.filter fun s : Fin 3 => G.Adj (F.tVert a r) (F.iVert u s)).card = F.qTI a u := by
  rw [qTI_eq_filter]
  refine (Finset.card_bij (fun s _ => s + r) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_).symm
  · intro s hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h := (gPow_shift_adj hg3 0 s r (F.tRep a) (F.iRep u)).mp (Finset.mem_filter.mp hs).2
    rwa [zero_add] at h
  · intro s hs
    refine ⟨s + -r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by abel⟩
    have h := (gPow_shift_adj hg3 r s (-r) (F.tRep a) (F.iRep u)).mp (Finset.mem_filter.mp hs).2
    rwa [add_neg_cancel] at h

private lemma iVert_adj_tOrbit_card (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    (u : Fin 27) (a : Fin 6) (r : Fin 3) :
    (Finset.univ.filter fun s : Fin 3 => G.Adj (F.iVert u r) (F.tVert a s)).card = F.qTI a u := by
  rw [qTI_eq_filter]
  refine Finset.card_bij (fun s _ => r + -s) ?_ (fun _ _ _ _ h => by
    have := add_left_cancel h; exact neg_inj.mp this) ?_
  · intro s hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h := (gPow_shift_adj hg3 r s (-s) (F.iRep u) (F.tRep a)).mp (Finset.mem_filter.mp hs).2
    rw [add_neg_cancel] at h
    exact h.symm
  · intro s hs
    refine ⟨r + -s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by abel⟩
    have h := (gPow_shift_adj hg3 0 s (r + -s) (F.tRep a) (F.iRep u)).mp (Finset.mem_filter.mp hs).2
    rw [zero_add] at h
    have hsr : s + (r + -s) = r := by abel
    rw [hsr] at h
    exact h.symm

private lemma qII_eq_filter (F : P3Case1Frame G g) (u v : Fin 27) :
    F.qII u v = (Finset.univ.filter fun s : Fin 3 => G.Adj (F.iVert u 0) (F.iVert v s)).card := by
  rw [P3Case1Frame.qII]
  refine (Finset.card_bij (fun s _ => F.iVert v s)
    (fun s hs => Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hs).2,
       Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    (fun _ _ _ _ h => (F.iVert_inj h).2)
    (fun w hw => by
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
      exact ⟨s, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw).1⟩,
        rfl⟩)).symm

private lemma iVert_adj_iOrbit_card (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    (u v : Fin 27) (r : Fin 3) :
    (Finset.univ.filter fun s : Fin 3 => G.Adj (F.iVert u r) (F.iVert v s)).card = F.qII u v := by
  rw [qII_eq_filter]
  refine (Finset.card_bij (fun s _ => s + r) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_).symm
  · intro s hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h := (gPow_shift_adj hg3 0 s r (F.iRep u) (F.iRep v)).mp (Finset.mem_filter.mp hs).2
    rwa [zero_add] at h
  · intro s hs
    refine ⟨s + -r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by abel⟩
    have h := (gPow_shift_adj hg3 r s (-r) (F.iRep u) (F.iRep v)).mp (Finset.mem_filter.mp hs).2
    rwa [add_neg_cancel] at h

private lemma qII_symm (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1) (u v : Fin 27) :
    F.qII u v = F.qII v u := by
  rw [qII_eq_filter, qII_eq_filter]
  refine Finset.card_bij (fun s _ => -s) ?_ (fun _ _ _ _ h => neg_inj.mp h) ?_
  · intro s hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h := (gPow_shift_adj hg3 0 s (-s) (F.iRep u) (F.iRep v)).mp (Finset.mem_filter.mp hs).2
    rw [zero_add, add_neg_cancel] at h
    exact h.symm
  · intro s hs
    refine ⟨-s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, neg_neg s⟩
    have h := (gPow_shift_adj hg3 0 s (-s) (F.iRep v) (F.iRep u)).mp (Finset.mem_filter.mp hs).2
    rw [zero_add, add_neg_cancel] at h
    exact h.symm

private lemma qII_self (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1) (u : Fin 27) :
    F.qII u u = 0 := by
  rw [qII_eq_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  exact F.iVert_nadj_self hg3 u 0 s (Finset.mem_filter.mp hs).2

private lemma qTI_le_one (hG : IsConway99 G) (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    (a : Fin 6) (u : Fin 27) : F.qTI a u ≤ 1 := by
  rw [qTI_eq_filter]
  exact F.tVert_adj_card_le_one hG hg3 a (F.iRep u) fun s hm => by
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hm
    exact F.tVert_ne_iVert a u r s hr

private lemma case1LiftV0_nb_tVert (hG : IsConway99 G) (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    (y : Fin 6 → ℤ) (z : Fin 27 → ℤ) (a : Fin 6) (r : Fin 3) :
    ∑ w ∈ G.neighborFinset (F.tVert a r), case1LiftV0 F y z w =
      2 * y a + (∑ b : Fin 6, if (F.h6Graph hg3).Adj a b then y b else 0) +
        ∑ u : Fin 27, (F.qTI a u : ℤ) * z u := by
  have hflt : ∑ w ∈ G.neighborFinset (F.tVert a r), case1LiftV0 F y z w =
      ∑ w : V, if G.Adj (F.tVert a r) w then case1LiftV0 F y z w else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [hflt, case1_sum_univ F]
  simp_rw [case1LiftV0_tVert, case1LiftV0_iVert]
  have hT : (∑ b : Fin 6, ∑ s : Fin 3, if G.Adj (F.tVert a r) (F.tVert b s) then y b else 0) =
      2 * y a + ∑ b : Fin 6, if (F.h6Graph hg3).Adj a b then y b else 0 := by
    have hpt : ∀ b : Fin 6,
        (∑ s : Fin 3, if G.Adj (F.tVert a r) (F.tVert b s) then y b else 0) =
          if a = b then 2 * y b else if (F.h6Graph hg3).Adj a b then y b else 0 := fun b => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, tVert_adj_tOrbit_card hG F hg3]
      split_ifs <;> norm_num
    simp_rw [hpt]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ite_eq_left rfl]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ite_eq_right ((F.h6Graph hg3).loopless.irrefl a), zero_add]
    congr 1
    exact Finset.sum_congr rfl fun b hb => ite_eq_right (Finset.mem_erase.mp hb).1.symm
  have hI : (∑ u : Fin 27, ∑ s : Fin 3, if G.Adj (F.tVert a r) (F.iVert u s) then z u else 0) =
      ∑ u : Fin 27, (F.qTI a u : ℤ) * z u :=
    Finset.sum_congr rfl fun u _ => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, tVert_adj_iOrbit_card F hg3]
  rw [hT, hI]

private lemma case1LiftV0_nb_iVert (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    (y : Fin 6 → ℤ) (z : Fin 27 → ℤ) (u : Fin 27) (r : Fin 3) :
    ∑ w ∈ G.neighborFinset (F.iVert u r), case1LiftV0 F y z w =
      (∑ a : Fin 6, (F.qTI a u : ℤ) * y a) + ∑ j : Fin 27, (F.qII u j : ℤ) * z j := by
  have hflt : ∑ w ∈ G.neighborFinset (F.iVert u r), case1LiftV0 F y z w =
      ∑ w : V, if G.Adj (F.iVert u r) w then case1LiftV0 F y z w else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [hflt, case1_sum_univ F]
  simp_rw [case1LiftV0_tVert, case1LiftV0_iVert]
  have hT : (∑ a : Fin 6, ∑ s : Fin 3, if G.Adj (F.iVert u r) (F.tVert a s) then y a else 0) =
      ∑ a : Fin 6, (F.qTI a u : ℤ) * y a :=
    Finset.sum_congr rfl fun a _ => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, iVert_adj_tOrbit_card F hg3]
  have hI : (∑ j : Fin 27, ∑ s : Fin 3, if G.Adj (F.iVert u r) (F.iVert j s) then z j else 0) =
      ∑ j : Fin 27, (F.qII u j : ℤ) * z j :=
    Finset.sum_congr rfl fun j _ => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, iVert_adj_iOrbit_card F hg3]
  rw [hT, hI]

/-- Support-only `V₀` `M₋` kernel-lift on `P3Case1Frame`: if the `M₋` row equation holds on every
orbit in `supp(y, z)`, then `case1LiftV0 F y z ∈ ker(M₋)` globally on all `99` vertices. -/
private lemma case1_v0_mminus_kernel_lift (hG : IsConway99 G) (F : P3Case1Frame G g)
    (hg3 : g ^ 3 = 1) (y : Fin 6 → ℤ) (z : Fin 27 → ℤ) :
    let σ : ℤ := (∑ a : Fin 6, y a) + (∑ u : Fin 27, z u)
    let f : V → ℤ := case1LiftV0 F y z
    (∀ a : Fin 6, y a ≠ 0 →
      3 * (3 * y a - (2 * y a + (∑ b : Fin 6, if (F.h6Graph hg3).Adj a b then y b else 0) +
        ∑ u : Fin 27, (F.qTI a u : ℤ) * z u)) + σ = 0) →
    (∀ u : Fin 27, z u ≠ 0 →
      3 * (3 * z u - ((∑ a : Fin 6, (F.qTI a u : ℤ) * y a) +
        ∑ j : Fin 27, (F.qII u j : ℤ) * z j)) + σ = 0) →
    (∑ v : V, f v = 3 * σ) ∧
    (∀ v : V, 9 * (3 * f v - ∑ w ∈ G.neighborFinset v, f w) + 3 * σ = 0) ∧
    (∀ a : Fin 6,
      3 * (3 * y a - (2 * y a + (∑ b : Fin 6, if (F.h6Graph hg3).Adj a b then y b else 0) +
        ∑ u : Fin 27, (F.qTI a u : ℤ) * z u)) + σ = 0) ∧
    (∀ u : Fin 27,
      3 * (3 * z u - ((∑ a : Fin 6, (F.qTI a u : ℤ) * y a) +
        ∑ j : Fin 27, (F.qII u j : ℤ) * z j)) + σ = 0) := by
  intro σ f hsuppT hsuppI
  have hsum : ∑ v : V, f v = 3 * σ := by
    rw [case1_sum_univ F]
    simp_rw [f, case1LiftV0_tVert, case1LiftV0_iVert, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    dsimp only [σ]; norm_num; ring
  have hzero_pair : ∀ v : V, f v * (3 * (3 * f v - ∑ w ∈ G.neighborFinset v, f w) + σ) = 0 := by
    intro v
    obtain ⟨⟨x, r⟩, rfl⟩ := F.vert_bij.2 v
    rcases x with a | u
    · change f (F.tVert a r) * (3 * (3 * f (F.tVert a r) -
        ∑ w ∈ G.neighborFinset (F.tVert a r), f w) + σ) = 0
      rw [show f (F.tVert a r) = y a from case1LiftV0_tVert F y z a r,
        case1LiftV0_nb_tVert hG F hg3]
      by_cases hy : y a = 0
      · simp [hy]
      · rw [hsuppT a hy, mul_zero]
    · change f (F.iVert u r) * (3 * (3 * f (F.iVert u r) -
        ∑ w ∈ G.neighborFinset (F.iVert u r), f w) + σ) = 0
      rw [show f (F.iVert u r) = z u from case1LiftV0_iVert F y z u r,
        case1LiftV0_nb_iVert F hg3]
      by_cases hz : z u = 0
      · simp [hz]
      · rw [hsuppI u hz, mul_zero]
  have hquad0 : 9 * (3 * (∑ v : V, f v * f v) - ∑ v : V, ∑ w ∈ G.neighborFinset v, f v * f w) +
      (3 * σ) * (3 * σ) = 0 := by
    have hs0 : ∑ v : V, f v * (3 * (3 * f v - ∑ w ∈ G.neighborFinset v, f w) + σ) = 0 :=
      Finset.sum_eq_zero fun v _ => hzero_pair v
    have hexp : ∑ v : V, f v * (3 * (3 * f v - ∑ w ∈ G.neighborFinset v, f w) + σ) =
        9 * (∑ v : V, f v * f v) - 3 * (∑ v : V, ∑ w ∈ G.neighborFinset v, f v * f w) +
          σ * (∑ v : V, f v) := by
      have hpt : ∀ v : V,
          f v * (3 * (3 * f v - ∑ w ∈ G.neighborFinset v, f w) + σ) =
            9 * (f v * f v) - 3 * (∑ w ∈ G.neighborFinset v, f v * f w) + σ * f v := fun v => by
        rw [← Finset.mul_sum]; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hsum] at hs0
    linarith
  have hlift := (conway99_mminus_psd_and_kernel_lift_int hG f).2.1
  rw [hsum] at hlift
  have hall := hlift.mp hquad0
  refine ⟨hsum, hall, fun a => ?_, fun u => ?_⟩
  · have h := hall (F.tVert a 0)
    rw [show f (F.tVert a 0) = y a from case1LiftV0_tVert F y z a 0,
      case1LiftV0_nb_tVert hG F hg3] at h
    linarith
  · have h := hall (F.iVert u 0)
    rw [show f (F.iVert u 0) = z u from case1LiftV0_iVert F y z u 0,
      case1LiftV0_nb_iVert F hg3] at h
    linarith

end Case1V0Lift

section DisjointK2AndH2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {g : G ≃g G}

/-- **Disjoint-`K₂` (`2 K₂ ⊂ H₆`) Global `M₋` Kernel Theorem:**
For **ANY** `P3Case1Frame G g` and **ANY** induced `2 K₂ = {{a, b}, {c, d}}` in `F.h6Graph hg3`,
`v = 1_{T_a ∪ T_b} - 1_{T_c ∪ T_d}` satisfies `∑ v = 0` and `M₋ v = 0` globally on all `99`
vertices (`3 v_x = (A v)_x`), forcing:
1. `F.qTI a j + F.qTI b j = F.qTI c j + F.qTI d j` for **every** `I`-orbit `j : Fin 27`;
2. `|N_{H₆}(e) ∩ {a, b}| = |N_{H₆}(e) ∩ {c, d}|` for every outside `T`-orbit `e ∉ {a, b, c, d}`. -/
theorem p3Case1_disjoint_k2_kernel (hG : IsConway99 G) (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    {a b c d : Fin 6}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hab : (F.h6Graph hg3).Adj a b) (hcd : (F.h6Graph hg3).Adj c d)
    (hnac : ¬ (F.h6Graph hg3).Adj a c) (hnad : ¬ (F.h6Graph hg3).Adj a d)
    (hnbc : ¬ (F.h6Graph hg3).Adj b c) (hnbd : ¬ (F.h6Graph hg3).Adj b d) :
    let y : Fin 6 → ℤ := fun t => if t = a ∨ t = b then 1 else if t = c ∨ t = d then -1 else 0
    let f : V → ℤ := case1LiftV0 F y (fun _ => 0)
    (∑ v : V, f v = 0) ∧
    (∀ v : V, 3 * f v = ∑ w ∈ G.neighborFinset v, f w) ∧
    (∀ j : Fin 27, F.qTI a j + F.qTI b j = F.qTI c j + F.qTI d j) ∧
    (∀ e : Fin 6, e ≠ a → e ≠ b → e ≠ c → e ≠ d →
      ((if (F.h6Graph hg3).Adj e a then 1 else 0) +
        (if (F.h6Graph hg3).Adj e b then 1 else 0) : ℕ) =
      (if (F.h6Graph hg3).Adj e c then 1 else 0) +
        (if (F.h6Graph hg3).Adj e d then 1 else 0)) := by
  intro y f
  have hab_ne : a ≠ b := hab.1
  have hcd_ne : c ≠ d := hcd.1
  have hsum4 : ∀ h : Fin 6 → ℤ,
      ∑ t : Fin 6, h t * y t = h a + h b - h c - h d := by
    intro h
    have hpt : ∀ t : Fin 6, h t * y t =
        (if t = a then h a else 0) + (if t = b then h b else 0) +
        (if t = c then -h c else 0) + (if t = d then -h d else 0) := fun t => by
      dsimp only [y]
      by_cases hta : t = a
      · subst hta; simp [hab_ne, hac, had]
      · by_cases htb : t = b
        · subst htb; simp [hta, hbc, hbd]
        · by_cases htc : t = c
          · subst htc; simp [hta, htb, hcd_ne]
          · by_cases htd : t = d
            · subst htd; simp [hta, htb, htc]
            · simp [hta, htb, htc, htd]
    simp_rw [hpt, Finset.sum_add_distrib]
    simp; ring
  have hσ : (∑ t : Fin 6, y t) + (∑ _u : Fin 27, (0 : ℤ)) = 0 := by
    have h := hsum4 (fun _ => 1)
    simp only [one_mul] at h
    simp [h]
  have hHrow : ∀ t : Fin 6,
      (∑ s : Fin 6, if (F.h6Graph hg3).Adj t s then y s else 0) =
        (if (F.h6Graph hg3).Adj t a then (1 : ℤ) else 0) +
        (if (F.h6Graph hg3).Adj t b then 1 else 0) -
        (if (F.h6Graph hg3).Adj t c then 1 else 0) -
        (if (F.h6Graph hg3).Adj t d then 1 else 0) := fun t => by
    have h := hsum4 (fun s => if (F.h6Graph hg3).Adj t s then (1 : ℤ) else 0)
    have hpt : ∀ s : Fin 6, (if (F.h6Graph hg3).Adj t s then (1 : ℤ) else 0) * y s =
        if (F.h6Graph hg3).Adj t s then y s else 0 := fun s => by split_ifs <;> ring
    simp_rw [hpt] at h
    exact h
  obtain ⟨hsum, hall, hrowT, hrowI⟩ :=
    case1_v0_mminus_kernel_lift hG F hg3 y (fun _ => 0)
      (by
        intro t hyt
        rw [hσ, hHrow t]
        simp only [mul_zero, Finset.sum_const_zero, add_zero]
        have hba : (F.h6Graph hg3).Adj b a := hab.symm
        have hdc : (F.h6Graph hg3).Adj d c := hcd.symm
        have hnca : ¬ (F.h6Graph hg3).Adj c a := fun h => hnac h.symm
        have hnda : ¬ (F.h6Graph hg3).Adj d a := fun h => hnad h.symm
        have hncb : ¬ (F.h6Graph hg3).Adj c b := fun h => hnbc h.symm
        have hndb : ¬ (F.h6Graph hg3).Adj d b := fun h => hnbd h.symm
        by_cases hta : t = a
        · subst hta; simp [y, hab, hnac, hnad]
        · by_cases htb : t = b
          · subst htb; simp [y, hba, hnbc, hnbd]
          · by_cases htc : t = c
            · subst htc; simp [y, hta, htb, hcd, hnca, hncb]
            · by_cases htd : t = d
              · subst htd; simp [y, hta, htb, hdc, hnda, hndb]
              · exfalso; exact hyt (by simp [y, hta, htb, htc, htd]))
      (fun _ hu => (hu rfl).elim)
  rw [hσ, mul_zero] at hsum hall
  simp only [add_zero] at hall
  refine ⟨hsum, fun v => by linarith [hall v], fun j => ?_, fun e hea heb hec hed => ?_⟩
  · have hj := hrowI j
    rw [hσ] at hj
    have hx := hsum4 (fun t => (F.qTI t j : ℤ))
    rw [hx] at hj
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at hj
    have hz : (F.qTI a j : ℤ) + F.qTI b j = F.qTI c j + F.qTI d j := by linarith
    exact_mod_cast hz
  · have he := hrowT e
    rw [hσ, hHrow e] at he
    have hye : y e = 0 := by simp [y, hea, heb, hec, hed]
    rw [hye] at he
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at he
    have hz :
        (((if (F.h6Graph hg3).Adj e a then 1 else 0) +
          (if (F.h6Graph hg3).Adj e b then 1 else 0) : ℕ) : ℤ) =
        (((if (F.h6Graph hg3).Adj e c then 1 else 0) +
          (if (F.h6Graph hg3).Adj e d then 1 else 0) : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      linarith
    exact_mod_cast hz

/-- **Unique Forced `wt ≥ 4` Orbit & `1 + 20 + 6 = 27` Partition for `H#2 ≅ 2 K₂ ⊔ 2 K₁`:**
Whenever `e : F.h6Graph hg3 ≃g h2Graph` (writing `v k = e.symm k`), the isolated edges
`{v 0, v 3}` and `{v 4, v 5}` satisfy `G[0, 3] = G[4, 5] = 1` and row sums `11, 12`, forcing a
**unique** `jStar : Fin 27` with `X[v 0] = X[v 3] = X[v 4] = X[v 5] = 1`, alongside exactly `20`
orbits with `X[v 0] + X[v 3] = 1` and `6` orbits with `X[v 0] + X[v 3] = 0` (with
`X[v 0, j] + X[v 3, j] = X[v 4, j] + X[v 5, j]` for every `j : Fin 27`). -/
theorem p3Case1_h2_unique_wt4_and_partition (hG : IsConway99 G) (F : P3Case1Frame G g)
    (hg3 : g ^ 3 = 1) (e : F.h6Graph hg3 ≃g h2Graph) :
    let v : Fin 6 → Fin 6 := e.symm
    (∑ j : Fin 27, F.qTI (v 0) j * F.qTI (v 3) j = 1) ∧
    (∑ j : Fin 27, F.qTI (v 4) j * F.qTI (v 5) j = 1) ∧
    (∀ k : Fin 6, ∑ j : Fin 27, F.qTI (v k) j = if k = 1 ∨ k = 2 then 12 else 11) ∧
    (∀ j : Fin 27, F.qTI (v 0) j + F.qTI (v 3) j = F.qTI (v 4) j + F.qTI (v 5) j) ∧
    (∃! jStar : Fin 27, F.qTI (v 0) jStar = 1 ∧ F.qTI (v 3) jStar = 1 ∧
      F.qTI (v 4) jStar = 1 ∧ F.qTI (v 5) jStar = 1) ∧
    ((Finset.univ : Finset (Fin 27)).filter fun j =>
      F.qTI (v 0) j + F.qTI (v 3) j = 1).card = 20 ∧
    ((Finset.univ : Finset (Fin 27)).filter fun j =>
      F.qTI (v 0) j + F.qTI (v 3) j = 0).card = 6 := by
  intro v
  have hadj_iff : ∀ i j : Fin 6, (F.h6Graph hg3).Adj (v i) (v j) ↔ h2Graph.Adj i j :=
    fun i j => e.symm.map_rel_iff
  have hv_inj : ∀ i j : Fin 6, v i = v j ↔ i = j := fun i j => e.symm.injective.eq_iff
  have hrow : ∀ k : Fin 6, ∑ j : Fin 27, F.qTI (v k) j = if k = 1 ∨ k = 2 then 12 else 11 := by
    intro k
    have hnb := case1LiftV0_nb_tVert hG F hg3 (fun _ => 1) (fun _ => 1) (v k) 0
    have hl1 : ∀ x : V, case1LiftV0 F (fun _ => 1) (fun _ => 1) x = 1 := by
      intro x
      obtain ⟨⟨c, r⟩, rfl⟩ := F.vert_bij.2 x
      rcases c with a | u
      · exact case1LiftV0_tVert F _ _ a r
      · exact case1LiftV0_iVert F _ _ u r
    simp_rw [hl1, Finset.sum_const, nsmul_eq_mul, mul_one, hG.srg.deg (F.tVert (v k) 0)] at hnb
    have hhdeg : (∑ b : Fin 6, if (F.h6Graph hg3).Adj (v k) b then (1 : ℤ) else 0) =
        if k = 1 ∨ k = 2 then 0 else 1 := by
      rw [← Fintype.sum_equiv e.symm
        (fun i => if (F.h6Graph hg3).Adj (v k) (v i) then (1 : ℤ) else 0) _ (fun _ => rfl)]
      simp_rw [hadj_iff]
      fin_cases k <;> decide
    rw [hhdeg] at hnb
    have hz : ((∑ j : Fin 27, F.qTI (v k) j : ℕ) : ℤ) =
        ((if k = 1 ∨ k = 2 then 12 else 11 : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      split_ifs at hnb ⊢ <;> norm_num at hnb ⊢ <;> linarith
    exact_mod_cast hz
  have hG_edge : ∀ i j : Fin 6, h2Graph.Adj i j →
      (∀ l : Fin 6, l ≠ j → ¬ h2Graph.Adj i l) →
      ∑ u : Fin 27, F.qTI (v i) u * F.qTI (v j) u = 1 := by
    intro i j hij hiso
    have hij_ne : i ≠ j := h2Graph.ne_of_adj hij
    have hvij_ne : v i ≠ v j := fun h => hij_ne ((hv_inj i j).mp h)
    have hvij : (F.h6Graph hg3).Adj (v i) (v j) := (hadj_iff i j).mpr hij
    have hcard_eq : ∀ s : Fin 3,
        ((G.neighborFinset (F.tVert (v i) 0) ∩ G.neighborFinset (F.tVert (v j) s)).card : ℤ) =
          if G.Adj (F.tVert (v i) 0) (F.tVert (v j) s) then 1 else 2 := fun s => by
      by_cases ha : G.Adj (F.tVert (v i) 0) (F.tVert (v j) s)
      · simp [ha, hG.srg.adj_common ha]
      · have hne : F.tVert (v i) 0 ≠ F.tVert (v j) s := fun h => hvij_ne (F.tVert_inj h).1
        simp [ha, hG.srg.nonadj_common hne ha]
    have hlhs : ∑ s : Fin 3,
        ((G.neighborFinset (F.tVert (v i) 0) ∩ G.neighborFinset (F.tVert (v j) s)).card : ℤ) = 5 := by
      simp_rw [hcard_eq]
      have hpt : ∀ s : Fin 3,
          (if G.Adj (F.tVert (v i) 0) (F.tVert (v j) s) then (1 : ℤ) else 2) =
            2 - if G.Adj (F.tVert (v i) 0) (F.tVert (v j) s) then 1 else 0 := fun s => by
        split_ifs <;> norm_num
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        mul_one, tVert_adj_tOrbit_card hG F hg3, ite_eq_right hvij_ne, ite_eq_left hvij]
      norm_num
    have hcn_sum : ∀ s : Fin 3,
        ((G.neighborFinset (F.tVert (v i) 0) ∩ G.neighborFinset (F.tVert (v j) s)).card : ℤ) =
          ∑ w : V, if G.Adj (F.tVert (v i) 0) w then
            if G.Adj (F.tVert (v j) s) w then 1 else 0 else 0 := fun s => by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one]
      have hpt : ∀ w : V,
          (if G.Adj (F.tVert (v i) 0) w then
            if G.Adj (F.tVert (v j) s) w then (1 : ℤ) else 0 else 0) =
          if w ∈ G.neighborFinset (F.tVert (v i) 0) ∩ G.neighborFinset (F.tVert (v j) s) then 1 else 0 :=
        fun w => by simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]; split_ifs <;> tauto
      simp_rw [hpt, ← Finset.sum_filter]
      congr 1; ext w; simp
    simp_rw [hcn_sum] at hlhs
    rw [Finset.sum_comm, case1_sum_univ F] at hlhs
    have hT_part :
        (∑ a : Fin 6, ∑ r : Fin 3, ∑ s : Fin 3,
          if G.Adj (F.tVert (v i) 0) (F.tVert a r) then
            if G.Adj (F.tVert (v j) s) (F.tVert a r) then (1 : ℤ) else 0 else 0) = 4 := by
      have hpt : ∀ a : Fin 6,
          (∑ r : Fin 3, ∑ s : Fin 3,
            if G.Adj (F.tVert (v i) 0) (F.tVert a r) then
              if G.Adj (F.tVert (v j) s) (F.tVert a r) then (1 : ℤ) else 0 else 0) =
          (if a = v i then 2 else 0) + (if a = v j then 2 else 0) := by
        intro a
        have hinner : ∀ r : Fin 3,
            (∑ s : Fin 3, if G.Adj (F.tVert (v j) s) (F.tVert a r) then (1 : ℤ) else 0) =
              if a = v j then 2 else if (F.h6Graph hg3).Adj a (v j) then 1 else 0 := fun r => by
          simp_rw [G.adj_comm (F.tVert (v j) _), ← Finset.sum_filter, Finset.sum_const,
            nsmul_eq_mul, mul_one, tVert_adj_tOrbit_card hG F hg3]
          split_ifs <;> norm_num
        have hswap : ∀ r : Fin 3,
            (∑ s : Fin 3,
              if G.Adj (F.tVert (v i) 0) (F.tVert a r) then
                if G.Adj (F.tVert (v j) s) (F.tVert a r) then (1 : ℤ) else 0 else 0) =
            if G.Adj (F.tVert (v i) 0) (F.tVert a r) then
              ∑ s : Fin 3, if G.Adj (F.tVert (v j) s) (F.tVert a r) then (1 : ℤ) else 0 else 0 :=
          fun r => by split_ifs <;> simp
        simp_rw [hswap, hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          tVert_adj_tOrbit_card hG F hg3]
        by_cases hai : a = v i
        · subst hai; simp [hvij_ne, hvij]
        · by_cases haj : a = v j
          · subst haj; simp [hvij_ne, hvij_ne.symm, hvij]
          · have hna : ¬ (F.h6Graph hg3).Adj (v i) a := by
              have hli : e a ≠ j := fun h => haj (by rw [← h]; exact (e.symm_apply_apply a).symm)
              have := hiso (e a) hli
              rwa [← hadj_iff, show v (e a) = a from e.symm_apply_apply a] at this
            simp [hai, Ne.symm hai, haj, hna]
      simp_rw [hpt, Finset.sum_add_distrib]
      norm_num
    have hI_part :
        (∑ u : Fin 27, ∑ r : Fin 3, ∑ s : Fin 3,
          if G.Adj (F.tVert (v i) 0) (F.iVert u r) then
            if G.Adj (F.tVert (v j) s) (F.iVert u r) then (1 : ℤ) else 0 else 0) =
        ∑ u : Fin 27, (F.qTI (v i) u : ℤ) * (F.qTI (v j) u : ℤ) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hswap : ∀ r : Fin 3,
          (∑ s : Fin 3,
            if G.Adj (F.tVert (v i) 0) (F.iVert u r) then
              if G.Adj (F.tVert (v j) s) (F.iVert u r) then (1 : ℤ) else 0 else 0) =
          if G.Adj (F.tVert (v i) 0) (F.iVert u r) then (F.qTI (v j) u : ℤ) else 0 := fun r => by
        by_cases ha : G.Adj (F.tVert (v i) 0) (F.iVert u r)
        · rw [ite_eq_left ha]
          simp_rw [ite_eq_left ha, G.adj_comm (F.tVert (v j) _), ← Finset.sum_filter,
            Finset.sum_const, nsmul_eq_mul, mul_one, iVert_adj_tOrbit_card F hg3]
        · simp [ha]
      simp_rw [hswap, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        tVert_adj_iOrbit_card F hg3]
    rw [hT_part, hI_part] at hlhs
    have hz : ((∑ u : Fin 27, F.qTI (v i) u * F.qTI (v j) u : ℕ) : ℤ) = 1 := by
      rw [Nat.cast_sum]; simp_rw [Nat.cast_mul]; linarith
    exact_mod_cast hz
  have hG03 : ∑ j : Fin 27, F.qTI (v 0) j * F.qTI (v 3) j = 1 :=
    hG_edge 0 3 (by decide) (by decide)
  have hG45 : ∑ j : Fin 27, F.qTI (v 4) j * F.qTI (v 5) j = 1 :=
    hG_edge 4 5 (by decide) (by decide)
  have hbal : ∀ j : Fin 27, F.qTI (v 0) j + F.qTI (v 3) j = F.qTI (v 4) j + F.qTI (v 5) j :=
    (p3Case1_disjoint_k2_kernel hG F hg3
      (fun h => by have := (hv_inj 0 4).mp h; simp at this)
      (fun h => by have := (hv_inj 0 5).mp h; simp at this)
      (fun h => by have := (hv_inj 3 4).mp h; simp at this)
      (fun h => by have := (hv_inj 3 5).mp h; simp at this)
      ((hadj_iff 0 3).mpr (by decide))
      ((hadj_iff 4 5).mpr (by decide))
      (fun h => by exact absurd ((hadj_iff 0 4).mp h) (by decide))
      (fun h => by exact absurd ((hadj_iff 0 5).mp h) (by decide))
      (fun h => by exact absurd ((hadj_iff 3 4).mp h) (by decide))
      (fun h => by exact absurd ((hadj_iff 3 5).mp h) (by decide))).2.2.1
  have hboth_iff : ∀ j : Fin 27,
      F.qTI (v 0) j * F.qTI (v 3) j = if F.qTI (v 0) j + F.qTI (v 3) j = 2 then 1 else 0 := fun j => by
    have h0 := qTI_le_one hG F hg3 (v 0) j
    have h3 := qTI_le_one hG F hg3 (v 3) j
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h0 with ha | ha <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with hb | hb <;>
      simp [ha, hb]
  let S2 : Finset (Fin 27) := Finset.univ.filter fun j => F.qTI (v 0) j + F.qTI (v 3) j = 2
  let S1 : Finset (Fin 27) := Finset.univ.filter fun j => F.qTI (v 0) j + F.qTI (v 3) j = 1
  let S0 : Finset (Fin 27) := Finset.univ.filter fun j => F.qTI (v 0) j + F.qTI (v 3) j = 0
  have hS2_card : S2.card = 1 := by
    simp_rw [hboth_iff, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one] at hG03
    exact hG03
  have huniq : ∃! jStar : Fin 27, F.qTI (v 0) jStar = 1 ∧ F.qTI (v 3) jStar = 1 ∧
      F.qTI (v 4) jStar = 1 ∧ F.qTI (v 5) jStar = 1 := by
    obtain ⟨jStar, hjStar⟩ := Finset.card_eq_one.mp hS2_card
    refine ⟨jStar, ?_, fun j hj => ?_⟩
    · have hm : jStar ∈ S2 := by rw [hjStar]; simp
      have h2 := (Finset.mem_filter.mp hm).2
      have hb := hbal jStar
      have := qTI_le_one hG F hg3 (v 0) jStar
      have := qTI_le_one hG F hg3 (v 3) jStar
      have := qTI_le_one hG F hg3 (v 4) jStar
      have := qTI_le_one hG F hg3 (v 5) jStar
      omega
    · have hm : j ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      rw [hjStar, Finset.mem_singleton] at hm
      exact hm
  have htot27 : S0.card + S1.card + S2.card = 27 := by
    have hpt : ∀ j : Fin 27,
        (1 : ℕ) = (if F.qTI (v 0) j + F.qTI (v 3) j = 0 then 1 else 0) +
                  (if F.qTI (v 0) j + F.qTI (v 3) j = 1 then 1 else 0) +
                  (if F.qTI (v 0) j + F.qTI (v 3) j = 2 then 1 else 0) := fun j => by
      have := qTI_le_one hG F hg3 (v 0) j
      have := qTI_le_one hG F hg3 (v 3) j
      split_ifs <;> omega
    have h := Finset.sum_congr rfl fun j (_ : j ∈ (Finset.univ : Finset (Fin 27))) => hpt j
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have htot22 : S1.card + 2 * S2.card = 22 := by
    have hpt : ∀ j : Fin 27,
        F.qTI (v 0) j + F.qTI (v 3) j =
          (if F.qTI (v 0) j + F.qTI (v 3) j = 1 then 1 else 0) +
          (if F.qTI (v 0) j + F.qTI (v 3) j = 2 then 2 else 0) := fun j => by
      have := qTI_le_one hG F hg3 (v 0) j
      have := qTI_le_one hG F hg3 (v 3) j
      split_ifs <;> omega
    have h := Finset.sum_congr rfl fun j (_ : j ∈ (Finset.univ : Finset (Fin 27))) => hpt j
    rw [Finset.sum_add_distrib, hrow 0, hrow 3] at h
    simp only [Fin.reduceEq, or_self, ↓reduceIte, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.sum_const, smul_eq_mul, mul_one] at h
    change 11 + 11 = S1.card + S2.card * 2 at h
    omega
  exact ⟨hG03, hG45, hrow, hbal, huniq, by change S1.card = 20; omega, by change S0.card = 6; omega⟩

/-- **`H#2` Second Global `M₋` Kernel `u_{j*}` (`j* = (1, 0, 0, 1, 1, 1)` Branch):**
Whenever `e : F.h6Graph hg3 ≃g h2Graph` (writing `v k = e.symm k`) and `jStar : Fin 27` has
`X[v ·, jStar] = (1, 0, 0, 1, 1, 1)`, the vector
`u_{j*} = 1_{T_{v 0} ∪ T_{v 3} ∪ T_{v 4} ∪ T_{v 5}} - 1_{T_{v 1} ∪ T_{v 2}} + 1_{I_{jStar}}`
has orbit sum `3` (`99`-vertex sum `9`), lies globally in `ker(M₋)`, and linearly fixes every
entry `j ≠ jStar` of row `Q[jStar, j]`:
`Q[jStar, j] = 1 - (X[v 0, j] + X[v 3, j] + X[v 4, j] + X[v 5, j]) + X[v 1, j] + X[v 2, j]`
`= 1 - 2 (X[v 0, j] + X[v 3, j]) + X[v 1, j] + X[v 2, j]`,
forbidding `(X[v 1], X[v 2]) = (0, 0)` on the `20` weight-`1` orbits and `(1, 1)` on the `6`
weight-`0` orbits. -/
theorem p3Case1_h2_jstar_kernel (hG : IsConway99 G) (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    (e : F.h6Graph hg3 ≃g h2Graph) {jStar : Fin 27}
    (hx0 : F.qTI (e.symm 0) jStar = 1) (hx1 : F.qTI (e.symm 1) jStar = 0)
    (hx2 : F.qTI (e.symm 2) jStar = 0) (hx3 : F.qTI (e.symm 3) jStar = 1)
    (hx4 : F.qTI (e.symm 4) jStar = 1) (hx5 : F.qTI (e.symm 5) jStar = 1) :
    let v : Fin 6 → Fin 6 := e.symm
    let y : Fin 6 → ℤ := fun a => if e a = 1 ∨ e a = 2 then -1 else 1
    let z : Fin 27 → ℤ := fun u => if u = jStar then 1 else 0
    let f : V → ℤ := case1LiftV0 F y z
    ((∑ a : Fin 6, y a) + (∑ u : Fin 27, z u) = 3) ∧
    (∑ w : V, f w = 9) ∧
    (∀ w : V, 9 * (3 * f w - ∑ x ∈ G.neighborFinset w, f x) + 9 = 0) ∧
    (∀ j : Fin 27, j ≠ jStar →
      (F.qII jStar j : ℤ) =
        1 - ((F.qTI (v 0) j : ℤ) + F.qTI (v 3) j + F.qTI (v 4) j + F.qTI (v 5) j) +
          F.qTI (v 1) j + F.qTI (v 2) j ∧
      (F.qII jStar j : ℤ) =
        1 - 2 * ((F.qTI (v 0) j : ℤ) + F.qTI (v 3) j) + F.qTI (v 1) j + F.qTI (v 2) j ∧
      F.qTI (v 0) j + F.qTI (v 3) j ≤ 1 ∧
      (F.qTI (v 0) j + F.qTI (v 3) j = 1 → ¬ (F.qTI (v 1) j = 0 ∧ F.qTI (v 2) j = 0)) ∧
      (F.qTI (v 0) j + F.qTI (v 3) j = 0 → ¬ (F.qTI (v 1) j = 1 ∧ F.qTI (v 2) j = 1))) := by
  intro v y z f
  have hadj_iff : ∀ i j : Fin 6, (F.h6Graph hg3).Adj (v i) (v j) ↔ h2Graph.Adj i j :=
    fun i j => e.symm.map_rel_iff
  have hv_inj : ∀ i j : Fin 6, v i = v j ↔ i = j := fun i j => e.symm.injective.eq_iff
  have hy_v : ∀ k : Fin 6, y (v k) = if k = 1 ∨ k = 2 then -1 else 1 := fun k => by
    simp [y, v]
  have hsum_y : ∑ a : Fin 6, y a = 2 := by
    rw [← Fintype.sum_equiv e.symm (fun k => y (v k)) y (fun _ => rfl)]
    simp_rw [hy_v]; decide
  have hsum_z : ∑ u : Fin 27, z u = 1 := by simp [z]
  have hσ : (∑ a : Fin 6, y a) + (∑ u : Fin 27, z u) = 3 := by omega
  have hbal : ∀ j : Fin 27, F.qTI (v 0) j + F.qTI (v 3) j = F.qTI (v 4) j + F.qTI (v 5) j :=
    (p3Case1_disjoint_k2_kernel hG F hg3
      (fun h => by have := (hv_inj 0 4).mp h; simp at this)
      (fun h => by have := (hv_inj 0 5).mp h; simp at this)
      (fun h => by have := (hv_inj 3 4).mp h; simp at this)
      (fun h => by have := (hv_inj 3 5).mp h; simp at this)
      ((hadj_iff 0 3).mpr (by decide))
      ((hadj_iff 4 5).mpr (by decide))
      (fun h => by exact absurd ((hadj_iff 0 4).mp h) (by decide))
      (fun h => by exact absurd ((hadj_iff 0 5).mp h) (by decide))
      (fun h => by exact absurd ((hadj_iff 3 4).mp h) (by decide))
      (fun h => by exact absurd ((hadj_iff 3 5).mp h) (by decide))).2.2.1
  have hdot_y : ∀ h : Fin 6 → ℤ,
      ∑ a : Fin 6, h a * y a =
        h (v 0) + h (v 3) + h (v 4) + h (v 5) - h (v 1) - h (v 2) := fun h => by
    rw [← Fintype.sum_equiv e.symm (fun k => h (v k) * y (v k)) _ (fun _ => rfl)]
    simp_rw [hy_v, Fin.sum_univ_six]
    norm_num; ring
  have hdot_z : ∀ h : Fin 27 → ℤ, ∑ u : Fin 27, h u * z u = h jStar := fun h => by
    simp [z]
  obtain ⟨hsum, hall, _, hrowI⟩ := case1_v0_mminus_kernel_lift hG F hg3 y z
    (by
      intro a _
      rw [hσ, hdot_z (fun u => (F.qTI a u : ℤ))]
      have ha_eq : a = v (e a) := (e.symm_apply_apply a).symm
      have hh : (∑ b : Fin 6, if (F.h6Graph hg3).Adj a b then y b else 0) =
          ∑ k : Fin 6, if h2Graph.Adj (e a) k then (if k = 1 ∨ k = 2 then (-1 : ℤ) else 1) else 0 := by
        rw [← Fintype.sum_equiv e.symm
          (fun k => if (F.h6Graph hg3).Adj a (v k) then y (v k) else 0) _ (fun _ => rfl)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hy_v]
        exact if_congr (by rw [← hadj_iff, ← ha_eq]) rfl rfl
      have hsum_k : ∀ k : Fin 6,
          (∑ l : Fin 6, if h2Graph.Adj k l then (if l = 1 ∨ l = 2 then (-1 : ℤ) else 1) else 0) =
            if k = 1 ∨ k = 2 then 0 else 1 := by decide
      rw [hh, hsum_k]
      generalize hk : e a = k
      rw [hk] at ha_eq
      have hyk : y a = if k = 1 ∨ k = 2 then -1 else 1 := by rw [ha_eq, hy_v]
      rw [hyk, ha_eq]
      have hxj : F.qTI (v k) jStar = if k = 1 ∨ k = 2 then 0 else 1 := by
        fin_cases k
        · exact hx0
        · exact hx1
        · exact hx2
        · exact hx3
        · exact hx4
        · exact hx5
      rw [hxj]
      split_ifs <;> norm_num)
    (by
      intro u huz
      have huj : u = jStar := by
        by_contra h; exact huz (by simp [z, h])
      rcases huj with rfl
      rw [hσ, hdot_y (fun a => (F.qTI a u : ℤ)), hdot_z (fun w => (F.qII u w : ℤ)),
        qII_self F hg3 u]
      simp [z, v, hx0, hx1, hx2, hx3, hx4, hx5])
  rw [hσ] at hsum hall
  norm_num at hsum hall
  refine ⟨hσ, hsum, hall, fun j hjj => ?_⟩
  have hj := hrowI j
  rw [hσ, hdot_y (fun a => (F.qTI a j : ℤ)), hdot_z (fun u => (F.qII j u : ℤ)),
    show z j = 0 by simp [z, hjj], qII_symm F hg3 j jStar] at hj
  have heq1 : (F.qII jStar j : ℤ) =
      1 - ((F.qTI (v 0) j : ℤ) + F.qTI (v 3) j + F.qTI (v 4) j + F.qTI (v 5) j) +
        F.qTI (v 1) j + F.qTI (v 2) j := by linarith
  have hbz : (F.qTI (v 0) j : ℤ) + F.qTI (v 3) j = F.qTI (v 4) j + F.qTI (v 5) j := by
    exact_mod_cast hbal j
  have heq2 : (F.qII jStar j : ℤ) =
      1 - 2 * ((F.qTI (v 0) j : ℤ) + F.qTI (v 3) j) + F.qTI (v 1) j + F.qTI (v 2) j := by
    linarith
  have hq_le2 : F.qII jStar j ≤ 2 := by
    rw [qII_eq_filter]; exact F.iVert_adj_card_le_two hG hg3 jStar j
  have h1_le := qTI_le_one hG F hg3 (v 1) j
  have h2_le := qTI_le_one hG F hg3 (v 2) j
  exact ⟨heq1, heq2, by omega, fun h1 ⟨a1, a2⟩ => by omega, fun h0 ⟨a1, a2⟩ => by omega⟩

end DisjointK2AndH2

end Graphs.Conway99
