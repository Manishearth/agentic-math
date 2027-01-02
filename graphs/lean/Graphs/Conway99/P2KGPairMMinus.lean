import Graphs.Conway99.P2V0Kernel50
import Graphs.Conway99.P2IndexSharingZeroCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway-99 `p = 2` `KG(7, 2)` `q₂`-Pair `M_-` Cuts, Matching Kernel & Schur Identity (`V5-11` Part 2)

Formalizes `#1551` Mission A2 in pure integer arithmetic (**zero floating point, zero `ℝ`, zero
`√2`, zero `native_decide`, zero `sorry`, zero extra axioms, zero edits to existing proofs**),
unconditionally on **EVERY** involution frame `F : InvolutionFrame G t` (no `G_{L₂(3)} = ∅` or
`n₁ = 0` hypothesis required):

1. **Universal `K_{2,2}` Ban (`p2_universal_k22_ban`):**
   For **ANY** two disjoint `q₂`-pairs `P₁ = (u₁, v₁)` and `P₂ = (u₂, v₂)` (`|∩| ∈ {0, 1, 2}`),
   the pure orbit indicator `w = [0⁸; 1, 1, 1, 1]` yields the exact identity
   `wᵀ M_- w = 136 - 36 · ∑ Q(P₁, P₂) ≥ 0` (`-8` at `∑ Q = 4`, `spec_id = 0`: `-88`), forcing
   **`∑ Q(P₁, P₂) ≤ 3`** universally (no `K_{2,2}` of `Q = 1` edges between any two `q₂`-pairs).

2. **Same-`4`-Set `KG` `2`-Pair Matching Theorem & `∑ Q = 2` Global Kernel
   (`p2_kg_same4_matching_and_kernel`):**
   For **ANY** `4`-element `T ⊆ Fin 7` and **ANY** two disjoint `KG(7, 2)` `q₂`-pairs
   `P₁ = (u₁, v₁)`, `P₂ = (u₂, v₂)` each partitioning `T` (covering BOTH `KG`-twin `(S01, S23) +
   (O01, O23)` and cross-match `(S01, S23) + (S02, S13)` for all `S/O` signs):
   - The integer witness `w = [4, 2·1_T; 3, 2, 2, 2]` yields
     `wᵀ M_- w = 418 - 216 (Q(u₁, u₂) + Q(u₁, v₂)) - 144 (Q(v₁, u₂) + Q(v₁, v₂)) ≥ 0`
     (`-14` at cherry `Q(u₁, u₂) + Q(u₁, v₂) ≥ 2`, `spec_id = 0`: `-154`), killing every cherry
     at all `4` orbits (`Q(u₁, u₂) + Q(u₁, v₂) ≤ 1`, etc. — **`9 / 16` patterns dead**, forcing
     `Q|_{P₁ × P₂}` to be a **matching**);
   - The kernel vector `y = [2, 1_T; 1, 1, 1, 1]` (`∑ y = 18`) yields
     `yᵀ M_- y = 72 - 36 · ∑ Q(P₁, P₂) ≥ 0`, forcing **`∑ Q(P₁, P₂) ≤ 2`**, and at **`∑ Q = 2`**
     placing `y ∈ ker(M_-)` globally on all `50` coordinates, forcing
     **`∑_{x ∈ P₁ ∪ P₂} Q(w, x) = 2 - |pair(w) ∩ T|`** on all `38` outside orbits `w ∉ P₁ ∪ P₂`
     (including `Q = s = o = 0` on all `8` other `T`-orbits = `64` zero literals!).

3. **Exact `q₂`-Pair `M_-` Schur Identity (`p2_q2_pairs_mminus_schur_identity`):**
   For **ANY** `k : ℕ`, **ANY** `k` pairwise-disjoint `q₂`-pairs `(u_i, v_i)` (`|∩| ∈ {0, 1, 2}`),
   and **ANY** zero-sum weight vector `y : Fin k → ℤ` (`∑ y_i = 0`), setting
   `C_{a, i} = 1_{a ∈ u_i} + 1_{a ∈ v_i}`, `Q_P(i, j) = ∑ Q(P_i, P_j)` (`i ≠ j`), and
   `z = (0; C y; 2 y₁, 2 y₁, …, 2 y_k, 2 y_k)` (`∑ z = 0`) yields the exact identity
   **`zᵀ M_- z = 36 (4 ‖y‖² - ‖C y‖² - 2 yᵀ Q_P y) ≥ 0`**
   with exact global kernel-lift (`4 ‖y‖² - ‖C y‖² - 2 yᵀ Q_P y = 0 ↔ ∀ x : Fin 50, M_- z x = 0`),
   plus the immediate `4`-pair `KG` corollary (`2` pairs on `{a₀,a₁,a₂,a₃}` + `2` pairs on
   `{a₀,a₄,a₅,a₆}`): **`2 + Q(P₁, P₂) + Q(P₃, P₄) ≤ Q(P₁ ∪ P₂, P₃ ∪ P₄)`**.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section P2KGPairMMinusDefs

/-- Pure-integer `50`-coordinate `V_+` indicator `[0⁸; 1, 1, 1, 1]` for the universal `K_{2,2}` ban. -/
def k22Vec50 (u₁ v₁ u₂ v₂ : Fin 42) (x : Fin 50) : ℤ :=
  match p2IdxEquiv.symm x with
  | Sum.inl () => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr w) =>
      (if w = u₁ then 1 else 0) + (if w = v₁ then 1 else 0) +
      (if w = u₂ then 1 else 0) + (if w = v₂ then 1 else 0)

/-- Pure-integer `50`-coordinate `V_+` cherry-killing witness `[4, 2·1_T; 3, 2, 2, 2]` on `T`. -/
def kgSame4CherryVec50 (T : Finset (Fin 7)) (u₁ v₁ u₂ v₂ : Fin 42) (x : Fin 50) : ℤ :=
  match p2IdxEquiv.symm x with
  | Sum.inl () => 4
  | Sum.inr (Sum.inl p) => if p ∈ T then 2 else 0
  | Sum.inr (Sum.inr w) =>
      (if w = u₁ then 3 else 0) + (if w = v₁ then 2 else 0) +
      (if w = u₂ then 2 else 0) + (if w = v₂ then 2 else 0)

/-- Pure-integer `50`-coordinate `V_+` kernel vector `[2, 1_T; 1, 1, 1, 1]` (`∑ = 18`) on `T`. -/
def kgSame4KernelVec50 (T : Finset (Fin 7)) (u₁ v₁ u₂ v₂ : Fin 42) (x : Fin 50) : ℤ :=
  match p2IdxEquiv.symm x with
  | Sum.inl () => 2
  | Sum.inr (Sum.inl p) => if p ∈ T then 1 else 0
  | Sum.inr (Sum.inr w) =>
      (if w = u₁ then 1 else 0) + (if w = v₁ then 1 else 0) +
      (if w = u₂ then 1 else 0) + (if w = v₂ then 1 else 0)

/-- Incidence matrix `C_{a, i} = 1_{a ∈ pair(u_i)} + 1_{a ∈ pair(v_i)} ∈ {0, 1, 2}` for `k` pairs. -/
def pairTouchMat {k : ℕ} (u v : Fin k → Fin 42) (a : Fin 7) (i : Fin k) : ℤ :=
  (if orbitTouch a (u i) then 1 else 0) + (if orbitTouch a (v i) then 1 else 0)

/-- Pure-integer `50`-coordinate `V_+` Schur vector `z = (0; C y; 2 y₁, 2 y₁, …, 2 y_k, 2 y_k)`. -/
def q2PairSchurVec50 {k : ℕ} (u v : Fin k → Fin 42) (y : Fin k → ℤ) (x : Fin 50) : ℤ :=
  match p2IdxEquiv.symm x with
  | Sum.inl () => 0
  | Sum.inr (Sum.inl a) => ∑ i : Fin k, pairTouchMat u v a i * y i
  | Sum.inr (Sum.inr w) =>
      ∑ i : Fin k, ((if w = u i then 2 * y i else 0) + (if w = v i then 2 * y i else 0))

section FrameDefs

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

/-- Cross-`Q` matrix `Q_P(i, j)` between pair `i` and pair `j` (`0` on the diagonal `i = j`). -/
noncomputable def pairCrossQ (F : InvolutionFrame G t) {k : ℕ} (u v : Fin k → Fin 42)
    (i j : Fin k) : ℤ :=
  if i = j then 0
  else orbitQ F (u i) (u j) + orbitQ F (u i) (v j) +
       orbitQ F (v i) (u j) + orbitQ F (v i) (v j)

end FrameDefs

/-! ### Section 1: Internal `Fin 50` & `V_+` Evaluation Helpers -/

private lemma kg_sum_fin50 (g : Fin 50 → ℤ) :
    ∑ x : Fin 50, g x =
      g 0 + (∑ p : Fin 7, g ⟨p.val + 1, by omega⟩) +
        (∑ u : Fin 42, g ⟨u.val + 8, by omega⟩) := by
  rw [← Fintype.sum_equiv p2IdxEquiv (fun c => g (p2IdxEquiv c)) g (fun _ => rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, add_assoc]
  rfl

private lemma kg_sum_orbitTouch_eq_two (u : Fin 42) :
    ∑ a : Fin 7, (if orbitTouch a u then (1 : ℤ) else 0) = 2 := by
  revert u; decide

private lemma kg_pair_inter_card_int (T : Finset (Fin 7)) (w : Fin 42) :
    ((({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ T).card : ℤ) =
      (if orbitI w ∈ T then 1 else 0) + (if orbitJ w ∈ T then 1 else 0) := by
  rw [Finset.card_eq_sum_ones]
  have hflt : ∑ _p ∈ ({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ T, (1 : ℕ) =
      ∑ p ∈ ({orbitI w, orbitJ w} : Finset (Fin 7)), if p ∈ T then 1 else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext p; simp [and_comm]) fun _ _ => rfl
  rw [hflt, Finset.sum_pair (orbitI_ne_orbitJ w)]
  by_cases h1 : orbitI w ∈ T <;> by_cases h2 : orbitJ w ∈ T <;> simp [h1, h2]

private lemma kg_pair_disjoint_of_union_card4 {T : Finset (Fin 7)} (hT : T.card = 4)
    {u v : Fin 42}
    (hun : ({orbitI u, orbitJ u} : Finset (Fin 7)) ∪ {orbitI v, orbitJ v} = T) :
    Disjoint ({orbitI u, orbitJ u} : Finset (Fin 7)) {orbitI v, orbitJ v} := by
  have hu2 : ({orbitI u, orbitJ u} : Finset (Fin 7)).card = 2 :=
    Finset.card_pair (orbitI_ne_orbitJ u)
  have hv2 : ({orbitI v, orbitJ v} : Finset (Fin 7)).card = 2 :=
    Finset.card_pair (orbitI_ne_orbitJ v)
  have h := Finset.card_union_add_card_inter ({orbitI u, orbitJ u} : Finset (Fin 7))
    {orbitI v, orbitJ v}
  rw [hun, hT, hu2, hv2] at h
  exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))

private lemma kg_touch_sum_pair_eq_ind {T : Finset (Fin 7)} (hT : T.card = 4)
    {u v : Fin 42}
    (hun : ({orbitI u, orbitJ u} : Finset (Fin 7)) ∪ {orbitI v, orbitJ v} = T) (p : Fin 7) :
    (if orbitTouch p u then (1 : ℤ) else 0) + (if orbitTouch p v then (1 : ℤ) else 0) =
      if p ∈ T then 1 else 0 := by
  have hdisj := kg_pair_disjoint_of_union_card4 hT hun
  have hmem_u : orbitTouch p u = true ↔ p ∈ ({orbitI u, orbitJ u} : Finset (Fin 7)) := by
    rw [orbitTouch_iff]; simp [eq_comm]
  have hmem_v : orbitTouch p v = true ↔ p ∈ ({orbitI v, orbitJ v} : Finset (Fin 7)) := by
    rw [orbitTouch_iff]; simp [eq_comm]
  by_cases hu : p ∈ ({orbitI u, orbitJ u} : Finset (Fin 7))
  · have hv : p ∉ ({orbitI v, orbitJ v} : Finset (Fin 7)) := Finset.disjoint_left.mp hdisj hu
    have hpT : p ∈ T := hun ▸ Finset.mem_union_left _ hu
    have htu : orbitTouch p u = true := hmem_u.mpr hu
    have htv : ¬ orbitTouch p v = true := fun h => hv (hmem_v.mp h)
    rw [ite_eq_left htu, ite_eq_right htv, ite_eq_left hpT]; norm_num
  · by_cases hv : p ∈ ({orbitI v, orbitJ v} : Finset (Fin 7))
    · have hpT : p ∈ T := hun ▸ Finset.mem_union_right _ hv
      have htu : ¬ orbitTouch p u = true := fun h => hu (hmem_u.mp h)
      have htv : orbitTouch p v = true := hmem_v.mpr hv
      rw [ite_eq_right htu, ite_eq_left htv, ite_eq_left hpT]; norm_num
    · have hpT : p ∉ T := by rw [← hun, Finset.mem_union]; tauto
      have htu : ¬ orbitTouch p u = true := fun h => hu (hmem_u.mp h)
      have htv : ¬ orbitTouch p v = true := fun h => hv (hmem_v.mp h)
      rw [ite_eq_right htu, ite_eq_right htv, ite_eq_right hpT]; norm_num

private lemma kg_card4_ne {u₁ v₁ u₂ v₂ : Fin 42}
    (h : ({u₁, v₁, u₂, v₂} : Finset (Fin 42)).card = 4) :
    u₁ ≠ v₁ ∧ u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧ u₂ ≠ v₂ := by
  have h1 : u₁ ∉ ({v₁, u₂, v₂} : Finset (Fin 42)) ∧ ({v₁, u₂, v₂} : Finset (Fin 42)).card = 3 := by
    by_cases hm : u₁ ∈ ({v₁, u₂, v₂} : Finset (Fin 42))
    · rw [Finset.insert_eq_of_mem hm] at h
      have hle : ({v₁, u₂, v₂} : Finset (Fin 42)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
      omega
    · rw [Finset.card_insert_of_notMem hm] at h; exact ⟨hm, by omega⟩
  have h2 : v₁ ∉ ({u₂, v₂} : Finset (Fin 42)) ∧ ({u₂, v₂} : Finset (Fin 42)).card = 2 := by
    by_cases hm : v₁ ∈ ({u₂, v₂} : Finset (Fin 42))
    · rw [Finset.insert_eq_of_mem hm] at h1
      have hle : ({u₂, v₂} : Finset (Fin 42)).card ≤ 2 := Finset.card_le_two
      omega
    · rw [Finset.card_insert_of_notMem hm] at h1; exact ⟨hm, by omega⟩
  have h3 : u₂ ≠ v₂ := fun heq => by subst heq; simp at h2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
  exact ⟨h1.1.1, h1.1.2.1, h1.1.2.2, h2.1.1, h2.1.2, h3⟩

section FrameKGPairHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

private lemma kg_vPlusAdjMul_0 (F : InvolutionFrame G t) (y : Fin 50 → ℤ) :
    F.vPlusAdjMul y 0 = 2 * ∑ p : Fin 7, y ⟨p.val + 1, by omega⟩ := by
  rw [InvolutionFrame.vPlusAdjMul, kg_sum_fin50, Finset.mul_sum]
  have hs0 : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  have h0 : F.vPlusAdj 0 0 * y 0 = 0 := by simp [InvolutionFrame.vPlusAdj, hs0]
  have h1 : ∀ p : Fin 7, F.vPlusAdj 0 ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ =
      2 * y ⟨p.val + 1, by omega⟩ := fun p => by
    have hsp : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
    simp [InvolutionFrame.vPlusAdj, hs0, hsp]
  have h2 : ∑ u : Fin 42, F.vPlusAdj 0 ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun u _ => by
      have hsu : p2IdxEquiv.symm ⟨u.val + 8, by omega⟩ = Sum.inr (Sum.inr u) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr u))
      simp [InvolutionFrame.vPlusAdj, hs0, hsu]
  rw [h0, zero_add, h2, add_zero]
  exact Finset.sum_congr rfl fun p _ => h1 p

private lemma kg_vPlusAdjMul_edge (F : InvolutionFrame G t) (y : Fin 50 → ℤ) (p : Fin 7) :
    F.vPlusAdjMul y ⟨p.val + 1, by omega⟩ =
      2 * (y 0 + y ⟨p.val + 1, by omega⟩ +
        ∑ u : Fin 42, if orbitTouch p u then y ⟨u.val + 8, by omega⟩ else 0) := by
  rw [InvolutionFrame.vPlusAdjMul, kg_sum_fin50]
  have hs0 : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  have hsp : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
  have h0 : F.vPlusAdj ⟨p.val + 1, by omega⟩ 0 * y 0 = 2 * y 0 := by
    simp [InvolutionFrame.vPlusAdj, hsp, hs0]
  have h1 : ∑ q : Fin 7, F.vPlusAdj ⟨p.val + 1, by omega⟩ ⟨q.val + 1, by omega⟩ *
        y ⟨q.val + 1, by omega⟩ = 2 * y ⟨p.val + 1, by omega⟩ := by
    rw [Finset.sum_eq_single p]
    · simp [InvolutionFrame.vPlusAdj, hsp]
    · intro q _ hqp
      have hsq : p2IdxEquiv.symm ⟨q.val + 1, by omega⟩ = Sum.inr (Sum.inl q) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl q))
      simp [InvolutionFrame.vPlusAdj, hsp, hsq, hqp.symm]
    · intro hp; exact (hp (Finset.mem_univ _)).elim
  have h2 : ∑ u : Fin 42, F.vPlusAdj ⟨p.val + 1, by omega⟩ ⟨u.val + 8, by omega⟩ *
        y ⟨u.val + 8, by omega⟩ =
      2 * ∑ u : Fin 42, if orbitTouch p u then y ⟨u.val + 8, by omega⟩ else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsu : p2IdxEquiv.symm ⟨u.val + 8, by omega⟩ = Sum.inr (Sum.inr u) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr u))
    simp only [InvolutionFrame.vPlusAdj, hsp, hsu]
    split_ifs <;> ring
  rw [h0, h1, h2]; ring

private lemma kg_vPlusAdjMul_orb (F : InvolutionFrame G t) (y : Fin 50 → ℤ) (w : Fin 42) :
    F.vPlusAdjMul y ⟨w.val + 8, by omega⟩ =
      2 * (y ⟨(orbitI w).val + 1, by omega⟩ + y ⟨(orbitJ w).val + 1, by omega⟩ +
        ∑ u : Fin 42, orbitQ F w u * y ⟨u.val + 8, by omega⟩) := by
  rw [InvolutionFrame.vPlusAdjMul, kg_sum_fin50]
  have hs0 : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  have hsw : p2IdxEquiv.symm ⟨w.val + 8, by omega⟩ = Sum.inr (Sum.inr w) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr w))
  have h0 : F.vPlusAdj ⟨w.val + 8, by omega⟩ 0 * y 0 = 0 := by
    simp [InvolutionFrame.vPlusAdj, hsw, hs0]
  have h1 : ∑ p : Fin 7, F.vPlusAdj ⟨w.val + 8, by omega⟩ ⟨p.val + 1, by omega⟩ *
        y ⟨p.val + 1, by omega⟩ =
      2 * (y ⟨(orbitI w).val + 1, by omega⟩ + y ⟨(orbitJ w).val + 1, by omega⟩) := by
    have hpt : ∀ p : Fin 7, F.vPlusAdj ⟨w.val + 8, by omega⟩ ⟨p.val + 1, by omega⟩ *
        y ⟨p.val + 1, by omega⟩ =
        if p = orbitI w ∨ p = orbitJ w then 2 * y ⟨p.val + 1, by omega⟩ else 0 := fun p => by
      have hsp : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
      simp only [InvolutionFrame.vPlusAdj, hsw, hsp]
      have ht : orbitTouch p w = true ↔ p = orbitI w ∨ p = orbitJ w := by
        rw [orbitTouch_iff, eq_comm (a := orbitI w), eq_comm (a := orbitJ w)]
      by_cases hp : p = orbitI w ∨ p = orbitJ w
      · rw [ite_eq_left (ht.mpr hp), ite_eq_left hp]
      · have hnf : ¬ orbitTouch p w = true := fun h => hp (ht.mp h)
        rw [ite_eq_right hnf, ite_eq_right hp, zero_mul]
    simp_rw [hpt, ← Finset.sum_filter]
    have hflt : (Finset.univ : Finset (Fin 7)).filter (fun p => p = orbitI w ∨ p = orbitJ w) =
        {orbitI w, orbitJ w} := by ext p; simp
    rw [hflt, Finset.sum_pair (orbitI_ne_orbitJ w)]; ring
  have h2 : ∑ u : Fin 42, F.vPlusAdj ⟨w.val + 8, by omega⟩ ⟨u.val + 8, by omega⟩ *
        y ⟨u.val + 8, by omega⟩ =
      2 * ∑ u : Fin 42, orbitQ F w u * y ⟨u.val + 8, by omega⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsu : p2IdxEquiv.symm ⟨u.val + 8, by omega⟩ = Sum.inr (Sum.inr u) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr u))
    simp only [InvolutionFrame.vPlusAdj, hsw, hsu]; ring
  rw [h0, zero_add, h1, h2]; ring

/-- General helper for summing `f w * c_w` when `c_w` is supported on `4` distinct orbits. -/
private lemma kg_sum_four_orbs {u₁ v₁ u₂ v₂ : Fin 42} (a₁ b₁ a₂ b₂ : ℤ) (f : Fin 42 → ℤ) :
    ∑ w : Fin 42,
      f w * ((if w = u₁ then a₁ else 0) + (if w = v₁ then b₁ else 0) +
             (if w = u₂ then a₂ else 0) + (if w = v₂ then b₂ else 0)) =
      a₁ * f u₁ + b₁ * f v₁ + a₂ * f u₂ + b₂ * f v₂ := by
  have hterm : ∀ (w x : Fin 42) (c : ℤ),
      f w * (if w = x then c else 0) = if w = x then c * f x else 0 := fun w x c => by
    by_cases h : w = x
    · subst h; simp [mul_comm]
    · simp [h]
  have hsplit : ∀ w : Fin 42,
      f w * ((if w = u₁ then a₁ else 0) + (if w = v₁ then b₁ else 0) +
             (if w = u₂ then a₂ else 0) + (if w = v₂ then b₂ else 0)) =
      (if w = u₁ then a₁ * f u₁ else 0) + (if w = v₁ then b₁ * f v₁ else 0) +
      (if w = u₂ then a₂ * f u₂ else 0) + (if w = v₂ then b₂ * f v₂ else 0) := fun w => by
    simp only [mul_add, hterm]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ### Section 2: Headline Public Theorems -/

/-- **Theorem 1 (`p2_universal_k22_ban` — Universal `K_{2,2}` Ban for ANY Two Disjoint `q₂`-Pairs):**
On **ANY** `InvolutionFrame G t`, for **ANY** two disjoint `q₂`-pairs `P₁ = (u₁, v₁)` and
`P₂ = (u₂, v₂)` (`{u₁, v₁, u₂, v₂}.card = 4`, covering all `|∩| ∈ {0, 1, 2}`), let
`w := k22Vec50 u₁ v₁ u₂ v₂` (`[0⁸; 1, 1, 1, 1]`). Then:
1. `F.vPlusMMinusQuad w = 136 - 36 * (orbitQ F u₁ u₂ + orbitQ F u₁ v₂ + orbitQ F v₁ u₂ + orbitQ F v₁ v₂)`
   (`-8` at `∑ Q = 4`; `vPlusMMinus99Quad w = 11 * (136 - 36 * ∑ Q)`, `-88` at `∑ Q = 4`);
2. **`orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ ≤ 3`**;
3. **`¬ (orbitQNat F u₁ u₂ = 1 ∧ orbitQNat F u₁ v₂ = 1 ∧ orbitQNat F v₁ u₂ = 1 ∧ orbitQNat F v₁ v₂ = 1)`**. -/
theorem p2_universal_k22_ban (F : InvolutionFrame G t) {u₁ v₁ u₂ v₂ : Fin 42}
    (h4 : ({u₁, v₁, u₂, v₂} : Finset (Fin 42)).card = 4)
    (hq₁ : IsOrbitQ2 F u₁ v₁) (hq₂ : IsOrbitQ2 F u₂ v₂) :
    let w := k22Vec50 u₁ v₁ u₂ v₂
    F.vPlusMMinusQuad w =
      136 - 36 * (orbitQ F u₁ u₂ + orbitQ F u₁ v₂ + orbitQ F v₁ u₂ + orbitQ F v₁ v₂) ∧
    F.vPlusMMinus99Quad w =
      11 * (136 - 36 * (orbitQ F u₁ u₂ + orbitQ F u₁ v₂ + orbitQ F v₁ u₂ + orbitQ F v₁ v₂)) ∧
    orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ ≤ 3 ∧
    ¬ (orbitQNat F u₁ u₂ = 1 ∧ orbitQNat F u₁ v₂ = 1 ∧
       orbitQNat F v₁ u₂ = 1 ∧ orbitQNat F v₁ v₂ = 1) := by
  have ⟨h12, h13, h14, h23, h24, h34⟩ := kg_card4_ne h4
  have hQ1 : orbitQ F u₁ v₁ = 2 := by
    rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₁ v₁).mp hq₁]; norm_num
  have hQ2 : orbitQ F u₂ v₂ = 2 := by
    rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₂ v₂).mp hq₂]; norm_num
  let w := k22Vec50 u₁ v₁ u₂ v₂
  have hw0 : w 0 = 0 := by
    have hs : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
    simp [w, k22Vec50, hs]
  have hw_e : ∀ p : Fin 7, w ⟨p.val + 1, by omega⟩ = 0 := fun p => by
    have hs : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
    simp [w, k22Vec50, hs]
  have hw_o : ∀ x : Fin 42, w ⟨x.val + 8, by omega⟩ =
      (if x = u₁ then 1 else 0) + (if x = v₁ then 1 else 0) +
      (if x = u₂ then 1 else 0) + (if x = v₂ then 1 else 0) := fun x => by
    have hs : p2IdxEquiv.symm ⟨x.val + 8, by omega⟩ = Sum.inr (Sum.inr x) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr x))
    simp [w, k22Vec50, hs]
  have hlin : p2LinearSum w = 8 := by
    rw [p2LinearSum, kg_sum_fin50, hw0, mul_zero, zero_add]
    have h1 : ∑ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ * w ⟨p.val + 1, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun p _ => by rw [hw_e p, mul_zero]
    have h2 : ∑ x : Fin 42, p2Weight ⟨x.val + 8, by omega⟩ * w ⟨x.val + 8, by omega⟩ = 8 := by
      have hrew : ∀ x : Fin 42, p2Weight ⟨x.val + 8, by omega⟩ * w ⟨x.val + 8, by omega⟩ =
          (2 : ℤ) * ((if x = u₁ then 1 else 0) + (if x = v₁ then 1 else 0) +
            (if x = u₂ then 1 else 0) + (if x = v₂ then 1 else 0)) := fun x => by
        rw [hw_o x]; simp [p2Weight]
      simp_rw [hrew]; rw [kg_sum_four_orbs 1 1 1 1 (fun _ => (2 : ℤ))]; norm_num
    rw [h1, zero_add, h2]
  have hgram : p2GramQuad w = 8 := by
    rw [p2GramQuad, kg_sum_fin50, hw0, mul_zero, mul_zero, zero_add]
    have h1 : ∑ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ *
        (w ⟨p.val + 1, by omega⟩ * w ⟨p.val + 1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun p _ => by rw [hw_e p]; ring
    have h2 : ∑ x : Fin 42, p2Weight ⟨x.val + 8, by omega⟩ *
        (w ⟨x.val + 8, by omega⟩ * w ⟨x.val + 8, by omega⟩) = 8 := by
      have hrew : ∀ x : Fin 42, p2Weight ⟨x.val + 8, by omega⟩ *
          (w ⟨x.val + 8, by omega⟩ * w ⟨x.val + 8, by omega⟩) =
          (2 * w ⟨x.val + 8, by omega⟩) * ((if x = u₁ then 1 else 0) + (if x = v₁ then 1 else 0) +
            (if x = u₂ then 1 else 0) + (if x = v₂ then 1 else 0)) := fun x => by
        have hne : x.val + 8 ≠ 0 := by omega
        simp only [p2Weight, hne, ↓reduceIte]; rw [← hw_o x]; ring
      simp_rw [hrew, kg_sum_four_orbs 1 1 1 1 (fun x => 2 * w ⟨x.val + 8, by omega⟩)]
      simp only [hw_o, h12, h13, h14, h23, h24, h34, h12.symm, h13.symm, h14.symm,
        h23.symm, h24.symm, h34.symm, ↓reduceIte]; norm_num
    rw [h1, zero_add, h2]
  have ha_o : ∀ x : Fin 42, F.vPlusAdjMul w ⟨x.val + 8, by omega⟩ =
      2 * (orbitQ F x u₁ + orbitQ F x v₁ + orbitQ F x u₂ + orbitQ F x v₂) := fun x => by
    rw [kg_vPlusAdjMul_orb, hw_e, hw_e, zero_add, zero_add]
    simp_rw [hw_o, kg_sum_four_orbs 1 1 1 1 (fun y => orbitQ F x y)]
    ring
  have hquad : F.vPlusAdjQuad w =
      16 + 4 * (orbitQ F u₁ u₂ + orbitQ F u₁ v₂ + orbitQ F v₁ u₂ + orbitQ F v₁ v₂) := by
    rw [InvolutionFrame.vPlusAdjQuad, kg_sum_fin50, hw0, zero_mul, zero_add]
    have h1 : ∑ p : Fin 7, w ⟨p.val + 1, by omega⟩ * F.vPlusAdjMul w ⟨p.val + 1, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun p _ => by rw [hw_e p, zero_mul]
    have h2 : ∑ x : Fin 42, w ⟨x.val + 8, by omega⟩ * F.vPlusAdjMul w ⟨x.val + 8, by omega⟩ =
        16 + 4 * (orbitQ F u₁ u₂ + orbitQ F u₁ v₂ + orbitQ F v₁ u₂ + orbitQ F v₁ v₂) := by
      have hcomm : ∀ x : Fin 42, w ⟨x.val + 8, by omega⟩ * F.vPlusAdjMul w ⟨x.val + 8, by omega⟩ =
          F.vPlusAdjMul w ⟨x.val + 8, by omega⟩ *
            ((if x = u₁ then 1 else 0) + (if x = v₁ then 1 else 0) +
             (if x = u₂ then 1 else 0) + (if x = v₂ then 1 else 0)) := fun x => by
        rw [← hw_o x, mul_comm]
      simp_rw [hcomm, kg_sum_four_orbs 1 1 1 1 (fun x => F.vPlusAdjMul w ⟨x.val + 8, by omega⟩),
        ha_o, orbitQ_self_eq_zero, hQ1, hQ2,
        orbitQ_symm F v₁ u₁, hQ1, orbitQ_symm F v₂ u₂, hQ2,
        orbitQ_symm F u₂ u₁, orbitQ_symm F u₂ v₁, orbitQ_symm F v₂ u₁, orbitQ_symm F v₂ v₁]
      ring
    rw [h1, zero_add, h2]
  have hm_eq : F.vPlusMMinusQuad w =
      136 - 36 * (orbitQ F u₁ u₂ + orbitQ F u₁ v₂ + orbitQ F v₁ u₂ + orbitQ F v₁ v₂) := by
    rw [InvolutionFrame.vPlusMMinusQuad, hgram, hquad, hlin]; ring
  have hm99_eq : F.vPlusMMinus99Quad w =
      11 * (136 - 36 * (orbitQ F u₁ u₂ + orbitQ F u₁ v₂ + orbitQ F v₁ u₂ + orbitQ F v₁ v₂)) := by
    have h := (show F.vPlusMMinus99Quad w = 11 * F.vPlusMMinusQuad w by
      dsimp only [InvolutionFrame.vPlusMMinus99Quad, InvolutionFrame.vPlusMMinusQuad]; ring)
    rw [h, hm_eq]
  have hpsd := (p2_vplus_mminus_psd_and_kernel_lift F w).1
  rw [hm_eq] at hpsd
  have hle3 : orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ ≤ 3 := by
    have hz : ((orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ : ℕ) : ℤ) ≤ 3 := by
      simp only [Nat.cast_add]; unfold orbitQ at hpsd; linarith
    exact_mod_cast hz
  exact ⟨hm_eq, hm99_eq, hle3, fun ⟨a, b, c, d⟩ => by omega⟩

/-- **Theorem 2 (`p2_kg_same4_matching_and_kernel` — Same-`4`-Set `KG` `2`-Pair Matching & `∑ Q = 2` Kernel):**
On **ANY** `InvolutionFrame G t`, for **ANY** `4`-element `T : Finset (Fin 7)` (`T.card = 4`) and
**ANY** two disjoint `KG(7, 2)` `q₂`-pairs `P₁ = (u₁, v₁)` and `P₂ = (u₂, v₂)` covering `T`
(`{u₁, v₁, u₂, v₂}.card = 4`, `{I(u₁), J(u₁)} ∪ {I(v₁), J(v₁)} = T`, `{I(u₂), J(u₂)} ∪ {I(v₂), J(v₂)} = T`,
covering BOTH `KG`-twin `(S01, S23) + (O01, O23)` and cross-match `(S01, S23) + (S02, S13)` for all
`S/O` signs):
1. **No cherry (`9 / 16` patterns dead — `Q|_{P₁ × P₂}` must be a matching):**
   - `orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ ≤ 1`,
   - `orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ ≤ 1`,
   - `orbitQNat F u₂ u₁ + orbitQNat F u₂ v₁ ≤ 1`,
   - `orbitQNat F v₂ u₁ + orbitQNat F v₂ v₁ ≤ 1`,
   certified via `kgSame4CherryVec50 T u₁ v₁ u₂ v₂` (`wᵀ M_- w = 418 - 216 (Q₁₂ + Q₁₂') - 144 (Q₂₁ + Q₂₂') ≥ 0`);
2. **Exact `∑ Q = 2` `M_-` kernel (`y = kgSame4KernelVec50 T u₁ v₁ u₂ v₂`):**
   - `F.vPlusMMinusQuad y = 72 - 36 * (Q(u₁, u₂) + Q(u₁, v₂) + Q(v₁, u₂) + Q(v₁, v₂))`, hence
     `orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ ≤ 2`;
   - When `orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ = 2`:
     `p2LinearSum y = 18`, `F.vPlusMMinusQuad y = 0`, `∀ x : Fin 50, F.vPlusMMinusRow y x = 0`,
     and for all `38` outside orbits `w ∉ {u₁, v₁, u₂, v₂}`:
     `orbitQNat F w u₁ + orbitQNat F w v₁ + orbitQNat F w u₂ + orbitQNat F w v₂ = 2 - |pair(w) ∩ T|`
     (in particular, whenever `orbitI w ∈ T ∧ orbitJ w ∈ T`, all `4` `Q, s, o` vanish = `64` zero lits!). -/
theorem p2_kg_same4_matching_and_kernel (F : InvolutionFrame G t)
    {T : Finset (Fin 7)} (hT : T.card = 4)
    {u₁ v₁ u₂ v₂ : Fin 42}
    (h4 : ({u₁, v₁, u₂, v₂} : Finset (Fin 42)).card = 4)
    (hq₁ : IsOrbitQ2 F u₁ v₁) (hq₂ : IsOrbitQ2 F u₂ v₂)
    (hP₁ : ({orbitI u₁, orbitJ u₁} : Finset (Fin 7)) ∪ {orbitI v₁, orbitJ v₁} = T)
    (hP₂ : ({orbitI u₂, orbitJ u₂} : Finset (Fin 7)) ∪ {orbitI v₂, orbitJ v₂} = T) :
    let w := kgSame4CherryVec50 T u₁ v₁ u₂ v₂
    let y := kgSame4KernelVec50 T u₁ v₁ u₂ v₂
    F.vPlusMMinusQuad w =
      418 - 216 * (orbitQ F u₁ u₂ + orbitQ F u₁ v₂) - 144 * (orbitQ F v₁ u₂ + orbitQ F v₁ v₂) ∧
    (orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ ≤ 1 ∧
     orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ ≤ 1 ∧
     orbitQNat F u₂ u₁ + orbitQNat F u₂ v₁ ≤ 1 ∧
     orbitQNat F v₂ u₁ + orbitQNat F v₂ v₁ ≤ 1) ∧
    F.vPlusMMinusQuad y =
      72 - 36 * (orbitQ F u₁ u₂ + orbitQ F u₁ v₂ + orbitQ F v₁ u₂ + orbitQ F v₁ v₂) ∧
    orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ ≤ 2 ∧
    (orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ = 2 →
      p2LinearSum y = 18 ∧
      F.vPlusMMinusQuad y = 0 ∧
      (∀ x : Fin 50, F.vPlusMMinusRow y x = 0) ∧
      (∀ w' : Fin 42, w' ∉ ({u₁, v₁, u₂, v₂} : Finset (Fin 42)) →
        (({orbitI w', orbitJ w'} : Finset (Fin 7)) ∩ T).card ≤ 2 ∧
        orbitQNat F w' u₁ + orbitQNat F w' v₁ + orbitQNat F w' u₂ + orbitQNat F w' v₂ =
          2 - (({orbitI w', orbitJ w'} : Finset (Fin 7)) ∩ T).card ∧
        (orbitI w' ∈ T → orbitJ w' ∈ T →
          ∀ x ∈ ({u₁, v₁, u₂, v₂} : Finset (Fin 42)),
            orbitQNat F w' x = 0 ∧ orbitSame F w' x = 0 ∧ orbitOpp F w' x = 0))) := by
  -- Parametric cherry identity at `u₁` (reused by symmetry for `v₁, u₂, v₂`!)
  have hcherry_core : ∀ {a₁ b₁ a₂ b₂ : Fin 42},
      ({a₁, b₁, a₂, b₂} : Finset (Fin 42)).card = 4 →
      IsOrbitQ2 F a₁ b₁ → IsOrbitQ2 F a₂ b₂ →
      ({orbitI a₁, orbitJ a₁} : Finset (Fin 7)) ∪ {orbitI b₁, orbitJ b₁} = T →
      ({orbitI a₂, orbitJ a₂} : Finset (Fin 7)) ∪ {orbitI b₂, orbitJ b₂} = T →
      F.vPlusMMinusQuad (kgSame4CherryVec50 T a₁ b₁ a₂ b₂) =
        418 - 216 * (orbitQ F a₁ a₂ + orbitQ F a₁ b₂) -
          144 * (orbitQ F b₁ a₂ + orbitQ F b₁ b₂) ∧
      orbitQNat F a₁ a₂ + orbitQNat F a₁ b₂ ≤ 1 := by
    intro a₁ b₁ a₂ b₂ hc4 hqa hqb hPa hPb
    have ⟨h12, h13, h14, h23, h24, h34⟩ := kg_card4_ne hc4
    have hQa : orbitQ F a₁ b₁ = 2 := by
      rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F a₁ b₁).mp hqa]; norm_num
    have hQb : orbitQ F a₂ b₂ = 2 := by
      rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F a₂ b₂).mp hqb]; norm_num
    let w := kgSame4CherryVec50 T a₁ b₁ a₂ b₂
    have hw0 : w 0 = 4 := by
      have hs : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
      simp [w, kgSame4CherryVec50, hs]
    have hw_e : ∀ p : Fin 7, w ⟨p.val + 1, by omega⟩ = if p ∈ T then 2 else 0 := fun p => by
      have hs : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
      simp [w, kgSame4CherryVec50, hs]
    have hw_o : ∀ x : Fin 42, w ⟨x.val + 8, by omega⟩ =
        (if x = a₁ then 3 else 0) + (if x = b₁ then 2 else 0) +
        (if x = a₂ then 2 else 0) + (if x = b₂ then 2 else 0) := fun x => by
      have hs : p2IdxEquiv.symm ⟨x.val + 8, by omega⟩ = Sum.inr (Sum.inr x) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr x))
      simp [w, kgSame4CherryVec50, hs]
    have hsum_T : ∀ c : ℤ, ∑ p : Fin 7, (if p ∈ T then c else 0) = 4 * c := fun c => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hflt : (Finset.univ : Finset (Fin 7)).filter (fun p => p ∈ T) = T := by ext p; simp
      rw [hflt, hT]; norm_num
    have hlin : p2LinearSum w = 38 := by
      rw [p2LinearSum, kg_sum_fin50, hw0]
      have h0 : p2Weight 0 * 4 = 4 := by simp [p2Weight]
      have h1 : ∑ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ * w ⟨p.val + 1, by omega⟩ = 16 := by
        have hrew : ∀ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ * w ⟨p.val + 1, by omega⟩ =
            if p ∈ T then (4 : ℤ) else 0 := fun p => by
          rw [hw_e p]; simp only [p2Weight, show p.val + 1 ≠ 0 by omega, ↓reduceIte]
          split_ifs <;> norm_num
        simp_rw [hrew, hsum_T 4]; norm_num
      have h2 : ∑ x : Fin 42, p2Weight ⟨x.val + 8, by omega⟩ * w ⟨x.val + 8, by omega⟩ = 18 := by
        have hrew : ∀ x : Fin 42, p2Weight ⟨x.val + 8, by omega⟩ * w ⟨x.val + 8, by omega⟩ =
            (2 : ℤ) * ((if x = a₁ then 3 else 0) + (if x = b₁ then 2 else 0) +
              (if x = a₂ then 2 else 0) + (if x = b₂ then 2 else 0)) := fun x => by
          rw [hw_o x]; simp [p2Weight]
        simp_rw [hrew, kg_sum_four_orbs 3 2 2 2 (fun _ => (2 : ℤ))]; norm_num
      rw [h0, h1, h2]; norm_num
    have hgram : p2GramQuad w = 90 := by
      rw [p2GramQuad, kg_sum_fin50, hw0]
      have h0 : p2Weight 0 * (4 * 4) = 16 := by simp [p2Weight]
      have h1 : ∑ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ *
          (w ⟨p.val + 1, by omega⟩ * w ⟨p.val + 1, by omega⟩) = 32 := by
        have hrew : ∀ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ *
            (w ⟨p.val + 1, by omega⟩ * w ⟨p.val + 1, by omega⟩) =
            if p ∈ T then (8 : ℤ) else 0 := fun p => by
          rw [hw_e p]; simp only [p2Weight, show p.val + 1 ≠ 0 by omega, ↓reduceIte]
          split_ifs <;> norm_num
        simp_rw [hrew, hsum_T 8]; norm_num
      have h2 : ∑ x : Fin 42, p2Weight ⟨x.val + 8, by omega⟩ *
          (w ⟨x.val + 8, by omega⟩ * w ⟨x.val + 8, by omega⟩) = 42 := by
        have hrew : ∀ x : Fin 42, p2Weight ⟨x.val + 8, by omega⟩ *
            (w ⟨x.val + 8, by omega⟩ * w ⟨x.val + 8, by omega⟩) =
            (2 * w ⟨x.val + 8, by omega⟩) * ((if x = a₁ then 3 else 0) + (if x = b₁ then 2 else 0) +
              (if x = a₂ then 2 else 0) + (if x = b₂ then 2 else 0)) := fun x => by
          have hne : x.val + 8 ≠ 0 := by omega
          simp only [p2Weight, hne, ↓reduceIte]; rw [← hw_o x]; ring
        simp_rw [hrew, kg_sum_four_orbs 3 2 2 2 (fun x => 2 * w ⟨x.val + 8, by omega⟩)]
        simp only [hw_o, h12, h13, h14, h23, h24, h34, h12.symm, h13.symm, h14.symm,
          h23.symm, h24.symm, h34.symm, ↓reduceIte]; norm_num
      rw [h0, h1, h2]; norm_num
    have ha0 : F.vPlusAdjMul w 0 = 16 := by
      rw [kg_vPlusAdjMul_0]; simp_rw [hw_e, hsum_T 2]; norm_num
    have ha_edge : ∀ p : Fin 7, p ∈ T → F.vPlusAdjMul w ⟨p.val + 1, by omega⟩ =
        20 + 2 * (if orbitTouch p a₁ then 1 else 0) := by
      intro p hpT
      rw [kg_vPlusAdjMul_edge, hw0, hw_e p, ite_eq_left hpT]
      have ht : ∑ x : Fin 42, (if orbitTouch p x then w ⟨x.val + 8, by omega⟩ else 0) =
          4 + (if orbitTouch p a₁ then 1 else 0) := by
        have hrew : ∀ x : Fin 42, (if orbitTouch p x then w ⟨x.val + 8, by omega⟩ else 0) =
            (if orbitTouch p x then (1 : ℤ) else 0) *
              ((if x = a₁ then 3 else 0) + (if x = b₁ then 2 else 0) +
               (if x = a₂ then 2 else 0) + (if x = b₂ then 2 else 0)) := fun x => by
          rw [hw_o x]; split_ifs <;> ring
        simp_rw [hrew, kg_sum_four_orbs 3 2 2 2 (fun x => if orbitTouch p x then (1 : ℤ) else 0)]
        have h1 := kg_touch_sum_pair_eq_ind hT hPa p
        have h2 := kg_touch_sum_pair_eq_ind hT hPb p
        rw [ite_eq_left hpT] at h1 h2
        linarith
      rw [ht]; ring
    have hmem_T_of : ∀ x : Fin 42, x ∈ ({a₁, b₁, a₂, b₂} : Finset (Fin 42)) →
        orbitI x ∈ T ∧ orbitJ x ∈ T := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [← hPa]; exact ⟨by simp, by simp⟩
      · rw [← hPa]; exact ⟨by simp, by simp⟩
      · rw [← hPb]; exact ⟨by simp, by simp⟩
      · rw [← hPb]; exact ⟨by simp, by simp⟩
    have ha_orb : ∀ x : Fin 42, x ∈ ({a₁, b₁, a₂, b₂} : Finset (Fin 42)) →
        F.vPlusAdjMul w ⟨x.val + 8, by omega⟩ =
          8 + 2 * (3 * orbitQ F x a₁ + 2 * orbitQ F x b₁ +
            2 * orbitQ F x a₂ + 2 * orbitQ F x b₂) := fun x hx => by
      obtain ⟨hi, hj⟩ := hmem_T_of x hx
      rw [kg_vPlusAdjMul_orb, hw_e, hw_e, ite_eq_left hi, ite_eq_left hj]
      simp_rw [hw_o, kg_sum_four_orbs 3 2 2 2 (fun y => orbitQ F x y)]
      ring
    have hquad : F.vPlusAdjQuad w =
        384 + 24 * (orbitQ F a₁ a₂ + orbitQ F a₁ b₂) +
          16 * (orbitQ F b₁ a₂ + orbitQ F b₁ b₂) := by
      rw [InvolutionFrame.vPlusAdjQuad, kg_sum_fin50, hw0, ha0]
      have h1 : ∑ p : Fin 7, w ⟨p.val + 1, by omega⟩ * F.vPlusAdjMul w ⟨p.val + 1, by omega⟩ = 168 := by
        have hrew : ∀ p : Fin 7, w ⟨p.val + 1, by omega⟩ * F.vPlusAdjMul w ⟨p.val + 1, by omega⟩ =
            (if p ∈ T then (40 : ℤ) else 0) + (if orbitTouch p a₁ then 4 else 0) := fun p => by
          by_cases hp : p ∈ T
          · rw [hw_e p, ite_eq_left hp, ha_edge p hp]; split_ifs <;> ring
          · have hnt : ¬ orbitTouch p a₁ = true := fun ht => by
              obtain ⟨hi, hj⟩ := hmem_T_of a₁ (by simp)
              rcases (orbitTouch_iff p a₁).mp ht with h | h
              · exact hp (h ▸ hi)
              · exact hp (h ▸ hj)
            simp [hw_e p, hp, hnt]
        simp_rw [hrew, Finset.sum_add_distrib, hsum_T 40]
        have htouch4 : ∑ p : Fin 7, (if orbitTouch p a₁ then (4 : ℤ) else 0) = 8 := by
          have h := congrArg (4 * ·) (kg_sum_orbitTouch_eq_two a₁)
          rw [Finset.mul_sum] at h
          have hrew2 : ∀ p : Fin 7, (4 : ℤ) * (if orbitTouch p a₁ then 1 else 0) =
              if orbitTouch p a₁ then 4 else 0 := fun p => by split_ifs <;> norm_num
          simp_rw [hrew2] at h; linarith
        rw [htouch4]; norm_num
      have h2 : ∑ x : Fin 42, w ⟨x.val + 8, by omega⟩ * F.vPlusAdjMul w ⟨x.val + 8, by omega⟩ =
          152 + 24 * (orbitQ F a₁ a₂ + orbitQ F a₁ b₂) +
            16 * (orbitQ F b₁ a₂ + orbitQ F b₁ b₂) := by
        have hcomm : ∀ x : Fin 42, w ⟨x.val + 8, by omega⟩ * F.vPlusAdjMul w ⟨x.val + 8, by omega⟩ =
            F.vPlusAdjMul w ⟨x.val + 8, by omega⟩ *
              ((if x = a₁ then 3 else 0) + (if x = b₁ then 2 else 0) +
               (if x = a₂ then 2 else 0) + (if x = b₂ then 2 else 0)) := fun x => by
          rw [← hw_o x, mul_comm]
        simp_rw [hcomm, kg_sum_four_orbs 3 2 2 2 (fun x => F.vPlusAdjMul w ⟨x.val + 8, by omega⟩),
          ha_orb a₁ (by simp), ha_orb b₁ (by simp), ha_orb a₂ (by simp), ha_orb b₂ (by simp),
          orbitQ_self_eq_zero, hQa, hQb,
          orbitQ_symm F b₁ a₁, hQa, orbitQ_symm F b₂ a₂, hQb,
          orbitQ_symm F a₂ a₁, orbitQ_symm F a₂ b₁, orbitQ_symm F b₂ a₁, orbitQ_symm F b₂ b₁]
        ring
      rw [h1, h2]; ring
    have hm_eq : F.vPlusMMinusQuad w =
        418 - 216 * (orbitQ F a₁ a₂ + orbitQ F a₁ b₂) -
          144 * (orbitQ F b₁ a₂ + orbitQ F b₁ b₂) := by
      rw [InvolutionFrame.vPlusMMinusQuad, hgram, hquad, hlin]; ring
    have hpsd := (p2_vplus_mminus_psd_and_kernel_lift F w).1
    rw [hm_eq] at hpsd
    have hnn1 : 0 ≤ orbitQ F b₁ a₂ := Nat.cast_nonneg _
    have hnn2 : 0 ≤ orbitQ F b₁ b₂ := Nat.cast_nonneg _
    have hle1 : orbitQNat F a₁ a₂ + orbitQNat F a₁ b₂ ≤ 1 := by
      have hz : ((orbitQNat F a₁ a₂ + orbitQNat F a₁ b₂ : ℕ) : ℤ) ≤ 1 := by
        simp only [Nat.cast_add]; unfold orbitQ at hpsd hnn1 hnn2; linarith
      exact_mod_cast hz
    exact ⟨hm_eq, hle1⟩
  -- Apply `hcherry_core` to all `4` vertices `{u₁, v₁, u₂, v₂}`
  have hch_u1 := hcherry_core h4 hq₁ hq₂ hP₁ hP₂
  have h4_v1 : ({v₁, u₁, u₂, v₂} : Finset (Fin 42)).card = 4 := by
    have heq : ({v₁, u₁, u₂, v₂} : Finset (Fin 42)) = {u₁, v₁, u₂, v₂} := by ext x; simp; tauto
    rw [heq, h4]
  have hch_v1 := (hcherry_core h4_v1 (isOrbitQ2_symm F hq₁) hq₂
    (by rw [Finset.union_comm]; exact hP₁) hP₂).2
  have h4_u2 : ({u₂, v₂, u₁, v₁} : Finset (Fin 42)).card = 4 := by
    have heq : ({u₂, v₂, u₁, v₁} : Finset (Fin 42)) = {u₁, v₁, u₂, v₂} := by ext x; simp; tauto
    rw [heq, h4]
  have hch_u2 := (hcherry_core h4_u2 hq₂ hq₁ hP₂ hP₁).2
  have h4_v2 : ({v₂, u₂, u₁, v₁} : Finset (Fin 42)).card = 4 := by
    have heq : ({v₂, u₂, u₁, v₁} : Finset (Fin 42)) = {u₁, v₁, u₂, v₂} := by ext x; simp; tauto
    rw [heq, h4]
  have hch_v2 := (hcherry_core h4_v2 (isOrbitQ2_symm F hq₂) hq₁
    (by rw [Finset.union_comm]; exact hP₂) hP₁).2
  -- Now evaluate the `∑ Q = 2` kernel vector `y = kgSame4KernelVec50 T u₁ v₁ u₂ v₂`
  have ⟨h12, h13, h14, h23, h24, h34⟩ := kg_card4_ne h4
  have hQ1 : orbitQ F u₁ v₁ = 2 := by
    rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₁ v₁).mp hq₁]; norm_num
  have hQ2 : orbitQ F u₂ v₂ = 2 := by
    rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₂ v₂).mp hq₂]; norm_num
  let y := kgSame4KernelVec50 T u₁ v₁ u₂ v₂
  have hy0 : y 0 = 2 := by
    have hs : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
    simp [y, kgSame4KernelVec50, hs]
  have hy_e : ∀ p : Fin 7, y ⟨p.val + 1, by omega⟩ = if p ∈ T then 1 else 0 := fun p => by
    have hs : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
    simp [y, kgSame4KernelVec50, hs]
  have hy_o : ∀ x : Fin 42, y ⟨x.val + 8, by omega⟩ =
      (if x = u₁ then 1 else 0) + (if x = v₁ then 1 else 0) +
      (if x = u₂ then 1 else 0) + (if x = v₂ then 1 else 0) := fun x => by
    have hs : p2IdxEquiv.symm ⟨x.val + 8, by omega⟩ = Sum.inr (Sum.inr x) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr x))
    simp [y, kgSame4KernelVec50, hs]
  have hsum_T : ∀ c : ℤ, ∑ p : Fin 7, (if p ∈ T then c else 0) = 4 * c := fun c => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hflt : (Finset.univ : Finset (Fin 7)).filter (fun p => p ∈ T) = T := by ext p; simp
    rw [hflt, hT]; norm_num
  have hlin_y : p2LinearSum y = 18 := by
    rw [p2LinearSum, kg_sum_fin50, hy0]
    have h0 : p2Weight 0 * 2 = 2 := by simp [p2Weight]
    have h1 : ∑ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ = 8 := by
      have hrew : ∀ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ =
          if p ∈ T then (2 : ℤ) else 0 := fun p => by
        rw [hy_e p]; simp only [p2Weight, show p.val + 1 ≠ 0 by omega, ↓reduceIte]
        split_ifs <;> norm_num
      simp_rw [hrew, hsum_T 2]; norm_num
    have h2 : ∑ x : Fin 42, p2Weight ⟨x.val + 8, by omega⟩ * y ⟨x.val + 8, by omega⟩ = 8 := by
      have hrew : ∀ x : Fin 42, p2Weight ⟨x.val + 8, by omega⟩ * y ⟨x.val + 8, by omega⟩ =
          (2 : ℤ) * ((if x = u₁ then 1 else 0) + (if x = v₁ then 1 else 0) +
            (if x = u₂ then 1 else 0) + (if x = v₂ then 1 else 0)) := fun x => by
        rw [hy_o x]; simp [p2Weight]
      simp_rw [hrew, kg_sum_four_orbs 1 1 1 1 (fun _ => (2 : ℤ))]; norm_num
    rw [h0, h1, h2]; norm_num
  have hgram_y : p2GramQuad y = 20 := by
    rw [p2GramQuad, kg_sum_fin50, hy0]
    have h0 : p2Weight 0 * (2 * 2) = 4 := by simp [p2Weight]
    have h1 : ∑ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ *
        (y ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩) = 8 := by
      have hrew : ∀ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ *
          (y ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩) =
          if p ∈ T then (2 : ℤ) else 0 := fun p => by
        rw [hy_e p]; simp only [p2Weight, show p.val + 1 ≠ 0 by omega, ↓reduceIte]
        split_ifs <;> norm_num
      simp_rw [hrew, hsum_T 2]; norm_num
    have h2 : ∑ x : Fin 42, p2Weight ⟨x.val + 8, by omega⟩ *
        (y ⟨x.val + 8, by omega⟩ * y ⟨x.val + 8, by omega⟩) = 8 := by
      have hrew : ∀ x : Fin 42, p2Weight ⟨x.val + 8, by omega⟩ *
          (y ⟨x.val + 8, by omega⟩ * y ⟨x.val + 8, by omega⟩) =
          (2 * y ⟨x.val + 8, by omega⟩) * ((if x = u₁ then 1 else 0) + (if x = v₁ then 1 else 0) +
            (if x = u₂ then 1 else 0) + (if x = v₂ then 1 else 0)) := fun x => by
        have hne : x.val + 8 ≠ 0 := by omega
        simp only [p2Weight, hne, ↓reduceIte]; rw [← hy_o x]; ring
      simp_rw [hrew, kg_sum_four_orbs 1 1 1 1 (fun x => 2 * y ⟨x.val + 8, by omega⟩)]
      simp only [hy_o, h12, h13, h14, h23, h24, h34, h12.symm, h13.symm, h14.symm,
        h23.symm, h24.symm, h34.symm, ↓reduceIte]; norm_num
    rw [h0, h1, h2]; norm_num
  have ha0_y : F.vPlusAdjMul y 0 = 8 := by
    rw [kg_vPlusAdjMul_0]; simp_rw [hy_e, hsum_T 1]; norm_num
  have ha_edge_y : ∀ p : Fin 7, p ∈ T → F.vPlusAdjMul y ⟨p.val + 1, by omega⟩ = 10 := by
    intro p hpT
    rw [kg_vPlusAdjMul_edge, hy0, hy_e p, ite_eq_left hpT]
    have ht : ∑ x : Fin 42, (if orbitTouch p x then y ⟨x.val + 8, by omega⟩ else 0) = 2 := by
      have hrew : ∀ x : Fin 42, (if orbitTouch p x then y ⟨x.val + 8, by omega⟩ else 0) =
          (if orbitTouch p x then (1 : ℤ) else 0) *
            ((if x = u₁ then 1 else 0) + (if x = v₁ then 1 else 0) +
             (if x = u₂ then 1 else 0) + (if x = v₂ then 1 else 0)) := fun x => by
        rw [hy_o x]; split_ifs <;> ring
      simp_rw [hrew, kg_sum_four_orbs 1 1 1 1 (fun x => if orbitTouch p x then (1 : ℤ) else 0)]
      have h1 := kg_touch_sum_pair_eq_ind hT hP₁ p
      have h2 := kg_touch_sum_pair_eq_ind hT hP₂ p
      rw [ite_eq_left hpT] at h1 h2
      linarith
    rw [ht]; norm_num
  have ha_orb_y_gen : ∀ x : Fin 42, F.vPlusAdjMul y ⟨x.val + 8, by omega⟩ =
      2 * ((({orbitI x, orbitJ x} : Finset (Fin 7)) ∩ T).card +
        (orbitQ F x u₁ + orbitQ F x v₁ + orbitQ F x u₂ + orbitQ F x v₂)) := fun x => by
    rw [kg_vPlusAdjMul_orb, hy_e, hy_e, ← kg_pair_inter_card_int T x]
    simp_rw [hy_o, kg_sum_four_orbs 1 1 1 1 (fun z => orbitQ F x z)]
    ring
  have hmem_T_of : ∀ x : Fin 42, x ∈ ({u₁, v₁, u₂, v₂} : Finset (Fin 42)) →
      orbitI x ∈ T ∧ orbitJ x ∈ T := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [← hP₁]; exact ⟨by simp, by simp⟩
    · rw [← hP₁]; exact ⟨by simp, by simp⟩
    · rw [← hP₂]; exact ⟨by simp, by simp⟩
    · rw [← hP₂]; exact ⟨by simp, by simp⟩
  have ha_orb_y : ∀ x : Fin 42, x ∈ ({u₁, v₁, u₂, v₂} : Finset (Fin 42)) →
      F.vPlusAdjMul y ⟨x.val + 8, by omega⟩ =
        4 + 2 * (orbitQ F x u₁ + orbitQ F x v₁ + orbitQ F x u₂ + orbitQ F x v₂) := fun x hx => by
    obtain ⟨hi, hj⟩ := hmem_T_of x hx
    rw [ha_orb_y_gen x, kg_pair_inter_card_int, ite_eq_left hi, ite_eq_left hj]; ring
  have hquad_y : F.vPlusAdjQuad y =
      88 + 4 * (orbitQ F u₁ u₂ + orbitQ F u₁ v₂ + orbitQ F v₁ u₂ + orbitQ F v₁ v₂) := by
    rw [InvolutionFrame.vPlusAdjQuad, kg_sum_fin50, hy0, ha0_y]
    have h1 : ∑ p : Fin 7, y ⟨p.val + 1, by omega⟩ * F.vPlusAdjMul y ⟨p.val + 1, by omega⟩ = 40 := by
      have hrew : ∀ p : Fin 7, y ⟨p.val + 1, by omega⟩ * F.vPlusAdjMul y ⟨p.val + 1, by omega⟩ =
          if p ∈ T then (10 : ℤ) else 0 := fun p => by
        by_cases hp : p ∈ T
        · simp [hy_e p, hp, ha_edge_y p hp]
        · simp [hy_e p, hp]
      simp_rw [hrew, hsum_T 10]; norm_num
    have h2 : ∑ x : Fin 42, y ⟨x.val + 8, by omega⟩ * F.vPlusAdjMul y ⟨x.val + 8, by omega⟩ =
        32 + 4 * (orbitQ F u₁ u₂ + orbitQ F u₁ v₂ + orbitQ F v₁ u₂ + orbitQ F v₁ v₂) := by
      have hcomm : ∀ x : Fin 42, y ⟨x.val + 8, by omega⟩ * F.vPlusAdjMul y ⟨x.val + 8, by omega⟩ =
          F.vPlusAdjMul y ⟨x.val + 8, by omega⟩ *
            ((if x = u₁ then 1 else 0) + (if x = v₁ then 1 else 0) +
             (if x = u₂ then 1 else 0) + (if x = v₂ then 1 else 0)) := fun x => by
        rw [← hy_o x, mul_comm]
      simp_rw [hcomm, kg_sum_four_orbs 1 1 1 1 (fun x => F.vPlusAdjMul y ⟨x.val + 8, by omega⟩),
        ha_orb_y u₁ (by simp), ha_orb_y v₁ (by simp), ha_orb_y u₂ (by simp), ha_orb_y v₂ (by simp),
        orbitQ_self_eq_zero, hQ1, hQ2,
        orbitQ_symm F v₁ u₁, hQ1, orbitQ_symm F v₂ u₂, hQ2,
        orbitQ_symm F u₂ u₁, orbitQ_symm F u₂ v₁, orbitQ_symm F v₂ u₁, orbitQ_symm F v₂ v₁]
      ring
    rw [h1, h2]; ring
  have hm_y_eq : F.vPlusMMinusQuad y =
      72 - 36 * (orbitQ F u₁ u₂ + orbitQ F u₁ v₂ + orbitQ F v₁ u₂ + orbitQ F v₁ v₂) := by
    rw [InvolutionFrame.vPlusMMinusQuad, hgram_y, hquad_y, hlin_y]; ring
  have hpsd_y := (p2_vplus_mminus_psd_and_kernel_lift F y).1
  rw [hm_y_eq] at hpsd_y
  have hle2 : orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ ≤ 2 := by
    have hz : ((orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ : ℕ) : ℤ) ≤ 2 := by
      simp only [Nat.cast_add]; unfold orbitQ at hpsd_y; linarith
    exact_mod_cast hz
  refine ⟨hch_u1.1, ⟨hch_u1.2, hch_v1, hch_u2, hch_v2⟩, hm_y_eq, hle2, fun heq2 => ?_⟩
  have hm0 : F.vPlusMMinusQuad y = 0 := by
    rw [hm_y_eq]
    have hcast : orbitQ F u₁ u₂ + orbitQ F u₁ v₂ + orbitQ F v₁ u₂ + orbitQ F v₁ v₂ = 2 := by
      unfold orbitQ; exact_mod_cast heq2
    rw [hcast]; norm_num
  have hrows : ∀ x : Fin 50, F.vPlusMMinusRow y x = 0 :=
    (p2_vplus_mminus_psd_and_kernel_lift F y).2.2.mp hm0
  refine ⟨hlin_y, hm0, hrows, fun w' hw' => ?_⟩
  have hrow := hrows ⟨w'.val + 8, by omega⟩
  rw [InvolutionFrame.vPlusMMinusRow, hlin_y, ha_orb_y_gen w'] at hrow
  have hnot4 : w' ≠ u₁ ∧ w' ≠ v₁ ∧ w' ≠ u₂ ∧ w' ≠ v₂ := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'; exact hw'
  have hyw : y ⟨w'.val + 8, by omega⟩ = 0 := by
    rw [hy_o w', ite_eq_right hnot4.1, ite_eq_right hnot4.2.1,
      ite_eq_right hnot4.2.2.1, ite_eq_right hnot4.2.2.2]; norm_num
  have hwt : p2Weight ⟨w'.val + 8, by omega⟩ = 2 := by simp [p2Weight]
  rw [hyw, hwt] at hrow
  have hnat : (({orbitI w', orbitJ w'} : Finset (Fin 7)) ∩ T).card +
      (orbitQNat F w' u₁ + orbitQNat F w' v₁ + orbitQNat F w' u₂ + orbitQNat F w' v₂) = 2 := by
    have hz : ((({orbitI w', orbitJ w'} : Finset (Fin 7)) ∩ T).card : ℤ) +
        ((orbitQNat F w' u₁ + orbitQNat F w' v₁ + orbitQNat F w' u₂ + orbitQNat F w' v₂ : ℕ) : ℤ) = 2 := by
      simp only [Nat.cast_add]; unfold orbitQ at hrow; linarith
    exact_mod_cast hz
  refine ⟨by omega, by omega, fun hi hj x hx => ?_⟩
  have hc2 : (({orbitI w', orbitJ w'} : Finset (Fin 7)) ∩ T).card = 2 := by
    have hsub : ({orbitI w', orbitJ w'} : Finset (Fin 7)) ⊆ T := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl; exact hi; exact hj
    rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair (orbitI_ne_orbitJ w')]
  have hq0 : orbitQNat F w' x = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have hne := p2_no_edges_of_orbitQNat_eq_zero F hq0
  exact ⟨hq0, hne.2.1, hne.2.2⟩

/-- **Theorem 3 (`p2_q2_pairs_mminus_schur_identity` — Exact `q₂`-Pair `M_-` Schur Identity & `4`-Pair Corollary):**
On **ANY** `InvolutionFrame G t`, for **ANY** `k : ℕ`, **ANY** `k` pairwise-disjoint `q₂`-pairs
`(u, v) : Fin k → Fin 42` (`|∩| ∈ {0, 1, 2}`), and **ANY** zero-sum weight vector `y : Fin k → ℤ`
(`∑ i : Fin k, y i = 0`), let `z := q2PairSchurVec50 u v y` (`(0; C y; 2 y₁, 2 y₁, …, 2 y_k, 2 y_k)`).
Then:
1. `p2LinearSum z = 0`;
2. **Exact Schur identity:**
   `F.vPlusMMinusQuad z = 36 * (4 * (∑ i, y i * y i) - (∑ a : Fin 7, (∑ i, pairTouchMat u v a i * y i) ^ 2) - 2 * (∑ i, ∑ j, pairCrossQ F u v i j * y i * y j))`;
3. **Schur inequality:**
   `2 * (∑ i, ∑ j, pairCrossQ F u v i j * y i * y j) ≤ 4 * (∑ i, y i * y i) - (∑ a : Fin 7, (∑ i, pairTouchMat u v a i * y i) ^ 2)`;
4. **Global kernel-lift:** equality holds **iff** `∀ x : Fin 50, F.vPlusMMinusRow z x = 0`;
5. **`4`-Pair `KG` Must-Cross Corollary:** for `4` pairwise-disjoint `KG(7, 2)` `q₂`-pairs
   `P₀, P₁` partitioning `T₁ = {a₀, a₁, a₂, a₃}` (`|T₁| = 4`) and `P₂, P₃` partitioning
   `T₂ = {a₀, a₄, a₅, a₆}` (`|T₂| = 4`, `|T₁ ∩ T₂| = 1`):
   **`2 + pairCrossQ F u v 0 1 + pairCrossQ F u v 2 3 ≤
     pairCrossQ F u v 0 2 + pairCrossQ F u v 0 3 + pairCrossQ F u v 1 2 + pairCrossQ F u v 1 3`**. -/
theorem p2_q2_pairs_mminus_schur_identity (F : InvolutionFrame G t) :
    (∀ {k : ℕ} {u v : Fin k → Fin 42}
      (_hu : Function.Injective u) (_hv : Function.Injective v)
      (_huv : ∀ i j : Fin k, u i ≠ v j)
      (_hq : ∀ i : Fin k, IsOrbitQ2 F (u i) (v i))
      {y : Fin k → ℤ} (_hy0 : ∑ i : Fin k, y i = 0),
      let z := q2PairSchurVec50 u v y
      let ny : ℤ := ∑ i : Fin k, y i * y i
      let nCy : ℤ := ∑ a : Fin 7, (∑ i : Fin k, pairTouchMat u v a i * y i) ^ 2
      let qQuad : ℤ := ∑ i : Fin k, ∑ j : Fin k, pairCrossQ F u v i j * y i * y j
      p2LinearSum z = 0 ∧
      F.vPlusMMinusQuad z = 36 * (4 * ny - nCy - 2 * qQuad) ∧
      2 * qQuad ≤ 4 * ny - nCy ∧
      (4 * ny - nCy - 2 * qQuad = 0 ↔ ∀ x : Fin 50, F.vPlusMMinusRow z x = 0)) ∧
    (∀ {T₁ T₂ : Finset (Fin 7)} (_hT1 : T₁.card = 4) (_hT2 : T₂.card = 4)
      (_hinter : (T₁ ∩ T₂).card = 1)
      {u v : Fin 4 → Fin 42}
      (_hu : Function.Injective u) (_hv : Function.Injective v)
      (_huv : ∀ i j : Fin 4, u i ≠ v j)
      (_hq : ∀ i : Fin 4, IsOrbitQ2 F (u i) (v i))
      (_h0 : ({orbitI (u 0), orbitJ (u 0)} : Finset (Fin 7)) ∪ {orbitI (v 0), orbitJ (v 0)} = T₁)
      (_h1 : ({orbitI (u 1), orbitJ (u 1)} : Finset (Fin 7)) ∪ {orbitI (v 1), orbitJ (v 1)} = T₁)
      (_h2 : ({orbitI (u 2), orbitJ (u 2)} : Finset (Fin 7)) ∪ {orbitI (v 2), orbitJ (v 2)} = T₂)
      (_h3 : ({orbitI (u 3), orbitJ (u 3)} : Finset (Fin 7)) ∪ {orbitI (v 3), orbitJ (v 3)} = T₂),
      2 + pairCrossQ F u v 0 1 + pairCrossQ F u v 2 3 ≤
        pairCrossQ F u v 0 2 + pairCrossQ F u v 0 3 +
        pairCrossQ F u v 1 2 + pairCrossQ F u v 1 3) := by
  have hschur : ∀ {k : ℕ} {u v : Fin k → Fin 42}
      (_hu : Function.Injective u) (_hv : Function.Injective v)
      (_huv : ∀ i j : Fin k, u i ≠ v j)
      (_hq : ∀ i : Fin k, IsOrbitQ2 F (u i) (v i))
      {y : Fin k → ℤ} (_hy0 : ∑ i : Fin k, y i = 0),
      let z := q2PairSchurVec50 u v y
      let ny : ℤ := ∑ i : Fin k, y i * y i
      let nCy : ℤ := ∑ a : Fin 7, (∑ i : Fin k, pairTouchMat u v a i * y i) ^ 2
      let qQuad : ℤ := ∑ i : Fin k, ∑ j : Fin k, pairCrossQ F u v i j * y i * y j
      p2LinearSum z = 0 ∧
      F.vPlusMMinusQuad z = 36 * (4 * ny - nCy - 2 * qQuad) ∧
      2 * qQuad ≤ 4 * ny - nCy ∧
      (4 * ny - nCy - 2 * qQuad = 0 ↔ ∀ x : Fin 50, F.vPlusMMinusRow z x = 0) := by
    intro k u v hu hv huv hq y hy0
    let z := q2PairSchurVec50 u v y
    let Cy : Fin 7 → ℤ := fun a => ∑ i : Fin k, pairTouchMat u v a i * y i
    let ny : ℤ := ∑ i : Fin k, y i * y i
    let nCy : ℤ := ∑ a : Fin 7, (Cy a) ^ 2
    let qQuad : ℤ := ∑ i : Fin k, ∑ j : Fin k, pairCrossQ F u v i j * y i * y j
    have hz0 : z 0 = 0 := by
      have hs : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
      simp [z, q2PairSchurVec50, hs]
    have hz_e : ∀ a : Fin 7, z ⟨a.val + 1, by omega⟩ = Cy a := fun a => by
      have hs : p2IdxEquiv.symm ⟨a.val + 1, by omega⟩ = Sum.inr (Sum.inl a) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl a))
      simp [z, Cy, q2PairSchurVec50, hs]
    have hz_o : ∀ w : Fin 42, z ⟨w.val + 8, by omega⟩ =
        ∑ i : Fin k, ((if w = u i then 2 * y i else 0) + (if w = v i then 2 * y i else 0)) := fun w => by
      have hs : p2IdxEquiv.symm ⟨w.val + 8, by omega⟩ = Sum.inr (Sum.inr w) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr w))
      simp [z, q2PairSchurVec50, hs]
    have hz_u : ∀ i : Fin k, z ⟨(u i).val + 8, by omega⟩ = 2 * y i := fun i => by
      rw [hz_o (u i), Finset.sum_eq_single i]
      · simp [huv i i]
      · intro j _ hji
        have hne1 : u i ≠ u j := fun h => hji (hu h).symm
        simp [hne1, huv i j]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    have hz_v : ∀ i : Fin k, z ⟨(v i).val + 8, by omega⟩ = 2 * y i := fun i => by
      rw [hz_o (v i), Finset.sum_eq_single i]
      · simp [(huv i i).symm]
      · intro j _ hji
        have hne1 : v i ≠ u j := (huv j i).symm
        have hne2 : v i ≠ v j := fun h => hji (hv h).symm
        simp [hne1, hne2]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    have hsum_orb : ∀ f : Fin 42 → ℤ,
        ∑ w : Fin 42, f w * z ⟨w.val + 8, by omega⟩ =
          ∑ i : Fin k, 2 * y i * (f (u i) + f (v i)) := fun f => by
      simp_rw [hz_o, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hterm : ∀ (w x : Fin 42) (c : ℤ),
          f w * (if w = x then c else 0) = if w = x then c * f x else 0 := fun w x c => by
        by_cases h : w = x
        · subst h; simp [mul_comm]
        · simp [h]
      have hrew : ∀ w : Fin 42, f w * ((if w = u i then 2 * y i else 0) +
            (if w = v i then 2 * y i else 0)) =
          (if w = u i then 2 * y i * f (u i) else 0) +
          (if w = v i then 2 * y i * f (v i) else 0) := fun w => by
        simp only [mul_add, hterm]
      simp only [hrew, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hsum_C : ∀ i : Fin k, ∑ a : Fin 7, pairTouchMat u v a i = 4 := fun i => by
      unfold pairTouchMat
      rw [Finset.sum_add_distrib, kg_sum_orbitTouch_eq_two (u i), kg_sum_orbitTouch_eq_two (v i)]
      norm_num
    -- 1. `p2LinearSum z = 0`
    have hlin : p2LinearSum z = 0 := by
      rw [p2LinearSum, kg_sum_fin50, hz0, mul_zero, zero_add]
      have h1 : ∑ a : Fin 7, p2Weight ⟨a.val + 1, by omega⟩ * z ⟨a.val + 1, by omega⟩ = 0 := by
        have hrew : ∀ a : Fin 7, p2Weight ⟨a.val + 1, by omega⟩ * z ⟨a.val + 1, by omega⟩ =
            2 * ∑ i : Fin k, pairTouchMat u v a i * y i := fun a => by
          rw [hz_e a]; simp [p2Weight, Cy]
        simp_rw [hrew, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hinner : ∀ i : Fin k, ∑ a : Fin 7, pairTouchMat u v a i * y i = 4 * y i := fun i => by
          rw [← Finset.sum_mul, hsum_C i]
        simp_rw [hinner, ← Finset.mul_sum, hy0]; norm_num
      have h2 : ∑ w : Fin 42, p2Weight ⟨w.val + 8, by omega⟩ * z ⟨w.val + 8, by omega⟩ = 0 := by
        have hrew : ∀ w : Fin 42, p2Weight ⟨w.val + 8, by omega⟩ * z ⟨w.val + 8, by omega⟩ =
            (2 : ℤ) * z ⟨w.val + 8, by omega⟩ := fun w => by simp [p2Weight]
        simp_rw [hrew, hsum_orb (fun _ => (2 : ℤ))]
        have hpt : ∀ i : Fin k, 2 * y i * ((2 : ℤ) + 2) = 8 * y i := fun i => by ring
        simp_rw [hpt, ← Finset.mul_sum, hy0]; norm_num
      rw [h1, h2]; norm_num
    -- 2. `p2GramQuad z = 2 nCy + 16 ny`
    have hgram : p2GramQuad z = 2 * nCy + 16 * ny := by
      rw [p2GramQuad, kg_sum_fin50, hz0, mul_zero, mul_zero, zero_add]
      have h1 : ∑ a : Fin 7, p2Weight ⟨a.val + 1, by omega⟩ *
          (z ⟨a.val + 1, by omega⟩ * z ⟨a.val + 1, by omega⟩) = 2 * nCy := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hz_e a]; simp only [p2Weight, show a.val + 1 ≠ 0 by omega, ↓reduceIte]; ring
      have h2 : ∑ w : Fin 42, p2Weight ⟨w.val + 8, by omega⟩ *
          (z ⟨w.val + 8, by omega⟩ * z ⟨w.val + 8, by omega⟩) = 16 * ny := by
        have hrew : ∀ w : Fin 42, p2Weight ⟨w.val + 8, by omega⟩ *
            (z ⟨w.val + 8, by omega⟩ * z ⟨w.val + 8, by omega⟩) =
            (2 * z ⟨w.val + 8, by omega⟩) * z ⟨w.val + 8, by omega⟩ := fun w => by
          simp only [p2Weight, show w.val + 8 ≠ 0 by omega, ↓reduceIte]; ring
        simp_rw [hrew, hsum_orb (fun w => 2 * z ⟨w.val + 8, by omega⟩)]
        have hpt : ∀ i : Fin k, 2 * y i * (2 * z ⟨(u i).val + 8, by omega⟩ +
            2 * z ⟨(v i).val + 8, by omega⟩) = 16 * (y i * y i) := fun i => by
          rw [hz_u i, hz_v i]; ring
        simp_rw [hpt, ← Finset.mul_sum]; rfl
      rw [h1, h2]
    -- 3. `F.vPlusAdjQuad z = 10 nCy + 32 ny + 8 qQuad`
    have ha_edge : ∀ a : Fin 7, F.vPlusAdjMul z ⟨a.val + 1, by omega⟩ = 6 * Cy a := fun a => by
      rw [kg_vPlusAdjMul_edge, hz0, zero_add, hz_e a]
      have ht : ∑ w : Fin 42, (if orbitTouch a w then z ⟨w.val + 8, by omega⟩ else 0) = 2 * Cy a := by
        have hrew : ∀ w : Fin 42, (if orbitTouch a w then z ⟨w.val + 8, by omega⟩ else 0) =
            (if orbitTouch a w then (1 : ℤ) else 0) * z ⟨w.val + 8, by omega⟩ := fun w => by
          split_ifs <;> ring
        simp_rw [hrew, hsum_orb (fun w => if orbitTouch a w then (1 : ℤ) else 0)]
        dsimp only [Cy, pairTouchMat]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [ht]; ring
    have ha_orb : ∀ w : Fin 42, F.vPlusAdjMul z ⟨w.val + 8, by omega⟩ =
        2 * (Cy (orbitI w) + Cy (orbitJ w) +
          ∑ j : Fin k, 2 * y j * (orbitQ F w (u j) + orbitQ F w (v j))) := fun w => by
      rw [kg_vPlusAdjMul_orb, hz_e, hz_e, hsum_orb (fun x => orbitQ F w x)]
    have htouch_Cy : ∀ w : Fin 42, Cy (orbitI w) + Cy (orbitJ w) =
        ∑ a : Fin 7, (if orbitTouch a w then (1 : ℤ) else 0) * Cy a := fun w => by
      have hpt : ∀ a : Fin 7, (if orbitTouch a w then (1 : ℤ) else 0) * Cy a =
          if a ∈ ({orbitI w, orbitJ w} : Finset (Fin 7)) then Cy a else 0 := fun a => by
        have hiff : orbitTouch a w = true ↔ a ∈ ({orbitI w, orbitJ w} : Finset (Fin 7)) := by
          rw [orbitTouch_iff]; simp [eq_comm]
        by_cases hm : a ∈ ({orbitI w, orbitJ w} : Finset (Fin 7))
        · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm, one_mul]
        · have hnf : ¬ orbitTouch a w = true := fun h => hm (hiff.mp h)
          rw [ite_eq_right hnf, ite_eq_right hm, zero_mul]
      simp_rw [hpt, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_pair (orbitI_ne_orbitJ w)]
    have hquad : F.vPlusAdjQuad z = 10 * nCy + 32 * ny + 8 * qQuad := by
      rw [InvolutionFrame.vPlusAdjQuad, kg_sum_fin50, hz0, zero_mul, zero_add]
      have h1 : ∑ a : Fin 7, z ⟨a.val + 1, by omega⟩ * F.vPlusAdjMul z ⟨a.val + 1, by omega⟩ =
          6 * nCy := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hz_e a, ha_edge a]; ring
      have h2 : ∑ w : Fin 42, z ⟨w.val + 8, by omega⟩ * F.vPlusAdjMul z ⟨w.val + 8, by omega⟩ =
          4 * nCy + 32 * ny + 8 * qQuad := by
        have hcomm : ∀ w : Fin 42, z ⟨w.val + 8, by omega⟩ * F.vPlusAdjMul z ⟨w.val + 8, by omega⟩ =
            F.vPlusAdjMul z ⟨w.val + 8, by omega⟩ * z ⟨w.val + 8, by omega⟩ := fun w => mul_comm _ _
        simp_rw [hcomm, hsum_orb (fun w => F.vPlusAdjMul z ⟨w.val + 8, by omega⟩), ha_orb]
        have hsplit : ∀ i : Fin k,
            2 * y i * (2 * (Cy (orbitI (u i)) + Cy (orbitJ (u i)) +
              ∑ j : Fin k, 2 * y j * (orbitQ F (u i) (u j) + orbitQ F (u i) (v j))) +
              2 * (Cy (orbitI (v i)) + Cy (orbitJ (v i)) +
              ∑ j : Fin k, 2 * y j * (orbitQ F (v i) (u j) + orbitQ F (v i) (v j)))) =
            4 * y i * (Cy (orbitI (u i)) + Cy (orbitJ (u i)) + Cy (orbitI (v i)) + Cy (orbitJ (v i))) +
            (32 * (y i * y i) + 8 * ∑ j : Fin k, pairCrossQ F u v i j * y i * y j) := fun i => by
          have hqii : orbitQ F (u i) (v i) = 2 := by
            rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F (u i) (v i)).mp (hq i)]; norm_num
          have hpair_sum :
              (∑ j : Fin k, 2 * y j * (orbitQ F (u i) (u j) + orbitQ F (u i) (v j))) +
              (∑ j : Fin k, 2 * y j * (orbitQ F (v i) (u j) + orbitQ F (v i) (v j))) =
              8 * y i + 2 * ∑ j : Fin k, pairCrossQ F u v i j * y j := by
            rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have hdiag : 2 * y i * (orbitQ F (u i) (u i) + orbitQ F (u i) (v i)) +
                2 * y i * (orbitQ F (v i) (u i) + orbitQ F (v i) (v i)) = 8 * y i := by
              rw [orbitQ_self_eq_zero, orbitQ_self_eq_zero, orbitQ_symm F (v i) (u i), hqii]; ring
            have hoff : ∑ j ∈ (Finset.univ : Finset (Fin k)).erase i,
                (2 * y j * (orbitQ F (u i) (u j) + orbitQ F (u i) (v j)) +
                 2 * y j * (orbitQ F (v i) (u j) + orbitQ F (v i) (v j))) =
                2 * ∑ j : Fin k, pairCrossQ F u v i j * y j := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
              have h0 : pairCrossQ F u v i i * y i = 0 := by simp [pairCrossQ]
              rw [h0, zero_add, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
              simp only [pairCrossQ, hne, ↓reduceIte]; ring
            rw [hdiag, hoff]
          have hmul : 2 * y i * (2 * (∑ j : Fin k, 2 * y j * (orbitQ F (u i) (u j) + orbitQ F (u i) (v j))) +
              2 * (∑ j : Fin k, 2 * y j * (orbitQ F (v i) (u j) + orbitQ F (v i) (v j)))) =
              32 * (y i * y i) + 8 * ∑ j : Fin k, pairCrossQ F u v i j * y i * y j := by
            have hlin_sum : 2 * (∑ j : Fin k, 2 * y j * (orbitQ F (u i) (u j) + orbitQ F (u i) (v j))) +
                2 * (∑ j : Fin k, 2 * y j * (orbitQ F (v i) (u j) + orbitQ F (v i) (v j))) =
                2 * (8 * y i + 2 * ∑ j : Fin k, pairCrossQ F u v i j * y j) := by
              linarith [hpair_sum]
            rw [hlin_sum]
            have hfac : 8 * (y i * ∑ j : Fin k, pairCrossQ F u v i j * y j) =
                8 * ∑ j : Fin k, pairCrossQ F u v i j * y i * y j := by
              congr 1; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
            linarith [hfac]
          linarith [hmul]
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hCy_term : ∑ i : Fin k, 4 * y i *
            (Cy (orbitI (u i)) + Cy (orbitJ (u i)) + Cy (orbitI (v i)) + Cy (orbitJ (v i))) =
            4 * nCy := by
          have hrew : ∀ i : Fin k, 4 * y i *
              (Cy (orbitI (u i)) + Cy (orbitJ (u i)) + Cy (orbitI (v i)) + Cy (orbitJ (v i))) =
              4 * ∑ a : Fin 7, pairTouchMat u v a i * y i * Cy a := fun i => by
            have hassoc : Cy (orbitI (u i)) + Cy (orbitJ (u i)) + Cy (orbitI (v i)) + Cy (orbitJ (v i)) =
                (Cy (orbitI (u i)) + Cy (orbitJ (u i))) + (Cy (orbitI (v i)) + Cy (orbitJ (v i))) := by ring
            rw [hassoc, htouch_Cy (u i), htouch_Cy (v i), ← Finset.sum_add_distrib]
            have h1 : 4 * y i * ∑ a : Fin 7,
                ((if orbitTouch a (u i) then (1 : ℤ) else 0) * Cy a +
                 (if orbitTouch a (v i) then (1 : ℤ) else 0) * Cy a) =
                ∑ a : Fin 7, 4 * (pairTouchMat u v a i * y i * Cy a) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              unfold pairTouchMat; ring
            rw [h1, ← Finset.mul_sum]
          simp_rw [hrew, ← Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_mul]; dsimp only [Cy]; ring
        rw [hCy_term]; ring
      rw [h1, h2]; ring
    have hm_eq : F.vPlusMMinusQuad z = 36 * (4 * ny - nCy - 2 * qQuad) := by
      rw [InvolutionFrame.vPlusMMinusQuad, hgram, hquad, hlin]; ring
    have hpsd := p2_vplus_mminus_psd_and_kernel_lift F z
    have hineq : 2 * qQuad ≤ 4 * ny - nCy := by linarith [hpsd.1, hm_eq]
    have hker : 4 * ny - nCy - 2 * qQuad = 0 ↔ ∀ x : Fin 50, F.vPlusMMinusRow z x = 0 := by
      rw [← hpsd.2.2, hm_eq]; omega
    exact ⟨hlin, hm_eq, hineq, hker⟩
  refine ⟨hschur, ?_⟩
  -- `4`-Pair `KG` Corollary (`y = (1, 1, -1, -1)`)
  intro T₁ T₂ hT1 hT2 hinter u v hu hv huv hq h0 h1 h2 h3
  let y : Fin 4 → ℤ := ![1, 1, -1, -1]
  have hy0 : ∑ i : Fin 4, y i = 0 := by simp [Fin.sum_univ_four, y]
  have hspec := hschur hu hv huv hq hy0
  have hineq := hspec.2.2.1
  have hny : ∑ i : Fin 4, y i * y i = 4 := by simp [Fin.sum_univ_four, y]
  have hC_eval : ∀ a : Fin 7, ∑ i : Fin 4, pairTouchMat u v a i * y i =
      2 * ((if a ∈ T₁ then (1 : ℤ) else 0) - (if a ∈ T₂ then (1 : ℤ) else 0)) := fun a => by
    simp only [Fin.sum_univ_four, y, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, pairTouchMat]
    have hc0 := kg_touch_sum_pair_eq_ind hT1 h0 a
    have hc1 := kg_touch_sum_pair_eq_ind hT1 h1 a
    have hc2 := kg_touch_sum_pair_eq_ind hT2 h2 a
    have hc3 := kg_touch_sum_pair_eq_ind hT2 h3 a
    linarith
  have hnCy : ∑ a : Fin 7, (∑ i : Fin 4, pairTouchMat u v a i * y i) ^ 2 = 24 := by
    simp_rw [hC_eval]
    have hpt : ∀ a : Fin 7,
        (2 * ((if a ∈ T₁ then (1 : ℤ) else 0) - (if a ∈ T₂ then (1 : ℤ) else 0))) ^ 2 =
          4 * (if a ∈ T₁ then (1 : ℤ) else 0) + 4 * (if a ∈ T₂ then (1 : ℤ) else 0) -
          8 * (if a ∈ T₁ ∩ T₂ then (1 : ℤ) else 0) := fun a => by
      by_cases h1a : a ∈ T₁ <;> by_cases h2a : a ∈ T₂ <;> simp [h1a, h2a]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hf1 : (Finset.univ : Finset (Fin 7)).filter (fun a => a ∈ T₁) = T₁ := by ext a; simp
    have hf2 : (Finset.univ : Finset (Fin 7)).filter (fun a => a ∈ T₂) = T₂ := by ext a; simp
    have hf12 : (Finset.univ : Finset (Fin 7)).filter (fun a => a ∈ T₁ ∩ T₂) = T₁ ∩ T₂ := by
      ext a; simp
    rw [hf1, hf2, hf12, hT1, hT2, hinter]; norm_num
  have hQ_symm : ∀ i j : Fin 4, pairCrossQ F u v i j = pairCrossQ F u v j i := fun i j => by
    unfold pairCrossQ
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h),
        orbitQ_symm F (u j) (u i), orbitQ_symm F (u j) (v i),
        orbitQ_symm F (v j) (u i), orbitQ_symm F (v j) (v i)]
      ring
  have hqQuad : ∑ i : Fin 4, ∑ j : Fin 4, pairCrossQ F u v i j * y i * y j =
      2 * (pairCrossQ F u v 0 1 + pairCrossQ F u v 2 3 -
        (pairCrossQ F u v 0 2 + pairCrossQ F u v 0 3 +
         pairCrossQ F u v 1 2 + pairCrossQ F u v 1 3)) := by
    simp only [Fin.sum_univ_four, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hd0 : pairCrossQ F u v 0 0 = 0 := by simp [pairCrossQ]
    have hd1 : pairCrossQ F u v 1 1 = 0 := by simp [pairCrossQ]
    have hd2 : pairCrossQ F u v 2 2 = 0 := by simp [pairCrossQ]
    have hd3 : pairCrossQ F u v 3 3 = 0 := by simp [pairCrossQ]
    rw [hd0, hd1, hd2, hd3, hQ_symm 1 0, hQ_symm 2 0, hQ_symm 3 0,
      hQ_symm 2 1, hQ_symm 3 1, hQ_symm 3 2]
    ring
  rw [hny, hnCy, hqQuad] at hineq
  linarith

end FrameKGPairHelpers

end P2KGPairMMinusDefs

end Graphs.Conway99
