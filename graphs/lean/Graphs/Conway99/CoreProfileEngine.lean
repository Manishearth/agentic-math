import Graphs.Conway99.Q3Profile
import Graphs.Conway99.G8915SpectralKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Pure-`ℤ` Core Outer-Profile, Pair-Edge-LP, & `S_±` Spectral Refutation Engine

Provides a reusable, zero-floating-point, zero-`native_decide`, kernel-checked refutation engine
for outer-vertex profiles of ANY `m`-vertex induced core subgraph `H₀ ≅ G[H]` inside **ANY**
Conway-99 graph `G = srg(99, 14, 1, 2)` (no symmetry assumption, no `#L₂(3) = 0` assumption):

1. **Bitmask Core Graph (`maskAdj`, `maskGraph`, `maskToFinset`):**
   Matches the standard upper-triangular atlas encoding (`bit (b*(b-1)/2 + a)` for `a < b`) used by
   `c99_sdp_n9/data` and Wave 36's `mask_to_adj`.
2. **Outer-Profile Realization (`attachSetCore`, `attachClassCore`, `HasCoreOuterProfile`):**
   A core profile specifies `r` pairwise distinct `m`-bit attachment masks `S_0, ..., S_{r-1}`
   with cardinalities `n_0, ..., n_{r-1}` summing to `99 - m`. Because the `r` attachment classes
   are pairwise disjoint subsets of `V \ H` whose sizes sum to `|V \ H| = 99 - m`, realizing
   `|(attachClassCore H e S_a)| = n_a` for all `a < r` automatically forces every outer vertex
   `w ∉ H` into a unique class `C_a`.
3. **Pure-`ℤ` Farkas + `M₋` Spectral-Quotient Soundness (`conway99_coreProfile_refute_sound`,
   `conway99_coreProfile_cert_sound`):**
   For any `CoreProfileCert` specifying `(yDeg, yCn, yRay, vH, vC)`:
   - Every Conway-local forbidden pair `(a, b)` has `dirEdgeCount G C_a C_b = 0`.
   - Every non-forbidden pair `a ≤ b` satisfies `0 ≤ dirEdgeCount G C_a C_b ≤ pairUb(a, b)`.
   - All `r` degree equations and `r * m` core-common-neighbor equations hold identically.
   - `conway99_mminus_psd_and_kernel_lift_int` yields
     `9 * ∑_{a,b} v_C(a) v_C(b) E(a,b) ≤ Q_const(v_H, v_C)`.
   - Combining via pure-`ℤ` linear combination (`yRay = 0` for pure pair-edge LP, `yRay ≥ 1` for
     `M₋` spectral quotient) produces `lhs_ub < rhs_tot → False`.
   - `checkValidOuterProfile` additionally verifies in the kernel that `(S_a, n_a)` satisfies ALL
     `1 + m + C(m, 2)` Conway-99 outer-profile equations and Conway-local extension validity,
     certifying non-vacuity of every refuted profile.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: Fast Kernel Recursion Helpers & Bitmask Core Graphs -/

section BitmaskCore

/-- Fast structural sum `∑_{i=0}^{n-1} f i` over `ℤ` (avoids `Finset` overhead inside `decide`). -/
def sumRange : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

/-- Fast structural sum `∑_{i=0}^{n-1} f i` over `ℕ`. -/
def sumRangeNat : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumRangeNat n f + f n

/-- Fast structural universal check `∀ i < n, p i = true`. -/
def allRange : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allRange n p && p n

/-- Fast structural existential check `∃ i < n, p i = true`. -/
def anyRange : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n + 1, p => anyRange n p || p n

lemma sumRange_eq_fin_sum (n : ℕ) (f : ℕ → ℤ) :
    sumRange n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [sumRange, ih, Fin.sum_univ_castSucc]
    simp

lemma sumRangeNat_eq_fin_sum (n : ℕ) (f : ℕ → ℕ) :
    sumRangeNat n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [sumRangeNat]
  | succ k ih =>
    rw [sumRangeNat, ih, Fin.sum_univ_castSucc]
    simp

lemma allRange_eq_true_iff (n : ℕ) (p : ℕ → Bool) :
    allRange n p = true ↔ ∀ i : Fin n, p i.val = true := by
  induction n with
  | zero =>
    simp [allRange]
  | succ k ih =>
    simp only [allRange, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i
      refine Fin.lastCases ?_ ?_ i
      · simpa using h2
      · intro j; simpa using h1 j
    · intro h
      exact ⟨fun j => by simpa using h j.castSucc, by simpa using h (Fin.last k)⟩

lemma anyRange_eq_true_iff (n : ℕ) (p : ℕ → Bool) :
    anyRange n p = true ↔ ∃ i : Fin n, p i.val = true := by
  induction n with
  | zero =>
    simp [anyRange]
  | succ k ih =>
    simp only [anyRange, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨j, hj⟩ | hk)
      · exact ⟨j.castSucc, by simpa using hj⟩
      · exact ⟨Fin.last k, by simpa using hk⟩
    · rintro ⟨i, hi⟩
      refine Fin.lastCases ?_ ?_ i hi
      · intro h; exact Or.inr (by simpa using h)
      · intro j h; exact Or.inl ⟨j, by simpa using h⟩

lemma sumRangeNat_indicator_eq_filter_card (n : ℕ) (p : ℕ → Bool) :
    sumRangeNat n (fun i => if p i then 1 else 0) =
      (Finset.univ.filter fun i : Fin n => p i.val = true).card := by
  rw [sumRangeNat_eq_fin_sum, Finset.card_filter]

/-- Upper-triangular bitmask adjacency matching `mask_to_adj(n, m)`: bit `b*(b-1)/2 + a` for `a < b`. -/
def maskAdj (adjMask i j : ℕ) : Bool :=
  if i < j then adjMask.testBit (j * (j - 1) / 2 + i)
  else if j < i then adjMask.testBit (i * (i - 1) / 2 + j)
  else false

lemma maskAdj_symm (adjMask i j : ℕ) : maskAdj adjMask i j = maskAdj adjMask j i := by
  unfold maskAdj
  by_cases h1 : i < j
  · have h2 : ¬ j < i := by omega
    simp [h1, h2]
  · by_cases h2 : j < i
    · simp [h1, h2]
    · simp [h1, h2]

lemma maskAdj_irrefl (adjMask i : ℕ) : maskAdj adjMask i i = false := by
  simp [maskAdj]

/-- The `m`-vertex simple graph encoded by atlas bitmask `adjMask`. -/
def maskGraph (m adjMask : ℕ) : SimpleGraph (Fin m) where
  Adj u v := maskAdj adjMask u.val v.val = true
  symm := ⟨fun u v h => by rw [maskAdj_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [maskAdj_irrefl] at h; exact Bool.false_ne_true h⟩

instance (m adjMask : ℕ) : DecidableRel (maskGraph m adjMask).Adj := fun u v => by
  unfold maskGraph; infer_instance

/-- Subset of `Fin m` encoded by an `m`-bit integer mask `mask`. -/
def maskToFinset (m mask : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun u : Fin m => mask.testBit u.val = true

@[simp]
lemma mem_maskToFinset {m mask : ℕ} {u : Fin m} :
    u ∈ maskToFinset m mask ↔ mask.testBit u.val = true := by
  simp [maskToFinset]

lemma maskToFinset_inj_of_lt {m a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m)
    (heq : maskToFinset m a = maskToFinset m b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < m
  · have hmem : (⟨k, hk⟩ : Fin m) ∈ maskToFinset m a ↔ (⟨k, hk⟩ : Fin m) ∈ maskToFinset m b := by
      rw [heq]
    simp only [mem_maskToFinset] at hmem
    cases h1 : a.testBit k <;> cases h2 : b.testBit k <;> simp_all
  · have hpow : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hpow)]

/-- Number of bits `< m` set in `mask`. -/
def popcountM (m mask : ℕ) : ℕ :=
  sumRangeNat m fun u => if mask.testBit u then 1 else 0

/-- Number of common bits `< m` set in both `m1` and `m2`. -/
def interCardM (m m1 m2 : ℕ) : ℕ :=
  sumRangeNat m fun u => if m1.testBit u && m2.testBit u then 1 else 0

/-- Number of neighbors `v < m` of `u` in `maskGraph m adjMask` that lie in `mask`. -/
def nbhdInterCardM (m adjMask u mask : ℕ) : ℕ :=
  sumRangeNat m fun v => if maskAdj adjMask u v && mask.testBit v then 1 else 0

/-- Degree of `u < m` in `maskGraph m adjMask`. -/
def degM (m adjMask u : ℕ) : ℕ :=
  sumRangeNat m fun v => if maskAdj adjMask u v then 1 else 0

/-- Number of common neighbors `< m` of `u` and `v` in `maskGraph m adjMask`. -/
def cnM (m adjMask u v : ℕ) : ℕ :=
  sumRangeNat m fun z => if maskAdj adjMask u z && maskAdj adjMask v z then 1 else 0

lemma popcountM_eq_card (m mask : ℕ) :
    popcountM m mask = (maskToFinset m mask).card := by
  simpa [popcountM, maskToFinset] using
    sumRangeNat_indicator_eq_filter_card m (fun u => mask.testBit u)

lemma interCardM_eq_card (m m1 m2 : ℕ) :
    interCardM m m1 m2 = (maskToFinset m m1 ∩ maskToFinset m m2).card := by
  rw [interCardM, sumRangeNat_indicator_eq_filter_card]
  congr 1; ext u; simp [maskToFinset]

lemma nbhdInterCardM_eq_card (m adjMask : ℕ) (u : Fin m) (mask : ℕ) :
    nbhdInterCardM m adjMask u.val mask =
      ((maskGraph m adjMask).neighborFinset u ∩ maskToFinset m mask).card := by
  rw [nbhdInterCardM, sumRangeNat_indicator_eq_filter_card]
  congr 1; ext v
  rw [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, mem_maskToFinset]
  simp [maskGraph]

end BitmaskCore

/-! ### Section 2: Certificate Structure & Decidable Pure-`ℤ` Verifier -/

section CertDefs

/-- Pure-`ℤ` outer-profile refutation certificate for an `m`-vertex core graph `maskGraph m adjMask`
in Conway-99. Supports both pure pair-edge LP (`yRay = 0`) and `1`-ray `M₋` spectral-quotient
refutations (`yRay ≥ 1`). -/
structure CoreProfileCert where
  m : ℕ
  adjMask : ℕ
  sMasks : List ℕ
  nAct : List ℕ
  yDeg : List ℤ
  yCn : List (List ℤ)
  yRay : ℕ
  vH : List ℤ
  vC : List ℤ

/-- Conway-local forbidden pair check for outer attachment classes `(a, b)` with masks `(Sa, Sb)`
and cardinality `na` of class `a`. -/
def CoreProfileCert.isForbPair (m adjMask a b Sa Sb na : ℕ) : Bool :=
  (2 ≤ interCardM m Sa Sb) ||
  (a == b && na ≤ 1) ||
  anyRange m fun u =>
    ((if Sa.testBit u then 1 else 2) < nbhdInterCardM m adjMask u Sa + (if Sb.testBit u then 1 else 0)) ||
    ((if Sb.testBit u then 1 else 2) < nbhdInterCardM m adjMask u Sb + (if Sa.testBit u then 1 else 0))

/-- Conway-local directed edge-count upper bound `ub(a, b)` for non-forbidden pair `a ≤ b`. -/
def CoreProfileCert.pairUb (a b Sa Sb na nb m : ℕ) : ℕ :=
  if a == b then (if Sa == 0 then na * (na - 1) else na)
  else (if interCardM m Sa Sb == 1 then min na nb else na * nb)

/-- Pure-`ℤ` constant part `Q_const(v_H, v_C)` of `9 (3 ∑ f² - fᵀ A f) + (∑ f)²`. -/
def CoreProfileCert.qConst (c : CoreProfileCert) : ℤ :=
  let r := c.sMasks.length
  let sDiag : ℤ :=
    sumRange c.m (fun u => let x := c.vH.getD u 0; x * x) +
    sumRange r (fun a => let x := c.vC.getD a 0; (c.nAct.getD a 0 : ℤ) * (x * x))
  let sSum : ℤ :=
    sumRange c.m (fun u => c.vH.getD u 0) +
    sumRange r (fun a => (c.nAct.getD a 0 : ℤ) * c.vC.getD a 0)
  let sAHH : ℤ :=
    sumRange c.m fun u => sumRange c.m fun w =>
      if maskAdj c.adjMask u w then c.vH.getD u 0 * c.vH.getD w 0 else 0
  let sAHC : ℤ :=
    sumRange r fun a =>
      (c.nAct.getD a 0 : ℤ) * c.vC.getD a 0 *
        sumRange c.m fun u => if (c.sMasks.getD a 0).testBit u then c.vH.getD u 0 else 0
  27 * sDiag + sSum * sSum - 9 * (sAHH + 2 * sAHC)

/-- Fast masked dot product returning `0` immediately when `xs` is empty. -/
def CoreProfileCert.dotMask (m mask : ℕ) (xs : List ℤ) : ℤ :=
  match xs with
  | [] => 0
  | _ :: _ => sumRange m fun u => if mask.testBit u then xs.getD u 0 else 0

/-- Pure-`ℤ` weighted right-hand side `RHS_eq = y_deg · b_deg + y_cn · b_cn`
(short-circuiting zero multipliers so sparse LP certificates avoid `popcountM`/`nbhdInterCardM`). -/
def CoreProfileCert.rhsEq (c : CoreProfileCert) : ℤ :=
  let r := c.sMasks.length
  sumRange r fun a =>
    let Sa := c.sMasks.getD a 0
    let na : ℤ := (c.nAct.getD a 0 : ℤ)
    let ydA := c.yDeg.getD a 0
    let tDeg : ℤ := if ydA == 0 then 0 else ydA * (na * (14 - (popcountM c.m Sa : ℤ)))
    let ycA := c.yCn.getD a []
    let tCn : ℤ :=
      match ycA with
      | [] => 0
      | _ :: _ =>
        sumRange c.m fun u =>
          let yv := ycA.getD u 0
          if yv == 0 then 0
          else yv * (na * ((if Sa.testBit u then (1 : ℤ) else 2) - (nbhdInterCardM c.m c.adjMask u Sa : ℤ)))
    tDeg + tCn

/-- Pure-`ℤ` dual upper bound `∑_{a ≤ b, ¬forb} max(coeff_eq - 9 yRay c_ray, 0) * ub(a, b)`
(checking `0 < coeff` BEFORE `isForbPair`/`pairUb` and skipping `yRay = 0` spectral terms). -/
def CoreProfileCert.lhsUb (c : CoreProfileCert) : ℤ :=
  let r := c.sMasks.length
  let rayOn := c.yRay != 0
  let yRayZ : ℤ := (c.yRay : ℤ)
  sumRange r fun a =>
    let Sa := c.sMasks.getD a 0
    let na := c.nAct.getD a 0
    let ydA := c.yDeg.getD a 0
    let ycA := c.yCn.getD a []
    let vA := if rayOn then c.vC.getD a 0 else 0
    sumRange r fun b =>
      if a ≤ b then
        let Sb := c.sMasks.getD b 0
        let coeff : ℤ :=
          if a == b then
            let cEq := ydA + CoreProfileCert.dotMask c.m Sa ycA
            if rayOn then cEq - 9 * yRayZ * (vA * vA) else cEq
          else
            let ydB := c.yDeg.getD b 0
            let ycB := c.yCn.getD b []
            let cEq := ydA + ydB +
              CoreProfileCert.dotMask c.m Sb ycA +
              CoreProfileCert.dotMask c.m Sa ycB
            if rayOn then cEq - 9 * yRayZ * (2 * (vA * c.vC.getD b 0)) else cEq
        if 0 < coeff then
          if CoreProfileCert.isForbPair c.m c.adjMask a b Sa Sb na then 0
          else coeff * (CoreProfileCert.pairUb a b Sa Sb na (c.nAct.getD b 0) c.m : ℤ)
        else 0
      else 0

/-- Decidable check that `c` encodes a valid refutation certificate (sufficient for impossibility). -/
def CoreProfileCert.checkRefute (c : CoreProfileCert) : Bool :=
  let r := c.sMasks.length
  let rhsTot : ℤ := if c.yRay == 0 then c.rhsEq else c.rhsEq - (c.yRay : ℤ) * c.qConst
  (c.m ≤ 99) &&
  (c.nAct.length == r) &&
  (allRange r fun a => c.sMasks.getD a 0 < 2 ^ c.m) &&
  (allRange r fun a => allRange r fun b => a == b || (c.sMasks.getD a 0 != c.sMasks.getD b 0)) &&
  (sumRangeNat r (fun a => c.nAct.getD a 0) == 99 - c.m) &&
  decide (c.lhsUb < rhsTot)

/-- Decidable non-vacuity check: verifies `(c.sMasks, c.nAct)` is a genuine positive integer
Conway-99 outer profile of `maskGraph c.m c.adjMask` satisfying every Conway-local extension rule
and all `1 + m + C(m, 2)` outer degree & pair-common-neighbor linear equations. -/
def CoreProfileCert.checkValidOuterProfile (c : CoreProfileCert) : Bool :=
  let r := c.sMasks.length
  (c.m ≤ 99) &&
  (c.nAct.length == r) &&
  (allRange r fun a => c.sMasks.getD a 0 < 2 ^ c.m) &&
  (allRange r fun a => 0 < c.nAct.getD a 0) &&
  (allRange r fun a => allRange r fun b => a == b || (c.sMasks.getD a 0 != c.sMasks.getD b 0)) &&
  (sumRangeNat r (fun a => c.nAct.getD a 0) == 99 - c.m) &&
  -- Every active attachment set S_a is Conway-local valid
  (allRange r fun a =>
    let Sa := c.sMasks.getD a 0
    (allRange c.m fun u => allRange c.m fun v =>
      !(u < v && Sa.testBit u && Sa.testBit v) ||
      (cnM c.m c.adjMask u v < if maskAdj c.adjMask u v then 1 else 2)) &&
    (allRange c.m fun u =>
      !Sa.testBit u || (nbhdInterCardM c.m c.adjMask u Sa ≤ 1))) &&
  -- All m outer degree equations: ∑_{a : u ∈ S_a} n_a = 14 - deg_H(u)
  (allRange c.m fun u =>
    degM c.m c.adjMask u ≤ 14 &&
    sumRangeNat r (fun a => if (c.sMasks.getD a 0).testBit u then c.nAct.getD a 0 else 0) ==
      14 - degM c.m c.adjMask u) &&
  -- All C(m, 2) outer common-neighbor equations
  (allRange c.m fun u => allRange c.m fun v =>
    !(u < v) ||
    (cnM c.m c.adjMask u v ≤ (if maskAdj c.adjMask u v then 1 else 2) &&
     sumRangeNat r (fun a =>
       if (c.sMasks.getD a 0).testBit u && (c.sMasks.getD a 0).testBit v
       then c.nAct.getD a 0 else 0) ==
       (if maskAdj c.adjMask u v then 1 else 2) - cnM c.m c.adjMask u v))

/-- Full certificate check: genuine valid outer profile AND strict pure-`ℤ` Farkas/spectral refutation. -/
def CoreProfileCert.checkCert (c : CoreProfileCert) : Bool :=
  c.checkValidOuterProfile && c.checkRefute

end CertDefs

/-! ### Section 3: Outer-Profile Realization & Master Soundness Proof -/

section Soundness

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Attachment subset `attachSetCore e w ⊆ Fin m` of `w : V` to an induced core `H ≅ H₀`. -/
def attachSetCore {m : ℕ} {H₀ : SimpleGraph (Fin m)} {H : Finset V}
    (e : H₀ ≃g G.induce (H : Set V)) (w : V) : Finset (Fin m) :=
  Finset.univ.filter fun u : Fin m => G.Adj w (e u).1

/-- Outer attachment class `{w ∈ V \ H | attachSetCore e w = S}`. -/
def attachClassCore {m : ℕ} {H₀ : SimpleGraph (Fin m)} (H : Finset V)
    (e : H₀ ≃g G.induce (H : Set V)) (S : Finset (Fin m)) : Finset V :=
  (Finset.univ \ H).filter fun w : V => attachSetCore e w = S

/-- Predicate asserting that an induced copy `e : maskGraph c.m c.adjMask ≃g G.induce H` realizes
the exact outer-profile cardinalities `(c.sMasks, c.nAct)`. -/
def HasCoreOuterProfile (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (c : CoreProfileCert)
    (e : maskGraph c.m c.adjMask ≃g G.induce (H : Set V)) : Prop :=
  ∀ a : Fin c.sMasks.length,
    (attachClassCore H e (maskToFinset c.m (c.sMasks.getD a.val 0))).card = c.nAct.getD a.val 0

private lemma attachSetCore_card_eq {m : ℕ} {H₀ : SimpleGraph (Fin m)} {H : Finset V}
    (e : H₀ ≃g G.induce (H : Set V)) (w : V) :
    (attachSetCore e w).card = (G.neighborFinset w ∩ H).card := by
  refine Finset.card_bij (fun u _ => (e u).1) ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hu).2, (e u).2⟩
  · intro u₁ _ u₂ _ h
    exact e.injective (Subtype.ext h)
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hAdj, hxH⟩
    refine ⟨e.symm ⟨x, hxH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hAdj

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma core_H_card_eq {m : ℕ} {H₀ : SimpleGraph (Fin m)} {H : Finset V}
    (e : H₀ ≃g G.induce (H : Set V)) : H.card = m := by
  have h1 := Fintype.card_congr e.toEquiv
  simpa using h1.symm

omit [Fintype V] [DecidableRel G.Adj] in
private lemma core_H_eq_image {m : ℕ} {H₀ : SimpleGraph (Fin m)} {H : Finset V}
    (e : H₀ ≃g G.induce (H : Set V)) :
    H = Finset.univ.image fun u : Fin m => (e u).1 := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
  · rintro ⟨u, rfl⟩; exact (e u).2

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma core_val_inj {m : ℕ} {H₀ : SimpleGraph (Fin m)} {H : Finset V}
    (e : H₀ ≃g G.induce (H : Set V)) :
    Function.Injective fun u : Fin m => (e u).1 :=
  fun _ _ h => e.injective (Subtype.ext h)

private lemma core_dirEdgeCount_comm (A B : Finset V) :
    dirEdgeCount G A B = dirEdgeCount G B A := by
  dsimp only [dirEdgeCount]
  have h1 : ∀ x ∈ A, (G.neighborFinset x ∩ B).card = ∑ y ∈ B, if G.Adj x y then 1 else 0 :=
    fun x _ => by rw [Finset.sum_boole]; congr 1; ext y; simp [SimpleGraph.mem_neighborFinset, and_comm]
  have h2 : ∀ y ∈ B, (G.neighborFinset y ∩ A).card = ∑ x ∈ A, if G.Adj x y then 1 else 0 :=
    fun y _ => by rw [Finset.sum_boole]; congr 1; ext x; simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y hy => (h2 y hy).symm

private lemma core_mem_attachClass_adj {m adjMask : ℕ} {H : Finset V}
    (e : maskGraph m adjMask ≃g G.induce (H : Set V)) {S : ℕ} {w : V}
    (hw : w ∈ attachClassCore H e (maskToFinset m S)) (u : Fin m) :
    G.Adj w (e u).1 ↔ S.testBit u.val = true := by
  have hS := (Finset.mem_filter.mp hw).2
  have : u ∈ attachSetCore e w ↔ u ∈ maskToFinset m S := by rw [hS]
  simpa [attachSetCore, mem_maskToFinset] using this

private lemma core_nbhd_inter_H_card {m adjMask : ℕ} {H : Finset V}
    (e : maskGraph m adjMask ≃g G.induce (H : Set V)) {S : ℕ} {w : V}
    (hw : w ∈ attachClassCore H e (maskToFinset m S)) (u : Fin m) :
    ((G.neighborFinset w ∩ G.neighborFinset (e u).1) ∩ H).card =
      nbhdInterCardM m adjMask u.val S := by
  rw [nbhdInterCardM_eq_card]
  refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hwn, hxH⟩
    rcases Finset.mem_inter.mp hwn with ⟨hwx, hux⟩
    refine Finset.mem_inter.mpr ⟨?_, ?_⟩
    · rw [SimpleGraph.mem_neighborFinset]
      have hGadj : G.Adj (e u).1 (e (e.symm ⟨x, hxH⟩)).1 := by
        simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hux
      exact e.map_rel_iff.mp hGadj
    · rw [mem_maskToFinset, ← core_mem_attachClass_adj e hw]
      simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hwx
  · intro x₁ hx₁ x₂ hx₂ h
    have := congrArg (fun z => (e z).1) h
    simpa using this
  · intro v hv
    rcases Finset.mem_inter.mp hv with ⟨huv, hvS⟩
    have huv' : G.Adj (e u).1 (e v).1 :=
      e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp huv)
    have hwv' : G.Adj w (e v).1 :=
      (core_mem_attachClass_adj e hw v).mpr (mem_maskToFinset.mp hvS)
    refine ⟨(e v).1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hwv',
       (SimpleGraph.mem_neighborFinset G _ _).mpr huv'⟩, (e v).2⟩, by simp⟩

private lemma core_forbPair_dirEdgeCount_zero (hG : IsConway99 G) {m adjMask : ℕ} {H : Finset V}
    (e : maskGraph m adjMask ≃g G.induce (H : Set V)) {a b Sa Sb na : ℕ}
    (hforb : CoreProfileCert.isForbPair m adjMask a b Sa Sb na = true)
    (hab_eq : a = b → Sa = Sb)
    (hCa : (attachClassCore H e (maskToFinset m Sa)).card = na) :
    dirEdgeCount G (attachClassCore H e (maskToFinset m Sa))
      (attachClassCore H e (maskToFinset m Sb)) = 0 := by
  let Ca := attachClassCore H e (maskToFinset m Sa)
  let Cb := attachClassCore H e (maskToFinset m Sb)
  refine Finset.sum_eq_zero fun x hx => Finset.card_eq_zero.mpr
    (Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
  rcases Finset.mem_inter.mp hy with ⟨hxy, hyCb⟩
  have hadj : G.Adj x y := (SimpleGraph.mem_neighborFinset G _ _).mp hxy
  simp only [CoreProfileCert.isForbPair, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, anyRange_eq_true_iff] at hforb
  rcases hforb with (hinter | ⟨hab, hna⟩) | ⟨u, hu⟩
  · -- Case 1: `|Sa ∩ Sb| ≥ 2` violates `λ = 1` on `x ~ y`
    rw [interCardM_eq_card] at hinter
    have hsub : (maskToFinset m Sa ∩ maskToFinset m Sb).image (fun u : Fin m => (e u).1) ⊆
        G.neighborFinset x ∩ G.neighborFinset y := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨u, huI, rfl⟩
      rcases Finset.mem_inter.mp huI with ⟨huA, huB⟩
      exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr ((core_mem_attachClass_adj e hx u).mpr (mem_maskToFinset.mp huA)),
         (SimpleGraph.mem_neighborFinset G _ _).mpr ((core_mem_attachClass_adj e hyCb u).mpr (mem_maskToFinset.mp huB))⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (core_val_inj e), hG.srg.adj_common hadj] at hle
    omega
  · -- Case 2: `a = b ∧ na ≤ 1` contradicts `x ≠ y` in `Ca`
    have hSab : Sa = Sb := hab_eq hab
    have hyCa : y ∈ Ca := by dsimp only [Ca, Cb] at hyCb ⊢; rwa [hSab]
    have hne : x ≠ y := G.ne_of_adj hadj
    have hsub : ({x, y} : Finset V) ⊆ Ca := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hle
    change Ca.card = na at hCa
    omega
  · -- Case 3: core vertex `u` violates `cn(x, e u)` or `cn(y, e u)`
    rcases hu with huA | huB
    · have hne : x ≠ (e u).1 := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 (h ▸ (e u).2)
      have hcn_eq : (G.neighborFinset x ∩ G.neighborFinset (e u).1).card =
          if Sa.testBit u.val then 1 else 2 := by
        by_cases hbit : Sa.testBit u.val = true
        · rw [ite_eq_left hbit, hG.srg.adj_common ((core_mem_attachClass_adj e hx u).mpr hbit)]
        · rw [ite_eq_right hbit, hG.srg.nonadj_common hne
            (fun h => hbit ((core_mem_attachClass_adj e hx u).mp h))]
      have hinH := core_nbhd_inter_H_card e hx u
      have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset x ∩ G.neighborFinset (e u).1) H
      by_cases hbu : Sb.testBit u.val = true
      · rw [ite_eq_left hbu] at huA
        have hy_out : y ∈ (G.neighborFinset x ∩ G.neighborFinset (e u).1) \ H :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
            ⟨hxy, (SimpleGraph.mem_neighborFinset G _ _).mpr
              ((core_mem_attachClass_adj e hyCb u).mpr hbu).symm⟩,
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyCb).1).2⟩
        have hpos : 1 ≤ ((G.neighborFinset x ∩ G.neighborFinset (e u).1) \ H).card :=
          Finset.card_pos.mpr ⟨y, hy_out⟩
        omega
      · rw [ite_eq_right hbu] at huA; omega
    · have hne : y ≠ (e u).1 := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyCb).1).2 (h ▸ (e u).2)
      have hcn_eq : (G.neighborFinset y ∩ G.neighborFinset (e u).1).card =
          if Sb.testBit u.val then 1 else 2 := by
        by_cases hbit : Sb.testBit u.val = true
        · rw [ite_eq_left hbit, hG.srg.adj_common ((core_mem_attachClass_adj e hyCb u).mpr hbit)]
        · rw [ite_eq_right hbit, hG.srg.nonadj_common hne
            (fun h => hbit ((core_mem_attachClass_adj e hyCb u).mp h))]
      have hinH := core_nbhd_inter_H_card e hyCb u
      have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset y ∩ G.neighborFinset (e u).1) H
      by_cases hau : Sa.testBit u.val = true
      · rw [ite_eq_left hau] at huB
        have hx_out : x ∈ (G.neighborFinset y ∩ G.neighborFinset (e u).1) \ H :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj.symm,
             (SimpleGraph.mem_neighborFinset G _ _).mpr
               ((core_mem_attachClass_adj e hx u).mpr hau).symm⟩,
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2⟩
        have hpos : 1 ≤ ((G.neighborFinset y ∩ G.neighborFinset (e u).1) \ H).card :=
          Finset.card_pos.mpr ⟨x, hx_out⟩
        omega
      · rw [ite_eq_right hau] at huB; omega

private lemma core_dirEdgeCount_le_card_of_shared_bit (hG : IsConway99 G) {m adjMask : ℕ}
    {H : Finset V} (e : maskGraph m adjMask ≃g G.induce (H : Set V)) {Sa Sb : ℕ}
    (u : Fin m) (huA : Sa.testBit u.val = true) (huB : Sb.testBit u.val = true) :
    dirEdgeCount G (attachClassCore H e (maskToFinset m Sa))
      (attachClassCore H e (maskToFinset m Sb)) ≤
      (attachClassCore H e (maskToFinset m Sa)).card := by
  let Ca := attachClassCore H e (maskToFinset m Sa)
  let Cb := attachClassCore H e (maskToFinset m Sb)
  calc dirEdgeCount G Ca Cb
      ≤ ∑ _x ∈ Ca, 1 := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hsub : G.neighborFinset x ∩ Cb ⊆ G.neighborFinset x ∩ G.neighborFinset (e u).1 := by
          intro y hy
          rcases Finset.mem_inter.mp hy with ⟨hxy, hyCb⟩
          exact Finset.mem_inter.mpr ⟨hxy, (SimpleGraph.mem_neighborFinset G _ _).mpr
            ((core_mem_attachClass_adj e hyCb u).mpr huB).symm⟩
        calc (G.neighborFinset x ∩ Cb).card
            ≤ (G.neighborFinset x ∩ G.neighborFinset (e u).1).card := Finset.card_le_card hsub
          _ = 1 := hG.srg.adj_common ((core_mem_attachClass_adj e hx u).mpr huA)
    _ = Ca.card := by simp

private lemma core_pairUb_le (hG : IsConway99 G) {m adjMask : ℕ} {H : Finset V}
    (e : maskGraph m adjMask ≃g G.induce (H : Set V)) {a b Sa Sb na nb : ℕ}
    (hab_eq : a = b → Sa = Sb)
    (hSa_lt : Sa < 2 ^ m)
    (hCa : (attachClassCore H e (maskToFinset m Sa)).card = na)
    (hCb : (attachClassCore H e (maskToFinset m Sb)).card = nb) :
    dirEdgeCount G (attachClassCore H e (maskToFinset m Sa))
      (attachClassCore H e (maskToFinset m Sb)) ≤
      CoreProfileCert.pairUb a b Sa Sb na nb m := by
  let Ca := attachClassCore H e (maskToFinset m Sa)
  let Cb := attachClassCore H e (maskToFinset m Sb)
  dsimp only [CoreProfileCert.pairUb]
  by_cases hab : a = b
  · rw [ite_eq_left (beq_iff_eq.mpr hab)]
    have hSab : Sa = Sb := hab_eq hab
    subst hSab
    by_cases hSa0 : Sa = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hSa0)]
      calc dirEdgeCount G Ca Ca
          ≤ ∑ _x ∈ Ca, (na - 1) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hsub : G.neighborFinset x ∩ Ca ⊆ Ca.erase x := by
              intro y hy
              rcases Finset.mem_inter.mp hy with ⟨hxy, hyCa⟩
              exact Finset.mem_erase.mpr
                ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G _ _).mp hxy)).symm, hyCa⟩
            calc (G.neighborFinset x ∩ Ca).card
                ≤ (Ca.erase x).card := Finset.card_le_card hsub
              _ = na - 1 := by rw [Finset.card_erase_of_mem hx, hCa]
        _ = na * (na - 1) := by rw [Finset.sum_const, smul_eq_mul, hCa]
    · rw [ite_eq_right (by simpa [beq_iff_eq] using hSa0)]
      have hne : (maskToFinset m Sa).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : maskToFinset m 0 = ∅ := by ext u; simp [maskToFinset]
        exact hSa0 (maskToFinset_inj_of_lt hSa_lt (Nat.pos_of_ne_zero (by positivity)) (hemp.trans h0.symm))
      obtain ⟨u, hu⟩ := hne
      have hbit := mem_maskToFinset.mp hu
      calc dirEdgeCount G Ca Ca
          ≤ Ca.card := core_dirEdgeCount_le_card_of_shared_bit hG e u hbit hbit
        _ = na := hCa
  · rw [ite_eq_right (by simpa [beq_iff_eq] using hab)]
    by_cases hinter : interCardM m Sa Sb = 1
    · rw [ite_eq_left (beq_iff_eq.mpr hinter)]
      rw [interCardM_eq_card] at hinter
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (maskToFinset m Sa ∩ maskToFinset m Sb).card)
      rcases Finset.mem_inter.mp hu with ⟨huA, huB⟩
      have hbitA := mem_maskToFinset.mp huA
      have hbitB := mem_maskToFinset.mp huB
      refine le_min ?_ ?_
      · calc dirEdgeCount G Ca Cb
            ≤ Ca.card := core_dirEdgeCount_le_card_of_shared_bit hG e u hbitA hbitB
          _ = na := hCa
      · rw [core_dirEdgeCount_comm]
        calc dirEdgeCount G Cb Ca
            ≤ Cb.card := core_dirEdgeCount_le_card_of_shared_bit hG e u hbitB hbitA
          _ = nb := hCb
    · rw [ite_eq_right (by simpa [beq_iff_eq] using hinter)]
      calc dirEdgeCount G Ca Cb
          ≤ ∑ _x ∈ Ca, nb := by
            refine Finset.sum_le_sum fun x _ => ?_
            calc (G.neighborFinset x ∩ Cb).card
                ≤ Cb.card := Finset.card_le_card Finset.inter_subset_right
              _ = nb := hCb
        _ = na * nb := by rw [Finset.sum_const, smul_eq_mul, hCa]

private lemma sum_symm_upper_tri {r : ℕ} (F E : Fin r → Fin r → ℤ)
    (hE : ∀ a b : Fin r, E a b = E b a) :
    ∑ a : Fin r, ∑ b : Fin r, F a b * E a b =
      ∑ a : Fin r, ∑ b : Fin r,
        if a.val ≤ b.val then (if a.val = b.val then F a a else F a b + F b a) * E a b else 0 := by
  have hsplit : ∀ a : Fin r, ∑ b : Fin r, F a b * E a b =
      (∑ b : Fin r, if a.val = b.val then F a b * E a b else 0) +
      (∑ b : Fin r, if a.val < b.val then F a b * E a b else 0) +
      (∑ b : Fin r, if b.val < a.val then F a b * E a b else 0) := by
    intro a
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · have hne : a.val ≠ b.val := ne_of_lt hlt
      have hngt : ¬ b.val < a.val := not_lt.mpr (le_of_lt hlt)
      simp [hne, hlt, hngt]
    · simp [heq]
    · have hne : a.val ≠ b.val := ne_of_gt hgt
      have hnlt : ¬ a.val < b.val := not_lt.mpr (le_of_lt hgt)
      simp [hne, hnlt, hgt]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ a : Fin r, ∑ b : Fin r, if b.val < a.val then F a b * E a b else 0) =
      ∑ a : Fin r, ∑ b : Fin r, if a.val < b.val then F b a * E a b else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : a.val < b.val <;> simp [h, hE b a]
  rw [hswap]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a.val b.val with hlt | heq | hgt
  · have hle : a.val ≤ b.val := le_of_lt hlt
    have hne : a.val ≠ b.val := ne_of_lt hlt
    simp [hlt, hle, hne]; ring
  · have hab : a = b := Fin.ext heq
    subst hab
    simp
  · have hnle : ¬ a.val ≤ b.val := not_le.mpr hgt
    have hne : a.val ≠ b.val := ne_of_gt hgt
    have hnlt : ¬ a.val < b.val := not_lt.mpr (le_of_lt hgt)
    simp [hnle, hne, hnlt]

/-- **Master Soundness Theorem (`conway99_coreProfile_refute_sound`):**
For **ANY** Conway-99 graph `G = srg(99, 14, 1, 2)`, **ANY** `CoreProfileCert` `c` passing
`c.checkRefute = true`, and **ANY** induced copy `e : maskGraph c.m c.adjMask ≃g G.induce H`,
the outer profile `(c.sMasks, c.nAct)` is **unconditionally impossible** (`¬ HasCoreOuterProfile G H c e`). -/
theorem conway99_coreProfile_refute_sound (hG : IsConway99 G) (c : CoreProfileCert)
    (hchk : c.checkRefute = true) {H : Finset V}
    (e : maskGraph c.m c.adjMask ≃g G.induce (H : Set V)) :
    ¬ HasCoreOuterProfile G H c e := by
  intro hprof
  let r := c.sMasks.length
  -- 1. Unpack the boolean checks from `c.checkRefute = true`
  simp only [CoreProfileCert.checkRefute, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    allRange_eq_true_iff, Bool.or_eq_true, bne_iff_ne] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hm_le, _hn_len⟩, hs_lt⟩, hs_nodup⟩, hsum_n⟩, hstrict⟩
  let S : Fin r → ℕ := fun a => c.sMasks.getD a.val 0
  let n : Fin r → ℕ := fun a => c.nAct.getD a.val 0
  let C : Fin r → Finset V := fun a => attachClassCore H e (maskToFinset c.m (S a))
  have hC_card : ∀ a : Fin r, (C a).card = n a := fun a => hprof a
  have hS_inj : ∀ a b : Fin r, a ≠ b → S a ≠ S b := by
    intro a b hab
    have h := hs_nodup a b
    rcases h with h1 | h2
    · exact absurd (Fin.ext h1) hab
    · exact h2
  have hC_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)) C := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun w hwA hwB => ?_
    have hA := (Finset.mem_filter.mp hwA).2
    have hB := (Finset.mem_filter.mp hwB).2
    exact hS_inj a b hab (maskToFinset_inj_of_lt (hs_lt a) (hs_lt b) (hA.symm.trans hB))
  -- 2. Partition `Finset.univ \ H = ⋃_a C a` and `Finset.univ = H ∪ ⋃_a C a`
  have hsub_out : Finset.univ.biUnion C ⊆ Finset.univ \ H := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨a, _, hwa⟩
    exact (Finset.mem_filter.mp hwa).1
  have hcard_biUnion : (Finset.univ.biUnion C).card = 99 - c.m := by
    rw [Finset.card_biUnion hC_disj]
    calc ∑ a : Fin r, (C a).card
        = ∑ a : Fin r, n a := Finset.sum_congr rfl fun a _ => hC_card a
      _ = sumRangeNat r (fun a => c.nAct.getD a 0) :=
          (sumRangeNat_eq_fin_sum r (fun a => c.nAct.getD a 0)).symm
      _ = 99 - c.m := hsum_n
  have hcard_out : (Finset.univ \ H).card = 99 - c.m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ, hG.card_eq,
      core_H_card_eq e]
  have hout_eq : Finset.univ \ H = Finset.univ.biUnion C :=
    (Finset.eq_of_subset_of_card_le hsub_out (by omega)).symm
  have hH_disj_C : ∀ a : Fin r, Disjoint H (C a) := fun a =>
    Finset.disjoint_right.mpr fun w hw => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
  have hH_disj_biUnion : Disjoint H (Finset.univ.biUnion C) := by
    rw [← hout_eq]; exact Finset.disjoint_sdiff
  have huniv_eq : (Finset.univ : Finset V) = H ∪ Finset.univ.biUnion C := by
    rw [← hout_eq, Finset.union_sdiff_of_subset (Finset.subset_univ H)]
  -- 3. Directed edge matrix `E a b = dirEdgeCount G (C a) (C b)` (symmetric, non-negative)
  let E : Fin r → Fin r → ℤ := fun a b => (dirEdgeCount G (C a) (C b) : ℤ)
  have hE_symm : ∀ a b : Fin r, E a b = E b a := fun a b => by
    dsimp only [E]; rw [core_dirEdgeCount_comm]
  -- 4. Degree equations: `∑ b, E a b = n a * (14 - popcountM c.m (S a))`
  have hdeg_eq : ∀ a : Fin r,
      ∑ b : Fin r, E a b = (n a : ℤ) * (14 - (popcountM c.m (S a) : ℤ)) := by
    intro a
    have hnat : ∑ b : Fin r, dirEdgeCount G (C a) (C b) =
        n a * (14 - popcountM c.m (S a)) := by
      dsimp only [dirEdgeCount]
      rw [Finset.sum_comm]
      have hinner : ∀ x ∈ C a, (∑ b : Fin r, (G.neighborFinset x ∩ C b).card) =
          14 - popcountM c.m (S a) := by
        intro x hx
        have hdisj_x : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r)) : Set (Fin r))
            (fun b => G.neighborFinset x ∩ C b) := fun b₁ _ b₂ _ hb =>
          (hC_disj (Finset.mem_univ b₁) (Finset.mem_univ b₂) hb).mono
            Finset.inter_subset_right Finset.inter_subset_right
        rw [← Finset.card_biUnion hdisj_x]
        have heq_sdiff : Finset.univ.biUnion (fun b : Fin r => G.neighborFinset x ∩ C b) =
            G.neighborFinset x \ H := by
          ext y
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
            Finset.mem_sdiff]
          constructor
          · rintro ⟨b, hxy, hyb⟩
            exact ⟨hxy, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyb).1).2⟩
          · rintro ⟨hxy, hyH⟩
            have hy_out : y ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyH⟩
            rw [hout_eq] at hy_out
            rcases Finset.mem_biUnion.mp hy_out with ⟨b, _, hyb⟩
            exact ⟨b, hxy, hyb⟩
        rw [heq_sdiff]
        have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset x) H
        have hinH : (G.neighborFinset x ∩ H).card = popcountM c.m (S a) := by
          rw [← attachSetCore_card_eq e x, (Finset.mem_filter.mp hx).2, popcountM_eq_card]
        rw [hG.srg.deg x, hinH] at hsplit
        omega
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hC_card a]
    -- Also show `popcountM c.m (S a) ≤ 14` whenever `n a > 0`, so Nat cast matches Int sub!
    by_cases hna0 : n a = 0
    · have hCa0 : C a = ∅ := Finset.card_eq_zero.mp (by rw [hC_card a, hna0])
      have hL0 : ∑ b : Fin r, E a b = 0 := Finset.sum_eq_zero fun b _ => by
        simp [E, dirEdgeCount, hCa0]
      rw [hL0, hna0]; simp
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hC_card a]; omega : 0 < (C a).card)
      have hpop_le : popcountM c.m (S a) ≤ 14 := by
        rw [popcountM_eq_card, ← (Finset.mem_filter.mp hx).2, attachSetCore_card_eq e x]
        calc (G.neighborFinset x ∩ H).card
            ≤ (G.neighborFinset x).card := Finset.card_le_card Finset.inter_subset_left
          _ = 14 := hG.srg.deg x
      have hcast := congrArg (Nat.cast : ℕ → ℤ) hnat
      push_cast [hpop_le] at hcast
      simpa [E] using hcast
  -- 5. Core common-neighbor equations: `∑_{b : u ∈ S b} E a b = n a * (tgt - nbhdInter)`
  have hcn_eq : ∀ (a : Fin r) (u : Fin c.m),
      (∑ b : Fin r, if (S b).testBit u.val then E a b else 0) =
        (n a : ℤ) * ((if (S a).testBit u.val then (1 : ℤ) else 2) -
          (nbhdInterCardM c.m c.adjMask u.val (S a) : ℤ)) := by
    intro a u
    by_cases hna0 : n a = 0
    · have hCa0 : C a = ∅ := Finset.card_eq_zero.mp (by rw [hC_card a, hna0])
      have hL0 : (∑ b : Fin r, if (S b).testBit u.val then E a b else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [E, dirEdgeCount, hCa0]
      rw [hL0, hna0]; simp
    · obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by rw [hC_card a]; omega : 0 < (C a).card)
      have hpt : ∀ x ∈ C a,
          (∑ b : Fin r, if (S b).testBit u.val then (G.neighborFinset x ∩ C b).card else 0) +
            nbhdInterCardM c.m c.adjMask u.val (S a) =
          if (S a).testBit u.val then 1 else 2 := by
        intro x hx
        have hne : x ≠ (e u).1 := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 (h ▸ (e u).2)
        have hcn : (G.neighborFinset x ∩ G.neighborFinset (e u).1).card =
            if (S a).testBit u.val then 1 else 2 := by
          by_cases hbit : (S a).testBit u.val = true
          · rw [ite_eq_left hbit, hG.srg.adj_common ((core_mem_attachClass_adj e hx u).mpr hbit)]
          · rw [ite_eq_right hbit, hG.srg.nonadj_common hne
              (fun h => hbit ((core_mem_attachClass_adj e hx u).mp h))]
        have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset x ∩ G.neighborFinset (e u).1) H
        rw [hcn, core_nbhd_inter_H_card e hx u] at hsplit
        have hout_cn : ((G.neighborFinset x ∩ G.neighborFinset (e u).1) \ H).card =
            ∑ b : Fin r, if (S b).testBit u.val then (G.neighborFinset x ∩ C b).card else 0 := by
          have hdisj_x : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r)) : Set (Fin r))
              (fun b => (G.neighborFinset x ∩ G.neighborFinset (e u).1) ∩ C b) := fun b₁ _ b₂ _ hb =>
            (hC_disj (Finset.mem_univ b₁) (Finset.mem_univ b₂) hb).mono
              Finset.inter_subset_right Finset.inter_subset_right
          have heq : (G.neighborFinset x ∩ G.neighborFinset (e u).1) \ H =
              Finset.univ.biUnion fun b : Fin r =>
                (G.neighborFinset x ∩ G.neighborFinset (e u).1) ∩ C b := by
            ext y
            simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ,
              true_and]
            constructor
            · rintro ⟨⟨hxy, huy⟩, hyH⟩
              have hy_out : y ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyH⟩
              rw [hout_eq] at hy_out
              rcases Finset.mem_biUnion.mp hy_out with ⟨b, _, hyb⟩
              exact ⟨b, ⟨hxy, huy⟩, hyb⟩
            · rintro ⟨b, ⟨hxy, huy⟩, hyb⟩
              exact ⟨⟨hxy, huy⟩, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyb).1).2⟩
          rw [heq, Finset.card_biUnion hdisj_x]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hbu : (S b).testBit u.val = true
          · rw [ite_eq_left hbu]
            congr 1; ext y
            simp only [Finset.mem_inter]
            exact ⟨fun ⟨⟨hxy, _⟩, hyb⟩ => ⟨hxy, hyb⟩, fun ⟨hxy, hyb⟩ =>
              ⟨⟨hxy, (SimpleGraph.mem_neighborFinset G _ _).mpr
                ((core_mem_attachClass_adj e hyb u).mpr hbu).symm⟩, hyb⟩⟩
          · rw [ite_eq_right hbu]
            refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
            rcases Finset.mem_inter.mp hy with ⟨hxy_huy, hyb⟩
            rcases Finset.mem_inter.mp hxy_huy with ⟨_, huy⟩
            exact hbu ((core_mem_attachClass_adj e hyb u).mp
              ((SimpleGraph.mem_neighborFinset G _ _).mp huy).symm)
        omega
      have hsum_nat :
          (∑ b : Fin r, if (S b).testBit u.val then dirEdgeCount G (C a) (C b) else 0) +
            n a * nbhdInterCardM c.m c.adjMask u.val (S a) =
          n a * (if (S a).testBit u.val then 1 else 2) := by
        have hLHS : (∑ b : Fin r, if (S b).testBit u.val then dirEdgeCount G (C a) (C b) else 0) =
            ∑ x ∈ C a, ∑ b : Fin r,
              if (S b).testBit u.val then (G.neighborFinset x ∩ C b).card else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hbu : (S b).testBit u.val = true <;> simp [hbu, dirEdgeCount]
        rw [hLHS, ← hC_card a, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
      have hcast := congrArg (Nat.cast : ℕ → ℤ) hsum_nat
      push_cast at hcast
      have hite_L : (∑ b : Fin r, (if (S b).testBit u.val then (dirEdgeCount G (C a) (C b) : ℤ) else 0)) =
          ∑ b : Fin r, if (S b).testBit u.val then E a b else 0 := rfl
      rw [hite_L] at hcast
      by_cases hau : (S a).testBit u.val = true <;> simp only [hau, ↓reduceIte] at hcast ⊢ <;> linarith
  -- 6. Weighted linear combination of all equations: `∑ a, ∑ b, F_eq a b * E a b = c.rhsEq`
  let yDegF : Fin r → ℤ := fun a => c.yDeg.getD a.val 0
  let yCnF : Fin r → Fin c.m → ℤ := fun a u => (c.yCn.getD a.val []).getD u.val 0
  let F_eq : Fin r → Fin r → ℤ := fun a b =>
    yDegF a + ∑ u : Fin c.m, if (S b).testBit u.val then yCnF a u else 0
  have hEq_comb : ∑ a : Fin r, ∑ b : Fin r, F_eq a b * E a b = c.rhsEq := by
    rw [CoreProfileCert.rhsEq, sumRange_eq_fin_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ∑ b : Fin r, F_eq a b * E a b =
        yDegF a * (∑ b : Fin r, E a b) +
        ∑ u : Fin c.m, yCnF a u * (∑ b : Fin r, if (S b).testBit u.val then E a b else 0) := by
      simp_rw [F_eq, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    dsimp only
    rw [h1, hdeg_eq a]
    congr 1
    · by_cases hy0 : (yDegF a == 0) = true
      · rw [ite_eq_left hy0, beq_iff_eq.mp hy0, zero_mul]
      · rw [ite_eq_right hy0]
    · have hmatch : ∀ (xs : List ℤ),
          (∑ u : Fin c.m, xs.getD u.val 0 *
              ∑ b : Fin r, if (S b).testBit u.val = true then E a b else 0) =
          match xs with
          | [] => 0
          | _ :: _ =>
            sumRange c.m fun u =>
              if (xs.getD u 0 == 0) = true then 0
              else xs.getD u 0 * ((n a : ℤ) *
                ((if (S a).testBit u = true then (1 : ℤ) else 2) -
                  (nbhdInterCardM c.m c.adjMask u (S a) : ℤ))) := by
        intro xs
        cases xs with
        | nil => simp
        | cons hd tl =>
          rw [sumRange_eq_fin_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hcn_eq a u]
          by_cases h0 : ((hd :: tl).getD u.val 0 == 0) = true
          · rw [ite_eq_left h0, beq_iff_eq.mp h0, zero_mul]
          · rw [ite_eq_right h0]
      exact hmatch (c.yCn.getD a [])
  -- 7. Pure-`ℤ` `M₋` spectral quotient inequality: `9 * ∑ a, ∑ b, vC a * vC b * E a b ≤ c.qConst`
  let vHF : Fin c.m → ℤ := fun u => c.vH.getD u.val 0
  let vCF : Fin r → ℤ := fun a => c.vC.getD a.val 0
  have hRay_le : 9 * (∑ a : Fin r, ∑ b : Fin r, (vCF a * vCF b) * E a b) ≤ c.qConst := by
    let f : V → ℤ := fun z =>
      (∑ u : Fin c.m, if z = (e u).1 then vHF u else 0) +
      (∑ a : Fin r, if z ∈ C a then vCF a else 0)
    have hf_H : ∀ u : Fin c.m, f (e u).1 = vHF u := by
      intro u
      have h1 : (∑ w : Fin c.m, if (e u).1 = (e w).1 then vHF w else 0) = vHF u := by
        rw [Finset.sum_eq_single u]
        · simp
        · intro w _ hwu; rw [ite_eq_right fun h => hwu (core_val_inj e h).symm]
        · intro hu; exact absurd (Finset.mem_univ u) hu
      have h2 : (∑ a : Fin r, if (e u).1 ∈ C a then vCF a else 0) = 0 :=
        Finset.sum_eq_zero fun a _ =>
          ite_eq_right (Finset.disjoint_left.mp (hH_disj_C a) (e u).2)
      simp only [f, h1, h2, add_zero]
    have hf_C : ∀ (a : Fin r) (z : V), z ∈ C a → f z = vCF a := by
      intro a z hz
      have h1 : (∑ u : Fin c.m, if z = (e u).1 then vHF u else 0) = 0 :=
        Finset.sum_eq_zero fun u _ =>
          ite_eq_right fun h => Finset.disjoint_left.mp (hH_disj_C a) (h ▸ (e u).2) hz
      have h2 : (∑ b : Fin r, if z ∈ C b then vCF b else 0) = vCF a := by
        rw [Finset.sum_eq_single a]
        · simp [hz]
        · intro b _ hba
          exact ite_eq_right (Finset.disjoint_left.mp (hC_disj (Finset.mem_univ a) (Finset.mem_univ b) hba.symm) hz)
        · intro ha; exact absurd (Finset.mem_univ a) ha
      simp only [f, h1, h2, zero_add]
    have hsum_V : ∀ g : V → ℤ,
        ∑ z : V, g z = (∑ u : Fin c.m, g (e u).1) + ∑ a : Fin r, ∑ z ∈ C a, g z := by
      intro g
      rw [show (∑ z : V, g z) = ∑ z ∈ (Finset.univ : Finset V), g z from rfl,
        huniv_eq, Finset.sum_union hH_disj_biUnion, Finset.sum_biUnion hC_disj]
      congr 1
      calc ∑ z ∈ H, g z
          = ∑ z ∈ Finset.univ.image (fun u : Fin c.m => (e u).1), g z := by
            congr 1; exact core_H_eq_image e
        _ = ∑ u : Fin c.m, g (e u).1 :=
            Finset.sum_image (fun u₁ _ u₂ _ h => core_val_inj e h)
    have hf_sum : ∑ z : V, f z =
        (∑ u : Fin c.m, vHF u) + ∑ a : Fin r, (n a : ℤ) * vCF a := by
      rw [hsum_V]
      congr 1
      · exact Finset.sum_congr rfl fun u _ => hf_H u
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_congr rfl fun z hz => hf_C a z hz, Finset.sum_const, nsmul_eq_mul, hC_card a]
    have hf_sq : ∑ z : V, f z * f z =
        (∑ u : Fin c.m, vHF u * vHF u) + ∑ a : Fin r, (n a : ℤ) * (vCF a * vCF a) := by
      rw [hsum_V]
      congr 1
      · exact Finset.sum_congr rfl fun u _ => by rw [hf_H u]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_congr rfl fun z hz => by rw [hf_C a z hz], Finset.sum_const, nsmul_eq_mul,
          hC_card a]
    have hf_adj_pt : ∀ z : V, ∑ w ∈ G.neighborFinset z, f z * f w =
        (∑ u : Fin c.m, if G.Adj z (e u).1 then f z * vHF u else 0) +
        (∑ b : Fin r, ((G.neighborFinset z ∩ C b).card : ℤ) * (f z * vCF b)) := by
      intro z
      have hnb : G.neighborFinset z =
          (G.neighborFinset z ∩ H) ∪ Finset.univ.biUnion (fun b : Fin r => G.neighborFinset z ∩ C b) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · intro hw
          by_cases hwH : w ∈ H
          · exact Or.inl ⟨hw, hwH⟩
          · have hw_out : w ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwH⟩
            rw [hout_eq] at hw_out
            rcases Finset.mem_biUnion.mp hw_out with ⟨b, _, hwb⟩
            exact Or.inr ⟨b, hw, hwb⟩
        · rintro (⟨hw, _⟩ | ⟨_, hw, _⟩) <;> exact hw
      have hdisj_nb1 : Disjoint (G.neighborFinset z ∩ H)
          (Finset.univ.biUnion fun b : Fin r => G.neighborFinset z ∩ C b) :=
        Finset.disjoint_left.mpr fun w hw1 hw2 => by
          rcases Finset.mem_biUnion.mp hw2 with ⟨b, _, hwb⟩
          exact Finset.disjoint_left.mp (hH_disj_C b) (Finset.mem_inter.mp hw1).2
            (Finset.mem_inter.mp hwb).2
      have hdisj_nb2 : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r)) : Set (Fin r))
          (fun b => G.neighborFinset z ∩ C b) := fun b₁ _ b₂ _ hb =>
        (hC_disj (Finset.mem_univ b₁) (Finset.mem_univ b₂) hb).mono
          Finset.inter_subset_right Finset.inter_subset_right
      have hnb_sum : ∑ w ∈ G.neighborFinset z, f z * f w =
          (∑ w ∈ G.neighborFinset z ∩ H, f z * f w) +
          ∑ b : Fin r, ∑ w ∈ G.neighborFinset z ∩ C b, f z * f w := by
        rw [← Finset.sum_biUnion hdisj_nb2, ← Finset.sum_union hdisj_nb1, ← hnb]
      rw [hnb_sum]
      congr 1
      · have himg : G.neighborFinset z ∩ H =
            (Finset.univ.filter fun u : Fin c.m => G.Adj z (e u).1).image (fun u : Fin c.m => (e u).1) := by
          ext w
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hzw, hwH⟩
            exact ⟨e.symm ⟨w, hwH⟩, by simpa using hzw, by simp⟩
          · rintro ⟨u, hzu, rfl⟩
            exact ⟨hzu, (e u).2⟩
        rw [himg, Finset.sum_image (fun u₁ _ u₂ _ h => core_val_inj e h), Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> simp [hf_H u]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_congr rfl fun w hw => by rw [hf_C b w (Finset.mem_inter.mp hw).2],
          Finset.sum_const, nsmul_eq_mul]
    have hf_adj : ∑ z : V, ∑ w ∈ G.neighborFinset z, f z * f w =
        (∑ u : Fin c.m, ∑ w : Fin c.m, if maskAdj c.adjMask u.val w.val then vHF u * vHF w else 0) +
        2 * (∑ a : Fin r, (n a : ℤ) * vCF a *
          ∑ u : Fin c.m, if (S a).testBit u.val then vHF u else 0) +
        (∑ a : Fin r, ∑ b : Fin r, (vCF a * vCF b) * E a b) := by
      simp_rw [hf_adj_pt]
      rw [hsum_V]
      simp_rw [Finset.sum_add_distrib]
      have hHH : (∑ u : Fin c.m, ∑ w : Fin c.m,
            if G.Adj (e u).1 (e w).1 then f (e u).1 * vHF w else 0) =
          ∑ u : Fin c.m, ∑ w : Fin c.m,
            if maskAdj c.adjMask u.val w.val then vHF u * vHF w else 0 := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
        have hadj_iff : G.Adj (e u).1 (e w).1 ↔ maskAdj c.adjMask u.val w.val = true :=
          e.map_rel_iff
        by_cases h : maskAdj c.adjMask u.val w.val = true
        · rw [ite_eq_left (hadj_iff.mpr h), ite_eq_left h, hf_H u]
        · rw [ite_eq_right (fun h' => h (hadj_iff.mp h')), ite_eq_right h]
      have hHC : (∑ u : Fin c.m, ∑ b : Fin r,
            ((G.neighborFinset (e u).1 ∩ C b).card : ℤ) * (f (e u).1 * vCF b)) =
          ∑ b : Fin r, (n b : ℤ) * vCF b *
            ∑ u : Fin c.m, if (S b).testBit u.val then vHF u else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hf_H u]
        by_cases hbu : (S b).testBit u.val = true
        · have heq : G.neighborFinset (e u).1 ∩ C b = C b :=
            Finset.inter_eq_right.mpr fun y hy =>
              (SimpleGraph.mem_neighborFinset G _ _).mpr
                ((core_mem_attachClass_adj e hy u).mpr hbu).symm
          rw [ite_eq_left hbu, heq, hC_card b]; ring
        · have hemp : G.neighborFinset (e u).1 ∩ C b = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun y hy =>
              hbu ((core_mem_attachClass_adj e (Finset.mem_inter.mp hy).2 u).mp
                ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hy).1).symm)
          rw [ite_eq_right hbu, hemp]; simp
      have hCH : (∑ a : Fin r, ∑ z ∈ C a, ∑ u : Fin c.m,
            if G.Adj z (e u).1 then f z * vHF u else 0) =
          ∑ a : Fin r, (n a : ℤ) * vCF a *
            ∑ u : Fin c.m, if (S a).testBit u.val then vHF u else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hinner : ∀ z ∈ C a, (∑ u : Fin c.m, if G.Adj z (e u).1 then f z * vHF u else 0) =
            vCF a * ∑ u : Fin c.m, if (S a).testBit u.val then vHF u else 0 := by
          intro z hz
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hf_C a z hz]
          by_cases hau : (S a).testBit u.val = true
          · rw [ite_eq_left ((core_mem_attachClass_adj e hz u).mpr hau), ite_eq_left hau]
          · rw [ite_eq_right (fun h => hau ((core_mem_attachClass_adj e hz u).mp h)), ite_eq_right hau, mul_zero]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hC_card a, mul_assoc]
      have hCC : (∑ a : Fin r, ∑ z ∈ C a, ∑ b : Fin r,
            ((G.neighborFinset z ∩ C b).card : ℤ) * (f z * vCF b)) =
          ∑ a : Fin r, ∑ b : Fin r, (vCF a * vCF b) * E a b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hinner : ∀ z ∈ C a, ((G.neighborFinset z ∩ C b).card : ℤ) * (f z * vCF b) =
            ((G.neighborFinset z ∩ C b).card : ℤ) * (vCF a * vCF b) := fun z hz => by
          rw [hf_C a z hz]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Nat.cast_sum]
        dsimp only [E, dirEdgeCount]; ring
      rw [hHH, hHC, hCH, hCC]; ring
    have hpsd := (conway99_mminus_psd_and_kernel_lift_int hG f).1
    rw [hf_sum, hf_sq, hf_adj] at hpsd
    have hq_eq : c.qConst =
        27 * ((∑ u : Fin c.m, vHF u * vHF u) + ∑ a : Fin r, (n a : ℤ) * (vCF a * vCF a)) +
        ((∑ u : Fin c.m, vHF u) + ∑ a : Fin r, (n a : ℤ) * vCF a) *
          ((∑ u : Fin c.m, vHF u) + ∑ a : Fin r, (n a : ℤ) * vCF a) -
        9 * ((∑ u : Fin c.m, ∑ w : Fin c.m,
              if maskAdj c.adjMask u.val w.val then vHF u * vHF w else 0) +
            2 * (∑ a : Fin r, (n a : ℤ) * vCF a *
              ∑ u : Fin c.m, if (S a).testBit u.val then vHF u else 0)) := by
      dsimp only [CoreProfileCert.qConst]
      simp_rw [sumRange_eq_fin_sum]
      rfl
    rw [hq_eq]
    linarith
  -- 8. Combine linear equations + `M₋` inequality and bound each non-forbidden pair by `pairUb`
  let F_tot : Fin r → Fin r → ℤ := fun a b => F_eq a b - 9 * (c.yRay : ℤ) * (vCF a * vCF b)
  have hLower : c.rhsEq - (c.yRay : ℤ) * c.qConst ≤
      ∑ a : Fin r, ∑ b : Fin r, F_tot a b * E a b := by
    have h1 : ∑ a : Fin r, ∑ b : Fin r, F_tot a b * E a b =
        (∑ a : Fin r, ∑ b : Fin r, F_eq a b * E a b) -
        (c.yRay : ℤ) * (9 * ∑ a : Fin r, ∑ b : Fin r, (vCF a * vCF b) * E a b) := by
      simp_rw [F_tot, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [h1, hEq_comb]
    have hy_nn : (0 : ℤ) ≤ (c.yRay : ℤ) := Int.natCast_nonneg _
    have hmul : (c.yRay : ℤ) * (9 * ∑ a : Fin r, ∑ b : Fin r, (vCF a * vCF b) * E a b) ≤
        (c.yRay : ℤ) * c.qConst := mul_le_mul_of_nonneg_left hRay_le hy_nn
    linarith
  have hdotMask : ∀ (mask : ℕ) (xs : List ℤ),
      CoreProfileCert.dotMask c.m mask xs =
        ∑ u : Fin c.m, if mask.testBit u.val then xs.getD u.val 0 else 0 := by
    intro mask xs
    dsimp only [CoreProfileCert.dotMask]
    cases xs with
    | nil => simp
    | cons _ _ => exact sumRange_eq_fin_sum c.m _
  have hUpper : ∑ a : Fin r, ∑ b : Fin r, F_tot a b * E a b ≤ c.lhsUb := by
    rw [sum_symm_upper_tri F_tot E hE_symm]
    rw [CoreProfileCert.lhsUb, sumRange_eq_fin_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [sumRange_eq_fin_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hle : a.val ≤ b.val
    · rw [ite_eq_left hle, ite_eq_left hle]
      dsimp only
      set coeff : ℤ :=
        if (a.val == b.val) = true then
          if (c.yRay != 0) = true then
            yDegF a + CoreProfileCert.dotMask c.m (S a) (c.yCn.getD a.val []) -
              9 * (c.yRay : ℤ) * ((if (c.yRay != 0) = true then c.vC.getD a.val 0 else 0) *
                (if (c.yRay != 0) = true then c.vC.getD a.val 0 else 0))
          else yDegF a + CoreProfileCert.dotMask c.m (S a) (c.yCn.getD a.val [])
        else
          if (c.yRay != 0) = true then
            yDegF a + yDegF b +
              CoreProfileCert.dotMask c.m (S b) (c.yCn.getD a.val []) +
              CoreProfileCert.dotMask c.m (S a) (c.yCn.getD b.val []) -
              9 * (c.yRay : ℤ) * (2 * ((if (c.yRay != 0) = true then c.vC.getD a.val 0 else 0) * c.vC.getD b.val 0))
          else
            yDegF a + yDegF b +
              CoreProfileCert.dotMask c.m (S b) (c.yCn.getD a.val []) +
              CoreProfileCert.dotMask c.m (S a) (c.yCn.getD b.val [])
      have hcoeff_eq :
          (if a.val = b.val then F_tot a a else F_tot a b + F_tot b a) = coeff := by
        dsimp only [coeff]
        rw [hdotMask, hdotMask, hdotMask]
        by_cases hray : c.yRay = 0 <;> by_cases hab : a.val = b.val
        · have hab' : b = a := Fin.ext hab.symm; subst hab'
          simp only [hray, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          dsimp only [F_tot, F_eq, yDegF, yCnF, vCF, S]; rw [hray]; simp
        · simp only [hray, hab, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
          dsimp only [F_tot, F_eq, yDegF, yCnF, vCF, S]; rw [hray]; simp; ring
        · have hab' : b = a := Fin.ext hab.symm; subst hab'
          have hr : (c.yRay != 0) = true := bne_iff_ne.mpr hray
          simp only [hr, ↓reduceIte, beq_self_eq_true]
          dsimp only [F_tot, F_eq, yDegF, yCnF, vCF, S]
        · have hr : (c.yRay != 0) = true := bne_iff_ne.mpr hray
          simp only [hr, hab, ↓reduceIte, beq_iff_eq]
          dsimp only [F_tot, F_eq, yDegF, yCnF, vCF, S]; ring
      rw [hcoeff_eq]
      have hE_nn : 0 ≤ E a b := Int.natCast_nonneg _
      by_cases hpos : 0 < coeff
      · rw [ite_eq_left hpos]
        by_cases hforb : CoreProfileCert.isForbPair c.m c.adjMask a.val b.val (S a) (S b) (n a) = true
        · rw [ite_eq_left hforb]
          have hE0 : E a b = 0 := by
            dsimp only [E]
            rw [core_forbPair_dirEdgeCount_zero hG e hforb (fun h => congrArg S (Fin.ext h)) (hC_card a)]
            rfl
          rw [hE0, mul_zero]
        · rw [ite_eq_right hforb]
          have hE_ub : E a b ≤ (CoreProfileCert.pairUb a.val b.val (S a) (S b) (n a) (n b) c.m : ℤ) :=
            Int.ofNat_le.mpr (core_pairUb_le hG e (fun h => congrArg S (Fin.ext h))
              (hs_lt a) (hC_card a) (hC_card b))
          exact mul_le_mul_of_nonneg_left hE_ub (le_of_lt hpos)
      · rw [ite_eq_right hpos]
        exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hpos) hE_nn
    · rw [ite_eq_right hle, ite_eq_right hle]
  have hstrict' : c.lhsUb < c.rhsEq - (c.yRay : ℤ) * c.qConst := by
    by_cases hray : c.yRay = 0
    · simp only [hray, ↓reduceIte] at hstrict
      rw [hray]; simpa using hstrict
    · simp only [hray, ↓reduceIte] at hstrict
      exact hstrict
  linarith

/-- **Full Certificate Soundness (`conway99_coreProfile_cert_sound`):**
If `c.checkCert = true`, then BOTH:
1. `(c.sMasks, c.nAct)` is a genuine valid positive Conway-99 outer profile of
   `maskGraph c.m c.adjMask` (`c.checkValidOuterProfile = true`, certifying non-vacuity); AND
2. NO Conway-99 graph `G` has an induced copy `e : maskGraph c.m c.adjMask ≃g G.induce H`
   realizing this outer profile (`¬ HasCoreOuterProfile G H c e`). -/
theorem conway99_coreProfile_cert_sound (c : CoreProfileCert) (hchk : c.checkCert = true) :
    c.checkValidOuterProfile = true ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      IsConway99 G → ∀ {H : Finset V} (e : maskGraph c.m c.adjMask ≃g G.induce (H : Set V)),
        ¬ HasCoreOuterProfile G H c e := by
  simp only [CoreProfileCert.checkCert, Bool.and_eq_true] at hchk
  exact ⟨hchk.1, fun hG _ e => conway99_coreProfile_refute_sound hG c hchk.2 e⟩

end Soundness

end Graphs.Conway99

