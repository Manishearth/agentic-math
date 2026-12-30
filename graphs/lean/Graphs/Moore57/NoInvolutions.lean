import Mathlib.GroupTheory.Perm.Cycle.Type
import Graphs.Moore57.Basic

/-!
# Fixed-Subgraph Trichotomy and Non-Existence of Involutions in Moore-57

This module proves the structural trichotomy for the fixed subgraph of any nontrivial automorphism
of a girth-5 Moore graph, and gives a short, self-contained proof that any Moore graph of degree 57
has no involutive automorphisms (hence its automorphism group has odd order).

## Main results

* `Graphs.Moore57.fixSubgraph_trichotomy_general`: for any girth-5 Moore graph `G` of degree
  `d ≥ 2` and any nontrivial automorphism `x ≠ 1`, `Fix(x)` has size `≤ 1`, is a star `K_{1,m}`
  with `1 ≤ m ≤ d`, or is an induced Moore graph of degree `d' < d` with `d' ∈ {2, 3, 7, 57}`.
* `Graphs.Moore57.fixSubgraph_trichotomy`: specialization to Moore-57 (`d' ∈ {2, 3, 7}`).
* `Graphs.Moore57.moore57_no_involution`: no automorphism `x` of Moore-57 satisfies `x^2 = 1` and
  `x ≠ 1`.
* `Graphs.Moore57.moore57_aut_odd_order`: the automorphism group of Moore-57 has odd cardinality.
-/

namespace Graphs.Moore57

open scoped Matrix BigOperators
open Graphs.Common

section FixedSubgraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The induced subgraph on the fixed-point set `{ v : V // x v = v }` of an automorphism `x`. -/
def fixSubgraph (G : SimpleGraph V) (x : Aut G) : SimpleGraph { v : V // x v = v } where
  Adj u v := G.Adj u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => G.loopless.irrefl u.1 h⟩

instance fixSubgraph_decidableRel (G : SimpleGraph V) [DecidableRel G.Adj] (x : Aut G) :
    DecidableRel (fixSubgraph G x).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u.1 v.1))

/-- A finite simple graph `H` is a star `K_{1, m}` if it has `m + 1` vertices and a center vertex
adjacent to every other vertex, with no edges among leaves. -/
def IsStar {W : Type*} [Fintype W] (H : SimpleGraph W) (m : ℕ) : Prop :=
  Fintype.card W = m + 1 ∧
    ∃ c : W, ∀ u v : W, H.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)

lemma fixSubgraph_triangle_free {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : IsMooreGraph G d) (x : Aut G) :
    ∀ u v w : { v : V // x v = v },
      (fixSubgraph G x).Adj u v → (fixSubgraph G x).Adj v w → ¬ (fixSubgraph G x).Adj u w :=
  fun u v w huv hvw => hG.triangle_free u.1 v.1 w.1 huv hvw

lemma fixSubgraph_unique_common_neighbor {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : IsMooreGraph G d) (x : Aut G) :
    ∀ u v : { v : V // x v = v }, u ≠ v → ¬ (fixSubgraph G x).Adj u v →
      ∃! w : { v : V // x v = v }, (fixSubgraph G x).Adj u w ∧ (fixSubgraph G x).Adj v w := by
  intro u v huv hnotadj
  have huv1 : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
  obtain ⟨w, ⟨huw, hvw⟩, huniq⟩ := hG.unique_common_neighbor u.1 v.1 huv1 hnotadj
  have hxw : x w = w := by
    have h1 : G.Adj u.1 (x w) := by
      have := x.map_rel_iff.mpr huw
      rwa [u.2] at this
    have h2 : G.Adj v.1 (x w) := by
      have := x.map_rel_iff.mpr hvw
      rwa [v.2] at this
    exact huniq (x w) ⟨h1, h2⟩
  refine ⟨⟨w, hxw⟩, ⟨huw, hvw⟩, ?_⟩
  intro y hy
  exact Subtype.ext (huniq y.1 hy)

lemma fixSubgraph_degree_le {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : IsMooreGraph G d) (x : Aut G) (u : { v : V // x v = v }) :
    (fixSubgraph G x).degree u ≤ d := by
  rw [← (fixSubgraph G x).card_neighborFinset_eq_degree, ← hG.regular u.1,
    ← G.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
  intro v hv
  exact (SimpleGraph.mem_neighborFinset G u.1 v.1).mpr
    ((SimpleGraph.mem_neighborFinset (fixSubgraph G x) u v).mp hv)

/-- **General Fixed-Subgraph Trichotomy**: for any Moore graph `G` of degree `d ≥ 2` and any
nontrivial automorphism `x ≠ 1`, the fixed subgraph `Fix(x)` either has at most one vertex, is a
star `K_{1, m}` (`1 ≤ m ≤ d`), or is an induced Moore graph of degree `d' < d` with
`d' ∈ {2, 3, 7, 57}`. -/
theorem fixSubgraph_trichotomy_general {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : IsMooreGraph G d) (_hd : 2 ≤ d) (x : Aut G) (hx : x ≠ 1) :
    a0 x ≤ 1 ∨
      (∃ m : ℕ, 1 ≤ m ∧ m ≤ d ∧ IsStar (fixSubgraph G x) m) ∨
      (∃ d' : ℕ, (d' = 2 ∨ d' = 3 ∨ d' = 7 ∨ d' = 57) ∧ d' < d ∧
        IsMooreGraph (fixSubgraph G x) d') := by
  let F := { v : V // x v = v }
  let H := fixSubgraph G x
  by_cases hle1 : a0 x ≤ 1
  · exact Or.inl hle1
  have hcard_ge2 : 2 ≤ Fintype.card F := by
    change 2 ≤ Fintype.card { v : V // x v = v }
    simp only [a0] at hle1
    omega
  have htf := fixSubgraph_triangle_free hG x
  have hucn := fixSubgraph_unique_common_neighbor hG x
  have hcn_uniq : ∀ {u v w₁ w₂ : F}, u ≠ v → H.Adj u w₁ → H.Adj v w₁ →
      H.Adj u w₂ → H.Adj v w₂ → w₁ = w₂ := fun {u v w₁ w₂} huv h1u h1v h2u h2v =>
    Subtype.ext (hG.common_neighbor_unique (fun h => huv (Subtype.ext h)) h1u h1v h2u h2v)
  by_cases hstar : ∃ c : F, ∀ v : F, v ≠ c → H.Adj c v
  · -- Star case: `c` is adjacent to all other vertices of `F`.
    rcases hstar with ⟨c, hc⟩
    right; left
    refine ⟨Fintype.card F - 1, by omega, ?_, ?_⟩
    · have hN : H.neighborFinset c = Finset.univ.erase c := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => (H.ne_of_adj h).symm, fun h => hc v h⟩
      have hdeg : H.degree c = Fintype.card F - 1 := by
        rw [← H.card_neighborFinset_eq_degree, hN, Finset.card_erase_of_mem (Finset.mem_univ c),
          Finset.card_univ]
      rw [← hdeg]
      exact fixSubgraph_degree_le hG x c
    · refine ⟨by change Fintype.card F = (Fintype.card F - 1) + 1; omega, c, ?_⟩
      intro u v
      constructor
      · intro huv
        by_cases hu : u = c
        · exact Or.inl ⟨hu, fun hv => by rw [hu, hv] at huv; exact H.loopless.irrefl c huv⟩
        · by_cases hv : v = c
          · exact Or.inr ⟨hv, hu⟩
          · exact (htf c u v (hc u hu) huv (hc v hv)).elim
      · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
        · exact hc v hv
        · exact (hc u hu).symm
  · -- Non-star case: every vertex of `F` has a non-adjacent vertex in `F`.
    push Not at hstar
    -- Step A: any two distinct non-adjacent vertices in `F` have equal `H`-degree.
    have hdeg_nonadj : ∀ u v : F, u ≠ v → ¬ H.Adj u v → H.degree u = H.degree v := by
      intro u v huv hnotadj
      obtain ⟨z, ⟨huz, hvz⟩, hz_uniq⟩ := hucn u v huv hnotadj
      let Nu := (H.neighborFinset u).erase z
      let Nv := (H.neighborFinset v).erase z
      have hz_mem_u : z ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u z).mpr huz
      have hz_mem_v : z ∈ H.neighborFinset v := (SimpleGraph.mem_neighborFinset H v z).mpr hvz
      have hex_f : ∀ a ∈ Nu, ∃! b : F, H.Adj a b ∧ H.Adj v b := by
        intro a ha
        simp only [Nu, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at ha
        have hav_ne : a ≠ v := fun h => hnotadj (h ▸ ha.2)
        have hav_nadj : ¬ H.Adj a v := fun h => ha.1 (hz_uniq a ⟨ha.2, h.symm⟩)
        exact hucn a v hav_ne hav_nadj
      let f : ∀ a ∈ Nu, F := fun a ha => Classical.choose (hex_f a ha)
      have hf_spec : ∀ a (ha : a ∈ Nu), H.Adj a (f a ha) ∧ H.Adj v (f a ha) :=
        fun a ha => (Classical.choose_spec (hex_f a ha)).1
      have hf_mem : ∀ a (ha : a ∈ Nu), f a ha ∈ Nv := by
        intro a ha
        have hspec := hf_spec a ha
        simp only [Nv, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        refine ⟨?_, hspec.2⟩
        intro hfz
        have hua : H.Adj u a := (SimpleGraph.mem_neighborFinset H u a).mp (Finset.mem_of_mem_erase ha)
        exact htf u a z hua (hfz ▸ hspec.1) huz
      have hf_inj : ∀ a₁ (ha₁ : a₁ ∈ Nu) a₂ (ha₂ : a₂ ∈ Nu), f a₁ ha₁ = f a₂ ha₂ → a₁ = a₂ := by
        intro a₁ ha₁ a₂ ha₂ heq
        have h1 := hf_spec a₁ ha₁
        have h2 := hf_spec a₂ ha₂
        have hu1 : H.Adj u a₁ := (SimpleGraph.mem_neighborFinset H u a₁).mp (Finset.mem_of_mem_erase ha₁)
        have hu2 : H.Adj u a₂ := (SimpleGraph.mem_neighborFinset H u a₂).mp (Finset.mem_of_mem_erase ha₂)
        have hfu : u ≠ f a₁ ha₁ := fun h => hnotadj (h ▸ h1.2.symm)
        exact hcn_uniq hfu hu1 h1.1.symm hu2 (heq ▸ h2.1.symm)
      have hle_uv : Nu.card ≤ Nv.card := Finset.card_le_card_of_injOn
        (fun a => if ha : a ∈ Nu then f a ha else z)
        (fun a ha => by dsimp only; split_ifs with h; exact hf_mem a h; exact (h ha).elim)
        (fun a₁ ha₁ a₂ ha₂ heq => by
          dsimp only at heq
          split_ifs at heq with h1 h2
          · exact hf_inj a₁ h1 a₂ h2 heq
          · exact (h2 ha₂).elim
          · exact (h1 ha₁).elim
          · exact (h1 ha₁).elim)
      -- Symmetrically, `Nv.card ≤ Nu.card`.
      have hle_vu : Nv.card ≤ Nu.card := by
        have hex_g : ∀ b ∈ Nv, ∃! a : F, H.Adj b a ∧ H.Adj u a := by
          intro b hb
          simp only [Nv, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hb
          have hbu_ne : b ≠ u := fun h => hnotadj (h ▸ hb.2).symm
          have hbu_nadj : ¬ H.Adj b u := fun h => hb.1 (hz_uniq b ⟨h.symm, hb.2⟩)
          exact hucn b u hbu_ne hbu_nadj
        let g : ∀ b ∈ Nv, F := fun b hb => Classical.choose (hex_g b hb)
        have hg_spec : ∀ b (hb : b ∈ Nv), H.Adj b (g b hb) ∧ H.Adj u (g b hb) :=
          fun b hb => (Classical.choose_spec (hex_g b hb)).1
        have hg_mem : ∀ b (hb : b ∈ Nv), g b hb ∈ Nu := by
          intro b hb
          have hspec := hg_spec b hb
          simp only [Nu, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          refine ⟨?_, hspec.2⟩
          intro hgz
          have hvb : H.Adj v b := (SimpleGraph.mem_neighborFinset H v b).mp (Finset.mem_of_mem_erase hb)
          exact htf v b z hvb (hgz ▸ hspec.1) hvz
        have hg_inj : ∀ b₁ (hb₁ : b₁ ∈ Nv) b₂ (hb₂ : b₂ ∈ Nv), g b₁ hb₁ = g b₂ hb₂ → b₁ = b₂ := by
          intro b₁ hb₁ b₂ hb₂ heq
          have h1 := hg_spec b₁ hb₁
          have h2 := hg_spec b₂ hb₂
          have hv1 : H.Adj v b₁ := (SimpleGraph.mem_neighborFinset H v b₁).mp (Finset.mem_of_mem_erase hb₁)
          have hv2 : H.Adj v b₂ := (SimpleGraph.mem_neighborFinset H v b₂).mp (Finset.mem_of_mem_erase hb₂)
          have hgv : v ≠ g b₁ hb₁ := fun h => hnotadj (h ▸ h1.2)
          exact hcn_uniq hgv hv1 h1.1.symm hv2 (heq ▸ h2.1.symm)
        exact Finset.card_le_card_of_injOn
          (fun b => if hb : b ∈ Nv then g b hb else z)
          (fun b hb => by dsimp only; split_ifs with h; exact hg_mem b h; exact (h hb).elim)
          (fun b₁ hb₁ b₂ hb₂ heq => by
            dsimp only at heq
            split_ifs at heq with h1 h2
            · exact hg_inj b₁ h1 b₂ h2 heq
            · exact (h2 hb₂).elim
            · exact (h1 hb₁).elim
            · exact (h1 hb₁).elim)
      have hcard_eq : Nu.card = Nv.card := le_antisymm hle_uv hle_vu
      have hdu : Nu.card + 1 = H.degree u := by
        rw [← H.card_neighborFinset_eq_degree]
        exact Finset.card_erase_add_one hz_mem_u
      have hdv : Nv.card + 1 = H.degree v := by
        rw [← H.card_neighborFinset_eq_degree]
        exact Finset.card_erase_add_one hz_mem_v
      omega
    -- Step B: any two adjacent vertices `u ~ v` share a mutual non-neighbor `y` in `F`.
    have hex_nonadj : ∀ u v : F, H.Adj u v →
        ∃ y : F, y ≠ u ∧ y ≠ v ∧ ¬ H.Adj u y ∧ ¬ H.Adj v y := by
      intro u v huv
      obtain ⟨a, hau_ne, hau_nadj⟩ := hstar u
      have hav_ne : a ≠ v := fun h => hau_nadj (h ▸ huv)
      by_cases hva : H.Adj v a
      · obtain ⟨b, hbv_ne, hbv_nadj⟩ := hstar v
        have hbu_ne : b ≠ u := fun h => hbv_nadj (h ▸ huv.symm)
        by_cases hub : H.Adj u b
        · have hab_ne : a ≠ b := fun h => hau_nadj (h ▸ hub)
          have hab_nadj : ¬ H.Adj a b := by
            intro hab
            have hv_eq_b : v = b := hcn_uniq hau_ne.symm huv hva.symm hub hab
            exact hbv_ne hv_eq_b.symm
          obtain ⟨y, ⟨hay, hby⟩, _⟩ := hucn a b hab_ne hab_nadj
          have hyu : y ≠ u := fun h => hau_nadj (h ▸ hay.symm)
          have hyv : y ≠ v := fun h => hbv_nadj (h ▸ hby.symm)
          have huy : ¬ H.Adj u y := fun h => htf u b y hub hby h
          have hvy : ¬ H.Adj v y := fun h => htf v a y hva hay h
          exact ⟨y, hyu, hyv, huy, hvy⟩
        · exact ⟨b, hbu_ne, hbv_ne, hub, hbv_nadj⟩
      · exact ⟨a, hau_ne, hav_ne, hau_nadj, hva⟩
    -- Step C: `H` is regular of degree `d'`.
    have hnonempty_F : Nonempty F := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨u₀⟩ := hnonempty_F
    let d' := H.degree u₀
    have hreg : H.IsRegularOfDegree d' := by
      intro v
      by_cases hv : v = u₀
      · subst hv; rfl
      · by_cases hadj : H.Adj u₀ v
        · obtain ⟨y, hyu, hyv, huy, hvy⟩ := hex_nonadj u₀ v hadj
          exact (hdeg_nonadj v y hyv.symm hvy).trans (hdeg_nonadj y u₀ hyu (fun h => huy h.symm))
        · exact (hdeg_nonadj u₀ v (Ne.symm hv) hadj).symm
    have hH_moore : IsMooreGraph H d' := ⟨⟨u₀⟩, hreg, htf, hucn⟩
    -- Step D: `2 ≤ d' < d` and `d' ∈ {2, 3, 7, 57}`.
    have hd'_ge2 : 2 ≤ d' := by
      by_contra hlt
      have hcardF : Fintype.card F = d' ^ 2 + 1 := hH_moore.card_eq
      have hd'_le1 : d' ≤ 1 := by omega
      have hle2 : Fintype.card F ≤ 2 := by nlinarith
      have hcard2 : Fintype.card F = 2 := by omega
      have hd'_eq1 : d' = 1 := by nlinarith
      obtain ⟨v, hvu, hvnadj⟩ := hstar u₀
      have hdeg1 : (H.neighborFinset u₀).card = 1 := by
        rw [H.card_neighborFinset_eq_degree, hreg u₀, hd'_eq1]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdeg1
      have hwu : w ≠ u₀ := fun h => H.loopless.irrefl u₀ (by
        have : w ∈ H.neighborFinset u₀ := by rw [hw]; exact Finset.mem_singleton_self w
        exact h ▸ (SimpleGraph.mem_neighborFinset H u₀ w).mp this)
      have hwv : w ≠ v := fun h => hvnadj (by
        have : w ∈ H.neighborFinset u₀ := by rw [hw]; exact Finset.mem_singleton_self w
        exact h ▸ (SimpleGraph.mem_neighborFinset H u₀ w).mp this)
      have h3 : ({u₀, v, w} : Finset F).card ≤ Fintype.card F := Finset.card_le_univ _
      have hcard3 : ({u₀, v, w} : Finset F).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hwv.symm]
        · simp [hvu.symm, hwu.symm]
      omega
    have hd'_mem := moore_degree_mem H hH_moore hd'_ge2
    have hd'_le : d' ≤ d := by
      have := fixSubgraph_degree_le hG x u₀
      exact this
    have hd'_lt : d' < d := by
      by_contra hge
      have hd'_eq : d' = d := by omega
      have hcard_eq : Fintype.card F = Fintype.card V := by
        rw [hH_moore.card_eq, hG.card_eq, hd'_eq]
      have hfix_all : ∀ v : V, x v = v := by
        have hfin : (Finset.univ.filter (fun v : V => x v = v)).card = (Finset.univ : Finset V).card := by
          rw [← Fintype.card_subtype, Finset.card_univ]
          exact hcard_eq
        have heq : Finset.univ.filter (fun v : V => x v = v) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hfin.symm)
        intro v
        have hv : v ∈ Finset.univ.filter (fun v : V => x v = v) := by
          rw [heq]; exact Finset.mem_univ v
        exact (Finset.mem_filter.mp hv).2
      apply hx
      ext v
      exact hfix_all v
    right; right
    exact ⟨d', hd'_mem, hd'_lt, hH_moore⟩

/-- Specialization of `fixSubgraph_trichotomy_general` to Moore-57: any nontrivial automorphism has
fixed subgraph of size `≤ 1`, a star `K_{1, m}` (`1 ≤ m ≤ 57`), or an induced Moore graph of degree
`2` (`C₅`), `3` (Petersen), or `7` (Hoffman–Singleton). -/
theorem fixSubgraph_trichotomy {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x : Aut G) (hx : x ≠ 1) :
    a0 x ≤ 1 ∨
      (∃ m : ℕ, 1 ≤ m ∧ m ≤ 57 ∧ IsStar (fixSubgraph G x) m) ∨
      (∃ d' : ℕ, (d' = 2 ∨ d' = 3 ∨ d' = 7) ∧ IsMooreGraph (fixSubgraph G x) d') := by
  rcases fixSubgraph_trichotomy_general hG (by omega) x hx with h1 | h2 | ⟨d', hmem, hlt, hmoore⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · right; right
    refine ⟨d', ?_, hmoore⟩
    rcases hmem with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · omega

end FixedSubgraph

section Mod2StarRank

/-- Over `𝔽₂`, the operator `I + A + J` on a star `K_{1, m}` (`m ≥ 1`) has rank at least `m - 1`. -/
lemma star_mod2_rank_ge {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {m : ℕ}
    (hstar : IsStar H m) (hm : 1 ≤ m) :
    m - 1 ≤ Module.finrank (ZMod 2)
      (LinearMap.range
        (((1 : Matrix W W (ZMod 2)) + H.adjMatrix (ZMod 2) + allOnes W (ZMod 2)).mulVecLin)) := by
  rcases hstar with ⟨hcard, c, hAdj⟩
  let M : Matrix W W (ZMod 2) := (1 : Matrix W W (ZMod 2)) + H.adjMatrix (ZMod 2) + allOnes W (ZMod 2)
  have hleaves_nonempty : ∃ l₀ : W, l₀ ≠ c := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset W) ⊆ {c} := fun w _ => Finset.mem_singleton.mpr (hall w)
    have hle : Fintype.card W ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega
  obtain ⟨l₀, hl₀⟩ := hleaves_nonempty
  -- For any `v ∈ ker M.mulVecLin` and any leaf `i ≠ c`, `v i = ∑ j ≠ c, v j`.
  have hker_leaf : ∀ v : W → ZMod 2, M.mulVecLin v = 0 → ∀ i : W, i ≠ c →
      v i = ∑ j ∈ Finset.univ.erase c, v j := by
    intro v hv i hi
    have h0 : (M *ᵥ v) i = 0 := congrFun hv i
    have hentry : ∀ j : W, M i j = if j = c ∨ j = i then 0 else 1 := by
      intro j
      simp only [M, Matrix.add_apply, Matrix.one_apply, allOnes_apply, SimpleGraph.adjMatrix_apply,
        hAdj i j]
      by_cases hjc : j = c <;> by_cases hji : j = i
      · exact (hi (hji.symm.trans hjc)).elim
      · simp [hjc, hi]; decide
      · simp [hji, hi]; decide
      · simp [hjc, hji, hi, Ne.symm hji]
    rw [Matrix.mulVec, dotProduct] at h0
    have hsum1 : (∑ j : W, M i j * v j) = (∑ j ∈ Finset.univ.erase c, v j) - v i := by
      have h1 : (∑ j : W, M i j * v j) = ∑ j ∈ Finset.univ.erase c, M i j * v j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
        simp [hentry c]
      rw [h1]
      have hi_mem : i ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ (fun j => v j) hi_mem]
      have hrest : ∑ j ∈ (Finset.univ.erase c).erase i, M i j * v j =
          ∑ j ∈ (Finset.univ.erase c).erase i, v j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hjc : j ≠ c := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
        simp [hentry j, hjc, hji]
      rw [hrest, hentry i]
      simp only [or_true, ↓reduceIte, zero_mul, zero_add]
      -- In `ZMod 2`, `x = x + (v i) - (v i)` and `v i + v i = 0`.
      have h2 : v i + v i = 0 := CharTwo.add_self_eq_zero (v i)
      abel_nf
    rw [hsum1, sub_eq_zero] at h0
    exact h0.symm
  -- Map `ker M.mulVecLin →ₗ[ZMod 2] (ZMod 2 × ZMod 2)` via `v ↦ (v c, v l₀)` and prove injectivity.
  let φ : LinearMap.ker M.mulVecLin →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    { toFun := fun v => (v.1 c, v.1 l₀)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨v, hv⟩ hzero
    ext w
    have hvc : v c = 0 := congrArg Prod.fst hzero
    have hvl : v l₀ = 0 := congrArg Prod.snd hzero
    by_cases hw : w = c
    · exact hw ▸ hvc
    · have h1 := hker_leaf v (LinearMap.mem_ker.mp hv) w hw
      have h2 := hker_leaf v (LinearMap.mem_ker.mp hv) l₀ hl₀
      exact h1.trans (h2.symm.trans hvl)
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) ≤ 2 := by
    have h := LinearMap.finrank_le_finrank_of_injective hφ_inj
    have h2 : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi] at hrn
  change m - 1 ≤ Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin)
  omega

end Mod2StarRank

section NoInvolutions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edge-counting identity for any involutive automorphism `x` of a Moore-57 graph:
`a₁(x) + 58 * a₀(x) = 3250 + ∑ z : Fix(x), deg_{Fix(x)}(z)`. -/
lemma involution_a1_identity {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x : Aut G) (hx2 : x ^ 2 = 1) :
    a1 G x + 58 * a0 x = 3250 + ∑ z : { v : V // x v = v }, (fixSubgraph G x).degree z := by
  have hxx : ∀ v : V, x (x v) = v := fun v => by
    have := congrFun (congrArg DFunLike.coe hx2) v
    simpa [pow_two] using this
  let Fset : Finset V := Finset.univ.filter (fun v : V => x v = v)
  let S1 : Finset V := Finset.univ.filter (fun v : V => G.Adj v (x v))
  let S3 : Finset V := Finset.univ.filter (fun v : V => x v ≠ v ∧ ¬ G.Adj v (x v))
  have hF_card : Fset.card = a0 x := by simp [Fset, a0, Fintype.card_subtype]
  have hS1_card : S1.card = a1 G x := by simp [S1, a1, Fintype.card_subtype]
  have hdisj_FS1 : Disjoint Fset S1 := by
    rw [Finset.disjoint_left]
    intro v hvF hvS1
    have h1 : x v = v := (Finset.mem_filter.mp hvF).2
    have h2 : G.Adj v (x v) := (Finset.mem_filter.mp hvS1).2
    rw [h1] at h2
    exact G.loopless.irrefl v h2
  have hdisj_FS1_S3 : Disjoint (Fset ∪ S1) S3 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv3
    have h3 := (Finset.mem_filter.mp hv3).2
    rcases Finset.mem_union.mp hv1 with hvF | hvS1
    · exact h3.1 (Finset.mem_filter.mp hvF).2
    · exact h3.2 (Finset.mem_filter.mp hvS1).2
  have hunion : (Fset ∪ S1) ∪ S3 = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fset, S1, S3]
    by_cases hfix : x v = v
    · exact Or.inl (Or.inl hfix)
    · by_cases hadj : G.Adj v (x v)
      · exact Or.inl (Or.inr hadj)
      · exact Or.inr ⟨hfix, hadj⟩
  have hpart : a0 x + a1 G x + S3.card = 3250 := by
    have h1 : ((Fset ∪ S1) ∪ S3).card = 3250 := by
      rw [hunion, Finset.card_univ, hG.card_eq]
    rw [Finset.card_union_of_disjoint hdisj_FS1_S3, Finset.card_union_of_disjoint hdisj_FS1,
      hF_card, hS1_card] at h1
    exact h1
  -- Show `S3 = Fset.biUnion (fun z => G.neighborFinset z \ Fset)` as a pairwise disjoint union.
  have hS3_eq : S3 = Fset.biUnion (fun z => G.neighborFinset z \ Fset) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
      Finset.mem_filter, Finset.mem_univ, true_and, S3, Fset]
    constructor
    · rintro ⟨hv_ne, hv_nadj⟩
      obtain ⟨z, ⟨hvz, hxvz⟩, huniq⟩ := hG.unique_common_neighbor v (x v) (Ne.symm hv_ne) hv_nadj
      have hxz : x z = z := by
        have h1 : G.Adj (x v) (x z) := x.map_rel_iff.mpr hvz
        have h2 : G.Adj v (x z) := by
          have := x.map_rel_iff.mpr hxvz
          rwa [hxx v] at this
        exact huniq (x z) ⟨h2, h1⟩
      exact ⟨z, hxz, hvz.symm, hv_ne⟩
    · rintro ⟨z, hxz, hzv, hv_ne⟩
      refine ⟨hv_ne, ?_⟩
      have hzxv : G.Adj z (x v) := by
        have := x.map_rel_iff.mpr hzv
        rwa [hxz] at this
      exact fun h => hG.triangle_free v z (x v) hzv.symm hzxv h
  have hS3_disj : (Fset : Set V).PairwiseDisjoint (fun z => G.neighborFinset z \ Fset) := by
    intro z₁ hz₁ z₂ hz₂ hne
    change Disjoint (G.neighborFinset z₁ \ Fset) (G.neighborFinset z₂ \ Fset)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hz1_fix : x z₁ = z₁ := (Finset.mem_filter.mp hz₁).2
    have hz2_fix : x z₂ = z₂ := (Finset.mem_filter.mp hz₂).2
    have hv_ne : x v ≠ v := by
      have h := (Finset.mem_sdiff.mp hv1).2
      simpa [Fset] using h
    have hvz1 : G.Adj v z₁ := ((SimpleGraph.mem_neighborFinset G z₁ v).mp (Finset.mem_sdiff.mp hv1).1).symm
    have hvz2 : G.Adj v z₂ := ((SimpleGraph.mem_neighborFinset G z₂ v).mp (Finset.mem_sdiff.mp hv2).1).symm
    have hxvz1 : G.Adj (x v) z₁ := by
      have := x.map_rel_iff.mpr hvz1
      rwa [hz1_fix] at this
    have hxvz2 : G.Adj (x v) z₂ := by
      have := x.map_rel_iff.mpr hvz2
      rwa [hz2_fix] at this
    exact hne (hG.common_neighbor_unique (Ne.symm hv_ne) hvz1 hxvz1 hvz2 hxvz2)
  have hS3_card : S3.card = ∑ z ∈ Fset, (G.neighborFinset z \ Fset).card := by
    rw [hS3_eq, Finset.card_biUnion hS3_disj]
  have hdeg_split : ∀ z ∈ Fset,
      (G.neighborFinset z \ Fset).card + (G.neighborFinset z ∩ Fset).card = 57 := by
    intro z _
    rw [Finset.card_sdiff_add_card_inter, G.card_neighborFinset_eq_degree, hG.regular z]
  have hsum_deg :
      ∑ z ∈ Fset, (G.neighborFinset z ∩ Fset).card =
        ∑ z : { v : V // x v = v }, (fixSubgraph G x).degree z := by
    refine Finset.sum_bij (fun z hz => (⟨z, (Finset.mem_filter.mp hz).2⟩ : { v : V // x v = v }))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun z _ => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ z.1, z.2⟩, rfl⟩) ?_
    intro z hz
    rw [← (fixSubgraph G x).card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2⟩)
      ?_ ?_ ?_
    · intro w hw
      have hzw : G.Adj z w := (SimpleGraph.mem_neighborFinset G z w).mp (Finset.mem_inter.mp hw).1
      exact (SimpleGraph.mem_neighborFinset (fixSubgraph G x) ⟨z, (Finset.mem_filter.mp hz).2⟩ _).mpr hzw
    · intro w₁ _ w₂ _ h
      exact congrArg Subtype.val h
    · intro y hy
      refine ⟨y.1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z y.1).mpr
        ((SimpleGraph.mem_neighborFinset (fixSubgraph G x) ⟨z, (Finset.mem_filter.mp hz).2⟩ y).mp hy),
        Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, y.2⟩⟩, rfl⟩
  have hS3_plus : S3.card + ∑ z : { v : V // x v = v }, (fixSubgraph G x).degree z = 57 * a0 x := by
    rw [hS3_card, ← hsum_deg, ← Finset.sum_add_distrib, Finset.sum_congr rfl hdeg_split,
      Finset.sum_const, hF_card, smul_eq_mul, mul_comm]
  omega

/-- **No Involutions in Moore-57**: no Moore graph of degree 57 admits an involutive automorphism. -/
theorem moore57_no_involution {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x : Aut G) (hx2 : x ^ 2 = 1) : x = 1 := by
  by_contra hx
  have ht2 : x.toEquiv ^ 2 = 1 := by
    rw [← toEquiv_pow, hx2]; rfl
  have hodd : Odd (975 : ℤ) := ⟨487, by norm_num⟩
  have htr_rank := trace_involution_mul_idempotent_eq_finrank (N := 975) hodd x.toEquiv ht2
    (projNeg8Away G) (projNeg8Away_idem hG) (permMatrix_comm_projNeg8Away x)
  dsimp only at htr_rank
  rw [show (projNeg8Away G).map (awayToRat 975 _) = projNeg8Rat G from rfl,
    trace_perm_mul_projNeg8Rat hG x] at htr_rank
  let M : Matrix { v : V // x v = v } { v : V // x v = v } (ZMod 2) :=
    (1 : Matrix _ _ (ZMod 2)) + (fixSubgraph G x).adjMatrix (ZMod 2) + allOnes _ (ZMod 2)
  have h2ndvd : ¬ ((2 : ℕ) : ℤ) ∣ 975 := by norm_num
  have hsub_eq :
      ((projNeg8Away G).map (awayToZMod 2 975 h2ndvd)).submatrix Subtype.val Subtype.val = M := by
    rw [projNeg8_mod_two]
    ext u v
    simp only [M, Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply, allOnes_apply,
      SimpleGraph.adjMatrix_apply]
    have hiff : (u.1 = v.1) ↔ (u = v) := ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
    have hadj_iff : (fixSubgraph G x).Adj u v ↔ G.Adj u.1 v.1 := Iff.rfl
    by_cases huv : u = v <;> by_cases hadj : G.Adj u.1 v.1 <;> simp [huv, hiff, hadj, hadj_iff]
  let r : ℕ := Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin)
  have htr_eq : (7 * (a0 x : ℚ) - (a1 G x : ℚ) + 50) / 15 = (r : ℚ) := by
    change (7 * (a0 x : ℚ) - (a1 G x : ℚ) + 50) / 15 =
      (Module.finrank (ZMod 2)
        (LinearMap.range
          (((projNeg8Away G).map (awayToZMod 2 975 h2ndvd)).submatrix
            (Subtype.val : { v : V // x v = v } → V)
            (Subtype.val : { v : V // x v = v } → V)).mulVecLin) : ℚ) at htr_rank
    rw [hsub_eq] at htr_rank
    exact htr_rank
  have htr_Z : 7 * (a0 x : ℤ) - (a1 G x : ℤ) + 50 = 15 * (r : ℤ) := by
    have hq : 7 * (a0 x : ℚ) - (a1 G x : ℚ) + 50 = 15 * (r : ℚ) := by linarith
    exact_mod_cast hq
  have ha1 := involution_a1_identity hG x hx2
  let two_e : ℕ := ∑ z : { v : V // x v = v }, (fixSubgraph G x).degree z
  have hmaster : 65 * a0 x = 3200 + two_e + 15 * r := by
    have h1 : (a1 G x : ℤ) + 58 * (a0 x : ℤ) = 3250 + (two_e : ℤ) := by exact_mod_cast ha1
    omega
  -- Apply the Fixed-Subgraph Trichotomy.
  rcases fixSubgraph_trichotomy hG x hx with hle1 | ⟨m, hm1, hm57, hstar⟩ | ⟨d', hd'_mem, hmoore⟩
  · -- `a0 x ≤ 1`: contradicts `65 * a0 x ≥ 3200`.
    omega
  · -- Star `K_{1, m}` (`1 ≤ m ≤ 57`): compute `a0 = m + 1`, `two_e = 2 * m`, and `r ≥ m - 1`.
    have ha0_eq : a0 x = m + 1 := hstar.1
    have htwo_e : two_e = 2 * m := by
      obtain ⟨hcard, c, hAdj⟩ := hstar
      have hdeg_c : (fixSubgraph G x).degree c = m := by
        rw [← (fixSubgraph G x).card_neighborFinset_eq_degree]
        have hN : (fixSubgraph G x).neighborFinset c = Finset.univ.erase c := by
          ext v
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true,
            hAdj c v]
          constructor
          · rintro (⟨_, hv⟩ | ⟨hvc, hcc⟩)
            · exact hv
            · exact (hcc rfl).elim
          · intro hv; exact Or.inl ⟨trivial, hv⟩
        rw [hN, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, hcard]
        omega
      have hdeg_leaf : ∀ v : { v : V // x v = v }, v ≠ c → (fixSubgraph G x).degree v = 1 := by
        intro v hv
        rw [← (fixSubgraph G x).card_neighborFinset_eq_degree]
        have hN : (fixSubgraph G x).neighborFinset v = {c} := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, hAdj v w]
          constructor
          · rintro (⟨hvc, _⟩ | ⟨rfl, _⟩)
            · exact (hv hvc).elim
            · rfl
          · rintro rfl; exact Or.inr ⟨rfl, hv⟩
        rw [hN, Finset.card_singleton]
      change (∑ z : { v : V // x v = v }, (fixSubgraph G x).degree z) = 2 * m
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), hdeg_c]
      have hsum1 : ∑ z ∈ Finset.univ.erase c, (fixSubgraph G x).degree z = m := by
        rw [Finset.sum_congr rfl (fun z hz => hdeg_leaf z (Finset.mem_erase.mp hz).1),
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
          hcard, smul_eq_mul, mul_one]
        omega
      omega
    have hr_ge : m - 1 ≤ r := star_mod2_rank_ge (fixSubgraph G x) hstar hm1
    omega
  · -- Induced Moore graph of degree `d' ∈ {2, 3, 7}`:
    have ha0_eq : a0 x = d' ^ 2 + 1 := hmoore.card_eq
    have htwo_e : two_e = (d' ^ 2 + 1) * d' := by
      change (∑ z : { v : V // x v = v }, (fixSubgraph G x).degree z) = (d' ^ 2 + 1) * d'
      rw [Finset.sum_congr rfl (fun z _ => hmoore.regular z), Finset.sum_const,
        Finset.card_univ, hmoore.card_eq, smul_eq_mul]
    rcases hd'_mem with rfl | rfl | rfl <;> omega

/-- **Odd-Order Automorphism Group**: the automorphism group of any Moore graph of degree 57 has
odd cardinality. -/
theorem moore57_aut_odd_order {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) : Odd (Nat.card (Aut G)) := by
  have : Finite (Aut G) := Finite.of_injective RelIso.toEquiv RelIso.toEquiv_injective
  let _ : Fintype (Aut G) := Fintype.ofFinite (Aut G)
  rw [Nat.card_eq_fintype_card, Nat.odd_iff]
  by_contra hne
  have h2 : 2 ∣ Fintype.card (Aut G) := by omega
  have : Fact (Nat.Prime 2) := inferInstance
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card 2 h2
  have hx2 : x ^ 2 = 1 := by
    rw [← hx_ord]
    exact pow_orderOf_eq_one x
  have hx1 : x = 1 := moore57_no_involution hG x hx2
  rw [hx1, orderOf_one] at hx_ord
  omega

end NoInvolutions

end Graphs.Moore57
