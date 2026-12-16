module

public import JSP496.G03_SecondSep
public import JSP496.Probability
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/- G04: Leaf coverage bound for arbitrary independent sets of grid guards across all
   placements (reusing `G04_color_lock` and `G03`), plus the canonical equivalence bridge
   packaging any `LeafGuard b n` as a `ValidLocalGraph` on `LocalVertex b lc gc`. -/

namespace JSP496

open scoped BigOperators
open OAI.LeanBlast.SecondKahnKalai

attribute [local instance] Classical.propDecidable
open GridParams (LocalVertex ValidLocalGraph)

/-- Local guard-only leaf coverage bound on `LocalVertex b lc gc`. -/
def LocalCoverBound {b lc : ℕ} {gc : Fin b → ℕ}
    (H : SimpleGraph (LocalVertex b lc gc)) (r : ℝ) : Prop :=
  ∀ I : Finset (LocalVertex b lc gc), Indep H I →
    (∀ u ∈ I, ∃ c i, u = Sum.inr ⟨c, i⟩) →
    ((Finset.univ.filter fun ci : Fin b × Fin lc =>
      ∃ u ∈ I, H.Adj (Sum.inl ci) u).card : ℝ) ≤ r

namespace GridParams

variable (g : GridParams)

/-- Physical leaves at grid point `x` dominated by a set `I` of grid vertices. -/
noncomputable def dominatedLeavesAt {lc : ℕ} {gc : Fin g.b → ℕ}
    (H : SimpleGraph (LocalVertex g.b lc gc))
    (π : Fin g.t → g.Pt → BlockPerm g.b lc gc)
    (I : Finset (g.GridVertex lc gc)) (x : g.Pt) : Finset (Fin g.b × Fin lc) :=
  Finset.univ.filter fun ci => ∃ u ∈ I, (g.fullGraph H π).Adj (.leaf x ci.1 ci.2) u

/-- **G04 (Leaf Coverage):** For any independent set `I` of physical grid guards and any
    leaf position `x`, at most `max lc r` leaves at `x` are dominated by `I`. -/
theorem guard_leaf_coverage {lc : ℕ} {gc : Fin g.b → ℕ}
    {H : SimpleGraph (LocalVertex g.b lc gc)} (hH : ValidLocalGraph H)
    {r : ℝ} (hcov : LocalCoverBound H r)
    (π : Fin g.t → g.Pt → BlockPerm g.b lc gc)
    {I : Finset (g.GridVertex lc gc)}
    (hI : Indep (g.fullGraph H π) I)
    (hIg : ∀ u ∈ I, ¬ u.isLeaf)
    (x : g.Pt) :
    ((g.dominatedLeavesAt H π I x).card : ℝ) ≤ max (lc : ℝ) r := by
  let active : Fin g.t × Fin g.b → Prop := fun pc =>
    g.isBlock pc.1 x ∧ ∃ j : Fin (gc pc.2),
      GridVertex.guard pc.2 (g.guardPt pc.1 x pc.2) (g.binFin pc.1 x) j ∈ I
  have hlock : ∀ a₁ a₂ : Fin g.t × Fin g.b,
      active a₁ → active a₂ → a₁.2 ≠ a₂.2 → a₁.1 = a₂.1 := by
    rintro ⟨p₁, c₁⟩ ⟨p₂, c₂⟩ ⟨hx₁, j₁, hj₁⟩ ⟨hx₂, j₂, hj₂⟩ hc
    by_contra hp
    exact hI _ hj₁ _ hj₂
      (g.fullGraph_extra_cross_placement H π hp hx₁ hx₂ hc rfl rfl j₁ j₂)
  by_cases hmulti : ∃ a₁ a₂ : Fin g.t × Fin g.b, active a₁ ∧ active a₂ ∧ a₁.2 ≠ a₂.2
  · obtain ⟨p₀, hp₀⟩ := G04_color_lock Prod.fst Prod.snd active hlock hmulti
    obtain ⟨a₁, _, ha₁, _, _⟩ := hmulti
    have hp₀x : g.isBlock p₀ x := by
      have : a₁.1 = p₀ := hp₀ a₁ ha₁
      exact this ▸ ha₁.1
    let Iloc : Finset (LocalVertex g.b lc gc) :=
      Finset.univ.filter fun w =>
        (∃ c i, w = Sum.inr ⟨c, i⟩) ∧ g.blockEmbed p₀ x (π p₀ x) w ∈ I
    have hIloc_indep : Indep H Iloc := by
      intro w₁ hw₁ w₂ hw₂ hadj
      have h1 := (Finset.mem_filter.mp hw₁).2.2
      have h2 := (Finset.mem_filter.mp hw₂).2.2
      exact hI _ h1 _ h2 ((g.fullGraph_adj_blockEmbed hH π hp₀x w₁ w₂).mpr hadj)
    have hIloc_guard : ∀ w ∈ Iloc, ∃ c i, w = Sum.inr ⟨c, i⟩ :=
      fun w hw => (Finset.mem_filter.mp hw).2.1
    let f : Fin g.b × Fin lc → Fin g.b × Fin lc := fun ci =>
      (ci.1, ((π p₀ x).leaf ci.1).symm ci.2)
    have hf_inj : Function.Injective f := by
      rintro ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ heq
      simp only [f, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, hi⟩
      exact Prod.ext rfl (((π p₀ x).leaf c₁).symm.injective hi)
    have hcard_le : (g.dominatedLeavesAt H π I x).card ≤
        (Finset.univ.filter fun ci : Fin g.b × Fin lc => ∃ u ∈ Iloc, H.Adj (Sum.inl ci) u).card := by
      refine Finset.card_le_card_of_injOn f (fun ci hci => ?_) (fun a _ b _ h => hf_inj h)
      rcases ci with ⟨c, i⟩
      rw [Finset.mem_coe, dominatedLeavesAt, Finset.mem_filter] at hci
      obtain ⟨u, huI, hadj⟩ := hci.2
      cases u with
      | leaf _ _ _ => exact (hIg _ huI trivial).elim
      | guard c' y k j =>
        obtain ⟨rfl, p, hpx, haddr, hadjH⟩ :=
          (g.fullGraph_leaf_guard_adj_iff hH π x c i c' y k j).mp hadj
        have hy : g.guardPt p x c = y := congrArg (fun a => a.2.1) haddr
        have hk : g.binFin p x = k := congrArg (fun a => a.2.2) haddr
        subst hy; subst hk
        have hact : active (p, c) := ⟨hpx, j, huI⟩
        have hpp₀ : p = p₀ := hp₀ (p, c) hact
        subst hpp₀
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Sum.inr ⟨c, ((π p x).guard c).symm j⟩, ?_, hadjH⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, _, rfl⟩, ?_⟩
        simpa [blockEmbed] using huI
    exact (Nat.cast_le.mpr hcard_le).trans ((hcov Iloc hIloc_indep hIloc_guard).trans (le_max_right _ _))
  · push Not at hmulti
    by_cases hsome : ∃ a₀ : Fin g.t × Fin g.b, active a₀
    · obtain ⟨⟨p₀, c₀⟩, ha₀⟩ := hsome
      have hsub : g.dominatedLeavesAt H π I x ⊆
          (Finset.univ : Finset (Fin lc)).image (fun i => (c₀, i)) := by
        rintro ⟨c, i⟩ hci
        rw [dominatedLeavesAt, Finset.mem_filter] at hci
        obtain ⟨u, huI, hadj⟩ := hci.2
        cases u with
        | leaf _ _ _ => exact (hIg _ huI trivial).elim
        | guard c' y k j =>
          obtain ⟨rfl, p, hpx, haddr, _⟩ :=
            (g.fullGraph_leaf_guard_adj_iff hH π x c i c' y k j).mp hadj
          have hy : g.guardPt p x c = y := congrArg (fun a => a.2.1) haddr
          have hk : g.binFin p x = k := congrArg (fun a => a.2.2) haddr
          subst hy; subst hk
          have hcc₀ : c = c₀ := hmulti (p, c) (p₀, c₀) ⟨hpx, j, huI⟩ ha₀
          subst hcc₀
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hcard_le : (g.dominatedLeavesAt H π I x).card ≤ lc := by
        calc (g.dominatedLeavesAt H π I x).card
            ≤ ((Finset.univ : Finset (Fin lc)).image (fun i => (c₀, i))).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (Fin lc)).card := Finset.card_image_le
          _ = lc := Fintype.card_fin lc
      exact (Nat.cast_le.mpr hcard_le).trans (le_max_left _ _)
    · push Not at hsome
      have hemp : g.dominatedLeavesAt H π I x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨c, i⟩ hci
        rw [dominatedLeavesAt, Finset.mem_filter] at hci
        obtain ⟨u, huI, hadj⟩ := hci.2
        cases u with
        | leaf _ _ _ => exact hIg _ huI trivial
        | guard c' y k j =>
          obtain ⟨rfl, p, hpx, haddr, _⟩ :=
            (g.fullGraph_leaf_guard_adj_iff hH π x c i c' y k j).mp hadj
          have hy : g.guardPt p x c = y := congrArg (fun a => a.2.1) haddr
          have hk : g.binFin p x = k := congrArg (fun a => a.2.2) haddr
          subst hy; subst hk
          exact hsome (p, c) ⟨hpx, j, huI⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact le_trans (Nat.cast_nonneg lc) (le_max_left _ _)

/-- Fraction form of `guard_leaf_coverage`: when `LocalCoverBound H (γ * (b * lc))`,
    at most `max (1 / b) γ * (b * lc)` leaves are dominated at each position `x`. -/
theorem guard_leaf_coverage_frac {lc : ℕ} {gc : Fin g.b → ℕ}
    {H : SimpleGraph (LocalVertex g.b lc gc)} (hH : ValidLocalGraph H)
    {γ : ℝ} (hcov : LocalCoverBound H (γ * ((g.b * lc : ℕ) : ℝ)))
    (π : Fin g.t → g.Pt → BlockPerm g.b lc gc)
    {I : Finset (g.GridVertex lc gc)}
    (hI : Indep (g.fullGraph H π) I)
    (hIg : ∀ u ∈ I, ¬ u.isLeaf)
    (x : g.Pt) :
    ((g.dominatedLeavesAt H π I x).card : ℝ) ≤
      max (1 / (g.b : ℝ)) γ * ((g.b * lc : ℕ) : ℝ) := by
  have hbpos : (0 : ℝ) < (g.b : ℝ) := by
    have := g.hb; exact_mod_cast (by omega : 0 < g.b)
  have h1 : (lc : ℝ) = (1 / (g.b : ℝ)) * ((g.b * lc : ℕ) : ℝ) := by
    push_cast; field_simp
  refine (g.guard_leaf_coverage hH hcov π hI hIg x).trans ?_
  rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg _), ← h1]

end GridParams

/-! ### Bridge from `LeafGuard b n` to `LocalVertex b lc gc` -/

/-- Pack any valid `LeafGuard b n` whose leaf color classes all have size `lc` and guard
    color classes have sizes `gc j` into a `ValidLocalGraph` on `LocalVertex b lc gc`,
    preserving `LocalCoverBound` and exact Bernoulli hitting probability. -/
theorem leafGuard_to_local {b n lc : ℕ} {gc : Fin b → ℕ}
    (F : LeafGuard b n) (hV : F.Valid)
    (hlc : ∀ j, (F.leafColor j).card = lc)
    (hgc : ∀ j, (F.guardColor j).card = gc j)
    {r : ℝ} (hcov : F.CoverBound r) :
    ∃ (H : SimpleGraph (LocalVertex b lc gc)),
      ValidLocalGraph H ∧
      LocalCoverBound H r ∧
      (∀ p : ℝ, bernoulliProbability p (Hits H) = hitWeight F.graph p) := by
  let eL : ∀ j : Fin b, Fin lc ≃ {v : Fin n // v ∈ F.leafColor j} := fun j =>
    Fintype.equivOfCardEq (by simp [hlc j])
  let eG : ∀ j : Fin b, Fin (gc j) ≃ {v : Fin n // v ∈ F.guardColor j} := fun j =>
    Fintype.equivOfCardEq (by simp [hgc j])
  let e : LocalVertex b lc gc ≃ Fin n :=
    { toFun
        | Sum.inl (c, i) => (eL c i).1
        | Sum.inr ⟨c, i⟩ => (eG c i).1
      invFun := fun v =>
        if hv : v ∈ F.leaves then
          Sum.inl (F.color v, (eL (F.color v)).symm ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩)
        else
          Sum.inr ⟨F.color v, (eG (F.color v)).symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, rfl⟩⟩⟩
      left_inv := by
        rintro (⟨c, i⟩ | ⟨c, i⟩)
        · have hm := Finset.mem_filter.mp (eL c i).2
          have hv : (eL c i).1 ∈ F.leaves := hm.1
          have hc : F.color (eL c i).1 = c := hm.2
          simp only [hv, ↓reduceDIte]
          have auxL : ∀ (c' : Fin b) (_ : c' = c) (hp : (eL c i).1 ∈ F.leafColor c'),
              (c', (eL c').symm ⟨(eL c i).1, hp⟩) = (c, i) := by
            rintro _ rfl hp; simp
          exact congrArg Sum.inl (auxL _ hc _)
        · have hm := Finset.mem_filter.mp (eG c i).2
          have hv : (eG c i).1 ∉ F.leaves := hm.2.1
          have hc : F.color (eG c i).1 = c := hm.2.2
          simp only [hv, ↓reduceDIte]
          have auxG : ∀ (c' : Fin b) (_ : c' = c) (hp : (eG c i).1 ∈ F.guardColor c'),
              (⟨c', (eG c').symm ⟨(eG c i).1, hp⟩⟩ : Σ j, Fin (gc j)) = ⟨c, i⟩ := by
            rintro _ rfl hp; simp
          exact congrArg Sum.inr (auxG _ hc _)
      right_inv := fun v => by
        by_cases hv : v ∈ F.leaves <;> simp [hv] }
  let H : SimpleGraph (LocalVertex b lc gc) :=
    { Adj := fun u v => F.graph.Adj (e u) (e v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => F.graph.loopless.irrefl (e u) h⟩ }
  refine ⟨H, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro c₁ i₁ c₂ i₂ hadj
      exact hV.1 _ (Finset.mem_filter.mp (eL c₁ i₁).2).1
        _ (Finset.mem_filter.mp (eL c₂ i₂).2).1 hadj
    · intro c i₁ i₂ hadj
      exact hV.2.1 c _ (eG c i₁).2 _ (eG c i₂).2 hadj
    · intro c₁ i₁ c₂ i₂ hadj
      have h1 := Finset.mem_filter.mp (eL c₁ i₁).2
      have h2 := Finset.mem_filter.mp (eG c₂ i₂).2
      exact (h1.2.symm.trans (hV.2.2 _ _ h2.2.1 h1.1 hadj.symm).symm).trans h2.2.2
  · intro I hI hIg
    let I' : Finset (Fin n) := I.map e.toEmbedding
    have hI'_indep : Indep F.graph I' := by
      intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
      exact hI u hu v hv
    have hI'_guard : ∀ x ∈ I', x ∉ F.leaves := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨c, i, rfl⟩ := hIg u hu
      exact (Finset.mem_filter.mp (eG c i).2).2.1
    have hcard : (Finset.univ.filter fun ci : Fin b × Fin lc =>
        ∃ u ∈ I, H.Adj (Sum.inl ci) u).card ≤ (F.dominated I').card := by
      refine Finset.card_le_card_of_injOn (fun ci => e (Sum.inl ci)) (fun ci hci => ?_)
        (fun a _ b _ h => by
          have := e.injective h
          exact Sum.inl.inj this)
      rw [Finset.mem_coe, Finset.mem_filter] at hci
      obtain ⟨u, huI, hadj⟩ := hci.2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (eL ci.1 ci.2).2).1, e u, Finset.mem_map_of_mem _ huI, hadj.symm⟩)
    exact (Nat.cast_le.mpr hcard).trans (hcov I' hI'_indep hI'_guard)
  · intro p
    rw [hitWeight_eq_bernoulliProbability]
    unfold bernoulliProbability
    refine Finset.sum_equiv (Equiv.finsetCongr e) (fun _ => by simp) (fun T _ => ?_)
    have hcard_T : (Equiv.finsetCongr e T).card = T.card := Finset.card_map _
    have hcard_X : Fintype.card (LocalVertex b lc gc) = Fintype.card (Fin n) := Fintype.card_congr e
    have hw : bernoulliWeight p T = bernoulliWeight p (Equiv.finsetCongr e T) := by
      rw [bernoulliWeight_eq_pow, bernoulliWeight_eq_pow, hcard_T, hcard_X]
    have hhits : Hits H T ↔ Hits F.graph (Equiv.finsetCongr e T) := by
      constructor
      · intro hT S' hS'
        let S : Finset (LocalVertex b lc gc) := S'.map e.symm.toEmbedding
        have hS : MIS H S := by
          refine (mis_map_equiv H e F.graph (fun _ _ => Iff.rfl) S).mpr ?_
          convert hS' using 1
          ext x; simp [S]
        obtain ⟨u, huS, huT⟩ := hT S hS
        obtain ⟨x, hxS', hux⟩ := Finset.mem_map.mp huS
        have hxe : e u = x := by rw [← hux]; simp
        exact ⟨x, hxS', hxe ▸ Finset.mem_map_of_mem e.toEmbedding huT⟩
      · intro hT S hS
        have hS' : MIS F.graph (S.map e.toEmbedding) :=
          (mis_map_equiv H e F.graph (fun _ _ => Iff.rfl) S).mp hS
        obtain ⟨x, hxS', hxT⟩ := hT _ hS'
        obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp hxS'
        obtain ⟨v, hvT, huv⟩ := Finset.mem_map.mp hxT
        exact ⟨u, huS, e.injective huv ▸ hvT⟩
    by_cases h : Hits H T
    · rw [ite_eq_left h, ite_eq_left (hhits.mp h), hw]
    · rw [ite_eq_right h, ite_eq_right (mt hhits.mpr h)]

end JSP496
