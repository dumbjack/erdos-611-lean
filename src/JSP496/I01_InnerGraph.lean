module

public import JSP496.G04_LeafCoverage
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/- I01: Inner two-scale graph construction — grid `fullGraph` augmented with `b`-colored
   copies of private `H`-clique names and placement selector names, plus `LeafGuard`
   packaging and exact part counts (`PIN-PROBABILITY.md` §Additional vertices and colors). -/

namespace JSP496

open scoped BigOperators
open OAI.LeanBlast.SecondKahnKalai
open GridParams (LocalVertex ValidLocalGraph BlockPerm)

attribute [local instance] Classical.propDecidable

noncomputable section

/-- A bijection between `Fin g.numBlocks` and the blocks of each placement `p`. -/
structure BlockIndex (g : GridParams) where
  pt : Fin g.t → Fin g.numBlocks → g.Pt
  isBlock : ∀ p j, g.isBlock p (pt p j)
  inj : ∀ p j₁ j₂, pt p j₁ = pt p j₂ → j₁ = j₂
  surj : ∀ p x, g.isBlock p x → ∃ j, pt p j = x

/-- Every `GridParams` admits a `BlockIndex` (by `g.card_blocks`). -/
theorem exists_blockIndex (g : GridParams) : Nonempty (BlockIndex g) := by
  have hex : ∀ p : Fin g.t, ∃ e : Fin g.numBlocks ≃ {x : g.Pt // g.isBlock p x}, True := by
    intro p
    refine ⟨Fintype.equivOfCardEq ?_, trivial⟩
    rw [Fintype.card_fin, ← g.card_blocks p, Fintype.card_subtype]
    rfl
  choose e _ using hex
  refine ⟨⟨fun p j => (e p j).1, fun p j => (e p j).2, ?_, ?_⟩⟩
  · intro p j₁ j₂ h
    exact (e p).injective (Subtype.ext h)
  · intro p x hx
    exact ⟨(e p).symm ⟨x, hx⟩, congrArg Subtype.val ((e p).apply_symm_apply ⟨x, hx⟩)⟩

/-- Uncolored additional names in the inner two-scale graph:
    `priv p j k` = `k`-th copy of private site `j` in placement `p`;
    `sel p i k` = `(i, k)`-th selector name for placement `p` (`a * w` selectors per placement). -/
inductive InnerName (t a w : ℕ) where
  | priv (p : Fin t) (j : Fin a) (copy : Fin w)
  | sel (p : Fin t) (idx : Fin a) (copy : Fin w)
  deriving DecidableEq

/-- Equivalence exposing the `Fintype` structure and cardinality of `InnerName t a w`. -/
def innerNameEquiv (t a w : ℕ) :
    InnerName t a w ≃ (Fin t × Fin a × Fin w) ⊕ (Fin t × Fin a × Fin w) where
  toFun
    | .priv p j k => Sum.inl (p, j, k)
    | .sel p i k => Sum.inr (p, i, k)
  invFun
    | Sum.inl (p, j, k) => .priv p j k
    | Sum.inr (p, i, k) => .sel p i k
  left_inv nm := by cases nm <;> rfl
  right_inv x := by rcases x with ⟨p, j, k⟩ | ⟨p, i, k⟩ <;> rfl

instance instFintypeInnerName (t a w : ℕ) : Fintype (InnerName t a w) :=
  Fintype.ofEquiv _ (innerNameEquiv t a w).symm

theorem card_innerName (t a w : ℕ) :
    Fintype.card (InnerName t a w) = 2 * t * a * w := by
  rw [Fintype.card_congr (innerNameEquiv t a w)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Vertices of the inner two-scale graph. -/
abbrev InnerVertex (g : GridParams) (m gsz w : ℕ) :=
  g.GridVertex m (fun _ => gsz) ⊕ (InnerName g.t g.numBlocks w × Fin g.b)

/-- Whether an `InnerVertex` is a leaf. -/
def InnerVertex.isLeaf {g : GridParams} {m gsz w : ℕ} : InnerVertex g m gsz w → Prop
  | Sum.inl (.leaf _ _ _) => True
  | _ => False

/-- Color (in `Fin g.b`) of an `InnerVertex`. -/
def InnerVertex.color {g : GridParams} {m gsz w : ℕ} : InnerVertex g m gsz w → Fin g.b
  | Sum.inl (.leaf _ c _) => c
  | Sum.inl (.guard c _ _ _) => c
  | Sum.inr (_, c) => c

/-- Pre-coloring adjacency between two `InnerName`s. -/
def innerNameAdj {t a w : ℕ} (Hidx : SimpleGraph (Fin a)) :
    InnerName t a w → InnerName t a w → Prop
  | .priv p₁ j₁ k₁, .priv p₂ j₂ k₂ =>
      p₁ ≠ p₂ ∨ (j₁ = j₂ ∧ k₁ ≠ k₂) ∨ Hidx.Adj j₁ j₂
  | .sel p₁ i₁ k₁, .sel p₂ i₂ k₂ =>
      (p₁, i₁, k₁) ≠ (p₂, i₂, k₂)
  | .sel p₁ _ _, .priv p₂ _ _ => p₁ ≠ p₂
  | .priv p₁ _ _, .sel p₂ _ _ => p₁ ≠ p₂

theorem innerNameAdj_symm {t a w : ℕ} {Hidx : SimpleGraph (Fin a)}
    {n₁ n₂ : InnerName t a w} (h : innerNameAdj Hidx n₁ n₂) : innerNameAdj Hidx n₂ n₁ := by
  cases n₁ <;> cases n₂
  · rcases h with hp | ⟨hj, hk⟩ | ha
    · exact Or.inl hp.symm
    · exact Or.inr (Or.inl ⟨hj.symm, hk.symm⟩)
    · exact Or.inr (Or.inr ha.symm)
  · exact h.symm
  · exact h.symm
  · exact h.symm

theorem innerNameAdj_irrefl {t a w : ℕ} {Hidx : SimpleGraph (Fin a)}
    (n : InnerName t a w) : ¬ innerNameAdj Hidx n n := by
  cases n with
  | priv p j k =>
    rintro (hp | ⟨_, hk⟩ | ha)
    · exact hp rfl
    · exact hk rfl
    · exact Hidx.loopless.irrefl j ha
  | sel p i k =>
    intro h; exact h rfl

/-- Pre-coloring adjacency between a physical grid vertex and an `InnerName`. -/
def innerGridNameAdj {g : GridParams} {m gsz w : ℕ}
    (idx : BlockIndex g) (Hidx : SimpleGraph (Fin g.numBlocks))
    (v : g.GridVertex m (fun _ => gsz)) : InnerName g.t g.numBlocks w → Prop
  | .priv p j _ => ∃ j' : Fin g.numBlocks, Hidx.Adj j j' ∧ g.inBlock p (idx.pt p j') v
  | .sel p _ _ => ¬ g.inPlacement p v

/-- Colored adjacency between a physical grid vertex and a colored `InnerName` copy. -/
def innerGridWordAdj {g : GridParams} {m gsz w : ℕ}
    (idx : BlockIndex g) (Hidx : SimpleGraph (Fin g.numBlocks))
    (v : g.GridVertex m (fun _ => gsz)) (nc : InnerName g.t g.numBlocks w × Fin g.b) : Prop :=
  match v with
  | .leaf _ c _ => c = nc.2 ∧ innerGridNameAdj idx Hidx v nc.1
  | .guard c _ _ _ => c ≠ nc.2 ∧ innerGridNameAdj idx Hidx v nc.1

/-- The inner two-scale graph on `InnerVertex g m gsz w`. -/
def innerGraph {g : GridParams} {m gsz w : ℕ}
    (F : SimpleGraph (LocalVertex g.b m (fun _ => gsz)))
    (π : Fin g.t → g.Pt → BlockPerm g.b m (fun _ => gsz))
    (idx : BlockIndex g) (Hidx : SimpleGraph (Fin g.numBlocks)) :
    SimpleGraph (InnerVertex g m gsz w) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inl b => (g.fullGraph F π).Adj a b
    | Sum.inl a, Sum.inr b => innerGridWordAdj idx Hidx a b
    | Sum.inr a, Sum.inl b => innerGridWordAdj idx Hidx b a
    | Sum.inr (n₁, c₁), Sum.inr (n₂, c₂) => c₁ ≠ c₂ ∧ innerNameAdj Hidx n₁ n₂
  symm := ⟨by
    rintro (a | ⟨n₁, c₁⟩) (b | ⟨n₂, c₂⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, innerNameAdj_symm h.2⟩⟩
  loopless := ⟨by
    rintro (a | ⟨n, c⟩) h
    · exact (g.fullGraph F π).loopless.irrefl a h
    · exact h.1 rfl⟩

/-- Cardinality of each leaf color class (`m * M`) and each guard color class
    (`L * M * gsz + 2 * t * a * w`), and packaging `innerGraph` as a `LeafGuard g.b N`. -/
theorem innerGraph_to_leafGuard {g : GridParams} {m gsz w : ℕ}
    {F : SimpleGraph (LocalVertex g.b m (fun _ => gsz))} (hF : ValidLocalGraph F)
    (π : Fin g.t → g.Pt → BlockPerm g.b m (fun _ => gsz))
    (idx : BlockIndex g) (Hidx : SimpleGraph (Fin g.numBlocks))
    {rcov : ℝ}
    (hcov : ∀ I : Finset (InnerVertex g m gsz w), Indep (innerGraph F π idx Hidx) I →
      (∀ u ∈ I, ¬ u.isLeaf) →
      ((Finset.univ.filter fun u : InnerVertex g m gsz w =>
          u.isLeaf ∧ ∃ v ∈ I, (innerGraph F π idx Hidx).Adj v u).card : ℝ) ≤ rcov) :
    let N : ℕ := Fintype.card (InnerVertex g m gsz w)
    ∃ LG : LeafGuard g.b N,
      LG.Valid ∧
      LG.leaves.card = g.b * (m * g.M) ∧
      (∀ j, (LG.leafColor j).card = m * g.M ∧
        (LG.guardColor j).card = g.L * g.M * gsz + 2 * g.t * g.numBlocks * w) ∧
      LG.CoverBound rcov ∧
      (∀ p : ℝ, hitWeight LG.graph p = bernoulliProbability p (Hits (innerGraph (w := w) F π idx Hidx))) := by
  intro N
  let e : InnerVertex g m gsz w ≃ Fin N := Fintype.equivFin (InnerVertex g m gsz w)
  let G : SimpleGraph (InnerVertex g m gsz w) := innerGraph (w := w) F π idx Hidx
  let LG : LeafGuard g.b N :=
    { graph :=
        { Adj := fun u v => G.Adj (e.symm u) (e.symm v)
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun u h => G.loopless.irrefl (e.symm u) h⟩ }
      leaves := Finset.univ.filter fun u => (e.symm u).isLeaf
      color := fun u => (e.symm u).color }
  have hmem_leaf : ∀ u : Fin N, u ∈ LG.leaves ↔ (e.symm u).isLeaf := fun u => by
    simp [LG]
  have hval : LG.Valid := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu v hv hadj
      have hul := (hmem_leaf u).mp hu
      have hvl := (hmem_leaf v).mp hv
      cases hu' : e.symm u with
      | inr _ => rw [hu'] at hul; exact hul
      | inl a =>
        cases a with
        | guard _ _ _ _ => rw [hu'] at hul; exact hul
        | leaf x₁ c₁ i₁ =>
          cases hv' : e.symm v with
          | inr _ => rw [hv'] at hvl; exact hvl
          | inl b =>
            cases b with
            | guard _ _ _ _ => rw [hv'] at hvl; exact hvl
            | leaf x₂ c₂ i₂ =>
              exact g.fullGraph_leaves_indep hF π x₁ x₂ c₁ c₂ i₁ i₂
                (by simpa [LG, G, innerGraph, hu', hv'] using hadj)
    · intro j u hu v hv hadj
      rcases Finset.mem_filter.mp hu with ⟨_, hunl, huc⟩
      rcases Finset.mem_filter.mp hv with ⟨_, hvnl, hvc⟩
      rw [hmem_leaf] at hunl hvnl
      cases hu' : e.symm u with
      | inl a =>
        cases a with
        | leaf _ _ _ => exact hunl (by simp [hu', InnerVertex.isLeaf])
        | guard c₁ y₁ k₁ i₁ =>
          have ec₁ : c₁ = j := by simpa [LG, hu', InnerVertex.color] using huc
          cases hv' : e.symm v with
          | inl b =>
            cases b with
            | leaf _ _ _ => exact hvnl (by simp [hv', InnerVertex.isLeaf])
            | guard c₂ y₂ k₂ i₂ =>
              have ec₂ : c₂ = j := by simpa [LG, hv', InnerVertex.color] using hvc
              have hfg : (g.fullGraph F π).Adj (.guard c₁ y₁ k₁ i₁) (.guard c₂ y₂ k₂ i₂) := by
                simpa [LG, G, innerGraph, hu', hv'] using hadj
              rw [ec₁, ec₂] at hfg
              exact g.fullGraph_guard_color_indep hF π j y₁ y₂ k₁ k₂ i₁ i₂ hfg
          | inr nb =>
            have ec₂ : nb.2 = j := by simpa [LG, hv', InnerVertex.color] using hvc
            dsimp only [LG, G] at hadj; rw [hu', hv'] at hadj; exact hadj.1 (ec₁.trans ec₂.symm)
      | inr na =>
        have ec₁ : na.2 = j := by simpa [LG, hu', InnerVertex.color] using huc
        cases hv' : e.symm v with
        | inl b =>
          cases b with
          | leaf _ _ _ => exact hvnl (by simp [hv', InnerVertex.isLeaf])
          | guard c₂ y₂ k₂ i₂ =>
            have ec₂ : c₂ = j := by simpa [LG, hv', InnerVertex.color] using hvc
            dsimp only [LG, G] at hadj; rw [hu', hv'] at hadj; exact hadj.1 (ec₂.trans ec₁.symm)
        | inr nb =>
          have ec₂ : nb.2 = j := by simpa [LG, hv', InnerVertex.color] using hvc
          dsimp only [LG, G] at hadj; rw [hu', hv'] at hadj; exact hadj.1 (ec₁.trans ec₂.symm)
    · intro u v hunl hvl hadj
      rw [hmem_leaf] at hunl hvl
      cases hv' : e.symm v with
      | inr _ => rw [hv'] at hvl; exact hvl.elim
      | inl b =>
        cases b with
        | guard _ _ _ _ => rw [hv'] at hvl; exact hvl.elim
        | leaf x₂ c₂ i₂ =>
          cases hu' : e.symm u with
          | inl a =>
            cases a with
            | leaf _ _ _ => exact (hunl (by simp [hu', InnerVertex.isLeaf])).elim
            | guard c₁ y₁ k₁ i₁ =>
              have hfg : (g.fullGraph F π).Adj (.leaf x₂ c₂ i₂) (.guard c₁ y₁ k₁ i₁) :=
                (by simpa [LG, G, innerGraph, hu', hv'] using hadj :
                  (g.fullGraph F π).Adj _ _).symm
              simpa [LG, hu', hv', InnerVertex.color] using
                (g.fullGraph_leaf_guard_same_color hF π hfg).symm
          | inr na =>
            dsimp only [LG, G] at hadj; rw [hu', hv'] at hadj; simpa [LG, hu', hv', InnerVertex.color] using hadj.1.symm
  have hlc : ∀ j : Fin g.b, (LG.leafColor j).card = m * g.M := by
    intro j
    rw [show m * g.M = (Finset.univ : Finset (g.Pt × Fin m)).card by
      simp [Fintype.card_prod, g.card_Pt, mul_comm]]
    refine (Finset.card_bij (fun xi _ => e (Sum.inl (.leaf xi.1 j xi.2))) ?_ ?_ ?_).symm
    · intro xi _
      exact Finset.mem_filter.mpr ⟨(hmem_leaf _).mpr (by simp [InnerVertex.isLeaf]),
        by simp [LG, InnerVertex.color]⟩
    · intro xi₁ _ xi₂ _ h
      have h' := e.injective h
      injection h' with h''
      injection h'' with hx _ hi
      exact Prod.ext hx hi
    · intro u hu
      have hc : (e.symm u).color = j := (Finset.mem_filter.mp hu).2
      have hl : (e.symm u).isLeaf := (hmem_leaf u).mp (Finset.mem_filter.mp hu).1
      cases h : e.symm u with
      | inl a =>
        cases a with
        | leaf x c i =>
          have hcj : c = j := by simpa [h, InnerVertex.color] using hc
          refine ⟨(x, i), Finset.mem_univ _, ?_⟩
          rw [← hcj, ← h]; exact e.apply_symm_apply u
        | guard _ _ _ _ => rw [h] at hl; exact hl.elim
      | inr _ => rw [h] at hl; exact hl.elim
  have hleaves_card : LG.leaves.card = g.b * (m * g.M) := by
    have hpart : LG.leaves = Finset.univ.biUnion LG.leafColor := by
      ext u
      simp [LeafGuard.leafColor]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin g.b)) LG.leafColor := by
      intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro u h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl fun j _ => hlc j,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hgc : ∀ j : Fin g.b,
      (LG.guardColor j).card = g.L * g.M * gsz + 2 * g.t * g.numBlocks * w := by
    intro j
    rw [show g.L * g.M * gsz + 2 * g.t * g.numBlocks * w =
        (Finset.univ : Finset ((g.Pt × Fin g.L × Fin gsz) ⊕ InnerName g.t g.numBlocks w)).card by
      simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, g.card_Pt,
        Fintype.card_fin, card_innerName]
      ring]
    let f : (g.Pt × Fin g.L × Fin gsz) ⊕ InnerName g.t g.numBlocks w → Fin N :=
      fun x => match x with
        | Sum.inl (y, k, i) => e (Sum.inl (.guard j y k i))
        | Sum.inr nm => e (Sum.inr (nm, j))
    refine (Finset.card_bij (fun x _ => f x) ?_ ?_ ?_).symm
    · rintro (⟨y, k, i⟩ | nm) _
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp [f, LG, InnerVertex.color]⟩
        intro hl; exact (by simpa [f, InnerVertex.isLeaf] using (hmem_leaf _).mp hl : False)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp [f, LG, InnerVertex.color]⟩
        intro hl; exact (by simpa [f, InnerVertex.isLeaf] using (hmem_leaf _).mp hl : False)
    · rintro (⟨y₁, k₁, i₁⟩ | nm₁) _ (⟨y₂, k₂, i₂⟩ | nm₂) _ h
      · have h' := e.injective h; injection h' with h''; injection h'' with _ hy hk hi
        subst hy; subst hk; subst hi; rfl
      · exact nomatch e.injective h
      · exact nomatch e.injective h
      · have h' := e.injective h; injection h' with h''; injection h'' with hnm _; subst hnm; rfl
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_, hunl, huc⟩
      cases h : e.symm u with
      | inl a =>
        cases a with
        | guard c y k i =>
          have hcj : c = j := by simpa [LG, h, InnerVertex.color] using huc
          refine ⟨Sum.inl (y, k, i), Finset.mem_univ _, ?_⟩
          dsimp only [f]; rw [← hcj, ← h]; exact e.apply_symm_apply u
        | leaf _ _ _ => exact (hunl ((hmem_leaf u).mpr (by simp [h, InnerVertex.isLeaf]))).elim
      | inr nc =>
        rcases nc with ⟨nm, c⟩
        have hcj : c = j := by simpa [LG, h, InnerVertex.color] using huc
        refine ⟨Sum.inr nm, Finset.mem_univ _, ?_⟩
        dsimp only [f]; rw [← hcj, ← h]; exact e.apply_symm_apply u
  refine ⟨LG, hval, hleaves_card, fun j => ⟨hlc j, hgc j⟩, ?_, ?_⟩
  · intro I hI hIg
    let I' : Finset (InnerVertex g m gsz w) := I.map e.symm.toEmbedding
    have hI'_ind : Indep G I' := by
      intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
      exact hI u hu v hv
    have hI'_nl : ∀ x ∈ I', ¬ x.isLeaf := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      exact fun hl => hIg u hu ((hmem_leaf u).mpr hl)
    have hle : (LG.dominated I).card ≤
        (Finset.univ.filter fun u : InnerVertex g m gsz w =>
          u.isLeaf ∧ ∃ v ∈ I', G.Adj v u).card := by
      refine Finset.card_le_card_of_injOn (fun u => e.symm u) (fun u hu => ?_)
        (fun a _ b _ h => e.symm.injective h)
      rw [Finset.mem_coe, LeafGuard.dominated, Finset.mem_filter] at hu
      obtain ⟨hul, v, hvI, hadj⟩ := hu
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hmem_leaf u).mp hul, e.symm v, Finset.mem_map_of_mem _ hvI, hadj⟩)
    exact (Nat.cast_le.mpr hle).trans (hcov I' hI'_ind hI'_nl)
  · intro p
    rw [hitWeight_eq_bernoulliProbability]
    unfold bernoulliProbability
    refine Finset.sum_equiv (Equiv.finsetCongr e.symm) (fun _ => by simp) (fun T _ => ?_)
    have hcard_T : (Equiv.finsetCongr e.symm T).card = T.card := Finset.card_map _
    have hcard_X : Fintype.card (Fin N) = Fintype.card (InnerVertex g m gsz w) :=
      Fintype.card_congr e.symm
    have hw : bernoulliWeight p T = bernoulliWeight p (Equiv.finsetCongr e.symm T) := by
      rw [bernoulliWeight_eq_pow, bernoulliWeight_eq_pow, hcard_T, hcard_X]
    have hhits : Hits LG.graph T ↔ Hits G (Equiv.finsetCongr e.symm T) := by
      constructor
      · intro hT S' hS'
        let S : Finset (Fin N) := S'.map e.toEmbedding
        have hS : MIS LG.graph S := by
          refine (mis_map_equiv LG.graph e.symm G (fun _ _ => Iff.rfl) S).mpr ?_
          convert hS' using 1
          ext x; simp [S]
        obtain ⟨u, huS, huT⟩ := hT S hS
        obtain ⟨x, hxS', rfl⟩ := Finset.mem_map.mp huS
        refine ⟨x, hxS', ?_⟩
        simpa using Finset.mem_map_of_mem e.symm.toEmbedding huT
      · intro hT S hS
        have hS' : MIS G (S.map e.symm.toEmbedding) :=
          (mis_map_equiv LG.graph e.symm G (fun _ _ => Iff.rfl) S).mp hS
        obtain ⟨x, hxS', hxT⟩ := hT _ hS'
        obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp hxS'
        exact ⟨u, huS, by
          obtain ⟨v, hvT, huv⟩ := Finset.mem_map.mp hxT
          exact e.symm.injective huv ▸ hvT⟩
    by_cases h : Hits LG.graph T
    · rw [ite_eq_left h, ite_eq_left (hhits.mp h), hw]
    · rw [ite_eq_right h, ite_eq_right (mt hhits.mpr h)]

end

end JSP496
