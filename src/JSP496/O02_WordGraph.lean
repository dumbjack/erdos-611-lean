module

public import JSP496.G02_Grid

@[expose] public section

/- O02: Outer word-name graph construction, `(b + 1)`-partiteness, vertex count,
   and MIS lower bound (`LINEAR-TRANSVERSALS.md` §§Words for the final selection,
   The minimum size for arbitrary choices of words). -/

namespace JSP496

open scoped BigOperators

attribute [local instance] Classical.propDecidable

noncomputable section

/-- Length-`r` words over `ZMod ℓ`. -/
abbrev Word (r ℓ : ℕ) := Fin r → ZMod ℓ

/-- Hamming distance between two length-`r` words. -/
def hammingDist {r ℓ : ℕ} (w₁ w₂ : Word r ℓ) : ℕ :=
  (Finset.univ.filter fun i : Fin r => w₁ i ≠ w₂ i).card

theorem hammingDist_symm {r ℓ : ℕ} (w₁ w₂ : Word r ℓ) :
    hammingDist w₁ w₂ = hammingDist w₂ w₁ := by
  unfold hammingDist
  congr 1; ext i; simp [ne_comm]

/-- A single uncolored word-name `(placement, side, word, copy)`. -/
structure WordName (t r ℓ q : ℕ) where
  place : Fin t
  side : ZMod ℓ
  word : Word r ℓ
  copy : Fin q
  deriving DecidableEq

/-- Equivalence exposing the cardinality of `WordName t r ℓ q`. -/
def wordNameEquiv (t r ℓ q : ℕ) :
    WordName t r ℓ q ≃ Fin t × ZMod ℓ × Word r ℓ × Fin q where
  toFun n := (n.place, n.side, n.word, n.copy)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeWordName (t r ℓ q : ℕ) [NeZero ℓ] : Fintype (WordName t r ℓ q) :=
  Fintype.ofEquiv _ (wordNameEquiv t r ℓ q).symm

theorem card_wordName (t r ℓ q : ℕ) [NeZero ℓ] :
    Fintype.card (WordName t r ℓ q) = t * ℓ * ℓ ^ r * q := by
  rw [Fintype.card_congr (wordNameEquiv t r ℓ q)]
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card, Word, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ]
  ring

/-- Vertices of the outer graph: physical grid vertices plus `b`-colored copies of word names. -/
abbrev OuterVertex (g : GridParams) (lc : ℕ) (gc : Fin g.b → ℕ) (r ℓ q : ℕ) :=
  g.GridVertex lc gc ⊕ (WordName g.t r ℓ q × Fin g.b)

theorem card_outerVertex (g : GridParams) (lc : ℕ) (gc : Fin g.b → ℕ)
    (r ℓ q : ℕ) [NeZero ℓ] :
    Fintype.card (OuterVertex g lc gc r ℓ q) =
      g.M * (g.b * lc + g.L * ∑ c : Fin g.b, gc c) + g.b * ℓ * g.t * ℓ ^ r * q := by
  rw [Fintype.card_sum, g.card_gridVertex, Fintype.card_prod, card_wordName, Fintype.card_fin]
  ring

/-- A grouping of `r * ℓ` distinct blocks of each placement into `r` coordinates of `ℓ` labels. -/
structure BlockGrouping (g : GridParams) (r ℓ : ℕ) where
  pt : Fin g.t → Fin r → ZMod ℓ → g.Pt
  isBlock : ∀ p i α, g.isBlock p (pt p i α)
  inj : ∀ p i₁ α₁ i₂ α₂, pt p i₁ α₁ = pt p i₂ α₂ → i₁ = i₂ ∧ α₁ = α₂

/-- Build a `BlockGrouping` whenever `r * ℓ ≤ g.numBlocks`. -/
theorem exists_blockGrouping (g : GridParams) (r ℓ : ℕ) [NeZero ℓ]
    (h : r * ℓ ≤ g.numBlocks) : Nonempty (BlockGrouping g r ℓ) := by
  have hex : ∀ p : Fin g.t, ∃ f : Fin r × ZMod ℓ ↪ {x : g.Pt // g.isBlock p x}, True := by
    intro p
    have hc1 : Fintype.card (Fin r × ZMod ℓ) = r * ℓ := by
      simp [Fintype.card_prod, ZMod.card]
    have hc2 : Fintype.card {x : g.Pt // g.isBlock p x} = g.numBlocks := by
      rw [← g.card_blocks p, Fintype.card_subtype]; rfl
    have hle : Fintype.card (Fin r × ZMod ℓ) ≤ Fintype.card {x : g.Pt // g.isBlock p x} := by
      omega
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
    exact ⟨f, trivial⟩
  choose f _ using hex
  refine ⟨⟨fun p i α => (f p (i, α)).1, fun p i α => (f p (i, α)).2, ?_⟩⟩
  intro p i₁ α₁ i₂ α₂ heq
  have hsub : f p (i₁, α₁) = f p (i₂, α₂) := Subtype.ext heq
  have hp := (f p).injective hsub
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-- Pre-coloring conflict between two word names. -/
def nameConflict {t r ℓ q : ℕ} (d0 : ℕ) (n₁ n₂ : WordName t r ℓ q) : Prop :=
  n₁ ≠ n₂ ∧ ¬ (n₁.place = n₂.place ∧ n₁.side ≠ n₂.side ∧ hammingDist n₁.word n₂.word ≤ d0)

theorem nameConflict_symm {t r ℓ q : ℕ} {d0 : ℕ} {n₁ n₂ : WordName t r ℓ q}
    (h : nameConflict d0 n₁ n₂) : nameConflict d0 n₂ n₁ := by
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨hp, hs, hd⟩
  rw [hammingDist_symm] at hd
  exact h.2 ⟨hp.symm, hs.symm, hd⟩

/-- A word `w` at placement `p` retains grid vertex `v` iff `v` lies in block `grp.pt p i α`
    for some coordinate `i` and label `α ≠ w i`. -/
def retains {g : GridParams} {lc : ℕ} {gc : Fin g.b → ℕ} {r ℓ : ℕ}
    (grp : BlockGrouping g r ℓ) (p : Fin g.t) (w : Word r ℓ) (v : g.GridVertex lc gc) : Prop :=
  ∃ (i : Fin r) (α : ZMod ℓ), α ≠ w i ∧ g.inBlock p (grp.pt p i α) v

/-- Pre-coloring/colored edge between a grid vertex and a colored word copy. -/
def gridWordAdj {g : GridParams} {lc : ℕ} {gc : Fin g.b → ℕ} {r ℓ q : ℕ}
    (grp : BlockGrouping g r ℓ) (v : g.GridVertex lc gc) (nc : WordName g.t r ℓ q × Fin g.b) :
    Prop :=
  match v with
  | .leaf _ c _ => c = nc.2 ∧ ¬ retains grp nc.1.place nc.1.word v
  | .guard c _ _ _ => c ≠ nc.2 ∧ ¬ retains grp nc.1.place nc.1.word v

/-- The outer graph obtained by adding colored word-name copies to a grid graph `G_grid`. -/
def outerGraph {g : GridParams} {lc : ℕ} {gc : Fin g.b → ℕ} {r ℓ q : ℕ}
    (G_grid : SimpleGraph (g.GridVertex lc gc)) (grp : BlockGrouping g r ℓ) (d0 : ℕ) :
    SimpleGraph (OuterVertex g lc gc r ℓ q) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inl b => G_grid.Adj a b
    | Sum.inl a, Sum.inr b => gridWordAdj grp a b
    | Sum.inr a, Sum.inl b => gridWordAdj grp b a
    | Sum.inr (n₁, c₁), Sum.inr (n₂, c₂) => c₁ ≠ c₂ ∧ nameConflict d0 n₁ n₂
  symm := ⟨by
    rintro (a | ⟨n₁, c₁⟩) (b | ⟨n₂, c₂⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, nameConflict_symm h.2⟩⟩
  loopless := ⟨by
    rintro (a | ⟨n, c⟩) h
    · exact G_grid.loopless.irrefl a h
    · exact h.1 rfl⟩

/-- `outerGraph` is `(b + 1)`-partite whenever `G_grid` has independent leaves and
    independent monochromatic guard classes. -/
theorem outerGraph_multipartite {g : GridParams} {lc : ℕ} {gc : Fin g.b → ℕ} {r ℓ q : ℕ}
    (G_grid : SimpleGraph (g.GridVertex lc gc)) (grp : BlockGrouping g r ℓ) (d0 : ℕ)
    (hleaf : ∀ x₁ c₁ i₁ x₂ c₂ i₂, ¬ G_grid.Adj (.leaf x₁ c₁ i₁) (.leaf x₂ c₂ i₂))
    (hguard : ∀ c y₁ k₁ i₁ y₂ k₂ i₂, ¬ G_grid.Adj (.guard c y₁ k₁ i₁) (.guard c y₂ k₂ i₂)) :
    Multipartite (outerGraph G_grid grp d0 (q := q)) (g.b + 1) := by
  let col : OuterVertex g lc gc r ℓ q → Fin (g.b + 1)
    | Sum.inl (.leaf _ _ _) => 0
    | Sum.inl (.guard c _ _ _) => c.succ
    | Sum.inr (_, c) => c.succ
  refine ⟨col, ?_⟩
  rintro (a | ⟨n₁, c₁⟩) (b | ⟨n₂, c₂⟩) h
  · cases a with
    | leaf x₁ c₁ i₁ =>
      cases b with
      | leaf x₂ c₂ i₂ => exact (hleaf _ _ _ _ _ _ h).elim
      | guard c₂ y₂ k₂ i₂ => exact (Fin.succ_ne_zero c₂).symm
    | guard c₁ y₁ k₁ i₁ =>
      cases b with
      | leaf x₂ c₂ i₂ => exact Fin.succ_ne_zero c₁
      | guard c₂ y₂ k₂ i₂ =>
        intro heq
        have hc : c₁ = c₂ := Fin.succ_injective _ heq
        subst hc
        exact hguard _ _ _ _ _ _ _ h
  · cases a with
    | leaf _ _ _ => exact (Fin.succ_ne_zero c₂).symm
    | guard c₁ _ _ _ =>
      intro heq
      exact h.1 (Fin.succ_injective _ heq)
  · cases b with
    | leaf _ _ _ => exact Fin.succ_ne_zero c₁
    | guard c₂ _ _ _ =>
      intro heq
      exact h.1 (Fin.succ_injective _ heq).symm
  · intro heq
    exact h.1 (Fin.succ_injective _ heq)

/-- Distinct colors in `Fin m` when `2 ≤ m`. -/
theorem exists_ne_color {m : ℕ} (hm : 2 ≤ m) (c : Fin m) : ∃ c' : Fin m, c' ≠ c := by
  by_cases h0 : c.val = 0
  · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
    have := congrArg Fin.val h; dsimp at this; omega
  · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
    have := congrArg Fin.val h; dsimp at this; omega

/-- Helper: given a set of leaf positions `U` at each of which at most `16 + ℓ` leaf-color
    slices (`(16 + ℓ) * lc` leaves) are dominated, any `MIS` of `outerGraph` has at least
    `U.card * (b - (16 + ℓ)) * lc` vertices. -/
private theorem card_mis_ge_of_good_positions {g : GridParams} {lc : ℕ} {gc : Fin g.b → ℕ}
    {r ℓ q : ℕ} {G_grid : SimpleGraph (g.GridVertex lc gc)}
    {grp : BlockGrouping g r ℓ} {d0 : ℕ}
    {S : Finset (OuterVertex g lc gc r ℓ q)}
    (hS : MIS (outerGraph G_grid grp d0) S)
    (hleaf : ∀ x₁ c₁ i₁ x₂ c₂ i₂, ¬ G_grid.Adj (.leaf x₁ c₁ i₁) (.leaf x₂ c₂ i₂))
    (U : Finset g.Pt) (k : ℝ)
    (hgood : ∀ x ∈ U,
      ((Finset.univ.filter fun ci : Fin g.b × Fin lc =>
          ∃ u ∈ S, (outerGraph G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card : ℝ) ≤
        k) :
    (U.card : ℝ) * ((g.b : ℝ) * (lc : ℝ) - k) ≤ (S.card : ℝ) := by
  let keep (x : g.Pt) : Finset (OuterVertex g lc gc r ℓ q) :=
    (Finset.univ.filter fun ci : Fin g.b × Fin lc =>
      ∀ u ∈ S, ¬ (outerGraph G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).image
      fun ci => Sum.inl (.leaf x ci.1 ci.2)
  have hsub : U.biUnion keep ⊆ S := by
    intro v hv
    obtain ⟨x, _, hvx⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨ci, hci, rfl⟩ := Finset.mem_image.mp hvx
    exact mem_mis_of_no_adj hS (Finset.mem_filter.mp hci).2
  have hdisj : Set.PairwiseDisjoint (U : Set g.Pt) keep := by
    intro x₁ _ x₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨ci₁, _, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨ci₂, _, heq⟩ := Finset.mem_image.mp hv₂
    simp only [Sum.inl.injEq, GridParams.GridVertex.leaf.injEq] at heq
    exact hne heq.1.symm
  have hkeep_card : ∀ x ∈ U, (g.b : ℝ) * (lc : ℝ) - k ≤ ((keep x).card : ℝ) := by
    intro x hx
    have hinj : Function.Injective (fun ci : Fin g.b × Fin lc =>
        (Sum.inl (.leaf x ci.1 ci.2) : OuterVertex g lc gc r ℓ q)) := by
      intro a b hab
      simp only [Sum.inl.injEq, GridParams.GridVertex.leaf.injEq] at hab
      exact Prod.ext hab.2.1 hab.2.2
    rw [show (keep x).card = (Finset.univ.filter fun ci : Fin g.b × Fin lc =>
        ∀ u ∈ S, ¬ (outerGraph G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card from
      Finset.card_image_of_injective _ hinj]
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin g.b × Fin lc)))
      (p := fun ci : Fin g.b × Fin lc =>
        ∃ u ∈ S, (outerGraph G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2)))
    have hnot : (Finset.univ.filter fun ci : Fin g.b × Fin lc =>
          ¬ ∃ u ∈ S, (outerGraph G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))) =
        Finset.univ.filter fun ci : Fin g.b × Fin lc =>
          ∀ u ∈ S, ¬ (outerGraph G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2)) := by
      ext ci; simp
    rw [hnot] at hcomp
    have htot : (Finset.univ : Finset (Fin g.b × Fin lc)).card = g.b * lc := by simp
    rw [htot] at hcomp
    have hcompR : ((Finset.univ.filter fun ci : Fin g.b × Fin lc =>
          ∃ u ∈ S, (outerGraph G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card : ℝ) +
        ((Finset.univ.filter fun ci : Fin g.b × Fin lc =>
          ∀ u ∈ S, ¬ (outerGraph G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card : ℝ) =
        (g.b : ℝ) * (lc : ℝ) := by exact_mod_cast hcomp
    linarith [hgood x hx]
  have _ := hleaf
  calc (U.card : ℝ) * ((g.b : ℝ) * (lc : ℝ) - k)
      = ∑ _x ∈ U, ((g.b : ℝ) * (lc : ℝ) - k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ U, ((keep x).card : ℝ) := Finset.sum_le_sum hkeep_card
    _ = ((U.biUnion keep).card : ℝ) := by
          rw [Finset.card_biUnion hdisj]; push_cast; rfl
    _ ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub

/-- **O02 (Outer MIS lower bound):** Every maximal independent set of `outerGraph` has size
    at least `(r - r / ℓ) * (ℓ - 1) * (1 - (16 + ℓ) / b) * (b * lc)`. -/
theorem O02_mis_lower {g : GridParams} {lc : ℕ} {gc : Fin g.b → ℕ}
    {r ℓ q : ℕ} [NeZero ℓ]
    (G_grid : SimpleGraph (g.GridVertex lc gc)) (grp : BlockGrouping g r ℓ) (d0 : ℕ)
    (hℓ : 2 ≤ ℓ) (hb_ge : 16 + ℓ ≤ g.b) (hd0 : d0 * ℓ ^ 2 ≤ r) (hrℓ : r * ℓ ≤ g.M)
    (hleaf : ∀ x₁ c₁ i₁ x₂ c₂ i₂, ¬ G_grid.Adj (.leaf x₁ c₁ i₁) (.leaf x₂ c₂ i₂))
    (hcov : ∀ I : Finset (g.GridVertex lc gc), Indep G_grid I →
      (∀ v ∈ I, ∀ x c i, v ≠ .leaf x c i) →
      ∀ x : g.Pt,
        ((Finset.univ.filter fun ci : Fin g.b × Fin lc =>
            ∃ u ∈ I, G_grid.Adj u (.leaf x ci.1 ci.2)).card : ℝ) ≤ 16 * (lc : ℝ)) :
    MISLower (outerGraph G_grid grp d0 (q := q))
      (((r : ℝ) - (r : ℝ) / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) *
        (1 - (16 + (ℓ : ℝ)) / (g.b : ℝ)) * ((g.b : ℝ) * (lc : ℝ))) := by
  intro S hS
  have hb_pos : (0 : ℝ) < (g.b : ℝ) := by exact_mod_cast (by omega : 0 < g.b)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ_ge : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hper_eq : (g.b : ℝ) * (lc : ℝ) - (16 + (ℓ : ℝ)) * (lc : ℝ) =
      (1 - (16 + (ℓ : ℝ)) / (g.b : ℝ)) * ((g.b : ℝ) * (lc : ℝ)) := by
    field_simp
  have hper_nn : 0 ≤ (g.b : ℝ) * (lc : ℝ) - (16 + (ℓ : ℝ)) * (lc : ℝ) := by
    have h1 : (16 + (ℓ : ℝ)) ≤ (g.b : ℝ) := by exact_mod_cast hb_ge
    nlinarith [Nat.cast_nonneg (α := ℝ) lc]
  let S_guard : Finset (g.GridVertex lc gc) :=
    Finset.univ.filter fun v => Sum.inl v ∈ S ∧ ∀ x c i, v ≠ .leaf x c i
  have hSg_ind : Indep G_grid S_guard := by
    intro u hu v hv huv
    exact hS.1 (Sum.inl u) (Finset.mem_filter.mp hu).2.1
      (Sum.inl v) (Finset.mem_filter.mp hv).2.1 huv
  have hSg_nol : ∀ v ∈ S_guard, ∀ x c i, v ≠ .leaf x c i :=
    fun v hv => (Finset.mem_filter.mp hv).2.2
  let S_word : Finset (WordName g.t r ℓ q × Fin g.b) :=
    Finset.univ.filter fun z => Sum.inr z ∈ S
  -- Helper: bound dominated leaves at `x` when every word copy in `S_word` adjacent to a leaf at `x`
  -- has color in `C` with `C.card ≤ ℓ`.
  have hdom_bound : ∀ (x : g.Pt) (C : Finset (Fin g.b)), C.card ≤ ℓ →
      (∀ (z : WordName g.t r ℓ q × Fin g.b) (i : Fin lc), z ∈ S_word →
        gridWordAdj (gc := gc) grp (.leaf x z.2 i) z → z.2 ∈ C) →
      ((Finset.univ.filter fun ci : Fin g.b × Fin lc =>
          ∃ u ∈ S, (outerGraph G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card : ℝ) ≤
        (16 + (ℓ : ℝ)) * (lc : ℝ) := by
    intro x C hC hwin
    let Dg : Finset (Fin g.b × Fin lc) :=
      Finset.univ.filter fun ci => ∃ u ∈ S_guard, G_grid.Adj u (.leaf x ci.1 ci.2)
    let Dw : Finset (Fin g.b × Fin lc) := C ×ˢ (Finset.univ : Finset (Fin lc))
    have hsub : (Finset.univ.filter fun ci : Fin g.b × Fin lc =>
        ∃ u ∈ S, (outerGraph G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))) ⊆ Dg ∪ Dw := by
      intro ci hci
      obtain ⟨u, huS, hadj⟩ := (Finset.mem_filter.mp hci).2
      rw [Finset.mem_union]
      rcases u with v | z
      · left
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, ?_, hadj⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS, ?_⟩
        rintro x' c' i' rfl
        exact hleaf _ _ _ _ _ _ hadj
      · right
        have hzS : z ∈ S_word := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩
        rcases z with ⟨nm, cz⟩
        have hceq : ci.1 = cz := hadj.1
        subst hceq
        exact Finset.mem_product.mpr ⟨hwin (nm, ci.1) ci.2 hzS hadj, Finset.mem_univ _⟩
    have hc_le : (Finset.univ.filter fun ci : Fin g.b × Fin lc =>
        ∃ u ∈ S, (outerGraph G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card ≤
        Dg.card + C.card * lc := by
      calc _ ≤ (Dg ∪ Dw).card := Finset.card_le_card hsub
        _ ≤ Dg.card + Dw.card := Finset.card_union_le _ _
        _ = Dg.card + C.card * lc := by simp [Dw, Finset.card_product]
    have hc_leR : ((Finset.univ.filter fun ci : Fin g.b × Fin lc =>
        ∃ u ∈ S, (outerGraph G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card : ℝ) ≤
        (Dg.card : ℝ) + (C.card : ℝ) * (lc : ℝ) := by exact_mod_cast hc_le
    have hCg : (Dg.card : ℝ) ≤ 16 * (lc : ℝ) := hcov S_guard hSg_ind hSg_nol x
    have hCR : (C.card : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hC
    nlinarith [Nat.cast_nonneg (α := ℝ) lc]
  have hall_pts_bound : (∀ x : g.Pt, ∃ C : Finset (Fin g.b), C.card ≤ ℓ ∧
      ∀ (z : WordName g.t r ℓ q × Fin g.b) (i : Fin lc), z ∈ S_word →
        gridWordAdj (gc := gc) grp (.leaf x z.2 i) z → z.2 ∈ C) →
      ((r : ℝ) - (r : ℝ) / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) *
        (1 - (16 + (ℓ : ℝ)) / (g.b : ℝ)) * ((g.b : ℝ) * (lc : ℝ)) ≤ (S.card : ℝ) := by
    intro hall
    have h1 := card_mis_ge_of_good_positions hS hleaf Finset.univ ((16 + (ℓ : ℝ)) * (lc : ℝ))
      (fun x _ => by obtain ⟨C, hC, hw⟩ := hall x; exact hdom_bound x C hC hw)
    rw [Finset.card_univ, g.card_Pt] at h1
    have hMge : ((r : ℝ) - (r : ℝ) / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) ≤ (g.M : ℝ) := by
      have hrℓR : (r : ℝ) * (ℓ : ℝ) ≤ (g.M : ℝ) := by exact_mod_cast hrℓ
      have hdiv_nn : 0 ≤ (r : ℝ) / (ℓ : ℝ) := div_nonneg (Nat.cast_nonneg _) hℓ_pos.le
      have hr_nn : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [mul_assoc, ← hper_eq]
    exact (mul_le_mul_of_nonneg_right hMge hper_nn).trans h1
  by_cases hmulti_glob : ∃ z₁ z₂ : WordName g.t r ℓ q × Fin g.b,
      z₁ ∈ S_word ∧ z₂ ∈ S_word ∧ z₁.2 ≠ z₂.2
  · -- At least two colors used globally in `S_word`: lock a single placement `p₀`.
    obtain ⟨p₀, hp₀⟩ := G04_color_lock
      (fun z : WordName g.t r ℓ q × Fin g.b => z.1.place)
      (fun z => z.2)
      (fun z => z ∈ S_word)
      (fun z₁ z₂ h₁ h₂ hc => by
        have hna := hS.1 (Sum.inr z₁) (Finset.mem_filter.mp h₁).2
          (Sum.inr z₂) (Finset.mem_filter.mp h₂).2
        by_cases heq : z₁.1 = z₂.1
        · exact congrArg WordName.place heq
        · by_contra hnp
          exact hna ⟨hc, heq, fun ⟨hp, _, _⟩ => hnp hp⟩)
      hmulti_glob
    let multiSides : Finset (ZMod ℓ) :=
      Finset.univ.filter fun j =>
        ∃ z₁ z₂ : WordName g.t r ℓ q × Fin g.b,
          z₁ ∈ S_word ∧ z₁.1.side = j ∧ z₂ ∈ S_word ∧ z₂.1.side = j ∧ z₁.2 ≠ z₂.2
    let monoColors : Finset (Fin g.b) :=
      (S_word.filter fun z => z.1.side ∉ multiSides).image Prod.snd
    have hmono_card : monoColors.card ≤ ℓ := by
      have heach : ∀ j : ZMod ℓ, j ∉ multiSides →
          ∃ c : Fin g.b, ∀ z ∈ S_word, z.1.side = j → z.2 = c := by
        intro j hj
        by_cases hex : ∃ z ∈ S_word, z.1.side = j
        · obtain ⟨z₀, hz₀, hs₀⟩ := hex
          refine ⟨z₀.2, fun z hz hs => ?_⟩
          by_contra hc
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, z₀, hz, hs, hz₀, hs₀, hc⟩)
        · refine ⟨⟨0, by omega⟩, fun z hz hs => (hex ⟨z, hz, hs⟩).elim⟩
      choose fc hfc using fun j : {j : ZMod ℓ // j ∉ multiSides} => heach j.1 j.2
      have hsub : monoColors ⊆ Finset.univ.image fc := by
        intro c hc
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
        rcases Finset.mem_filter.mp hz with ⟨hzS, hznm⟩
        exact Finset.mem_image.mpr ⟨⟨z.1.side, hznm⟩, Finset.mem_univ _, (hfc ⟨z.1.side, hznm⟩ z hzS rfl).symm⟩
      calc monoColors.card ≤ (Finset.univ.image fc).card := Finset.card_le_card hsub
        _ ≤ Fintype.card {j : ZMod ℓ // j ∉ multiSides} := Finset.card_image_le
        _ ≤ Fintype.card (ZMod ℓ) := Fintype.card_subtype_le _
        _ = ℓ := ZMod.card ℓ
    by_cases hms : multiSides.Nonempty
    · -- Lock a single name on each multicolored side.
      have hlock_side : ∀ j : {j : ZMod ℓ // j ∈ multiSides},
          ∃ nm : WordName g.t r ℓ q, ∀ z ∈ S_word, z.1.side = j.1 → z.1 = nm := by
        intro ⟨j, hj⟩
        obtain ⟨z₁, z₂, h₁, hs₁, h₂, hs₂, hc⟩ := (Finset.mem_filter.mp hj).2
        obtain ⟨nm, hnm⟩ := G04_color_lock
          (fun z : WordName g.t r ℓ q × Fin g.b => z.1)
          (fun z => z.2)
          (fun z => z ∈ S_word ∧ z.1.side = j)
          (fun a b ⟨ha, has⟩ ⟨hb, hbs⟩ hab => by
            have hna := hS.1 (Sum.inr a) (Finset.mem_filter.mp ha).2
              (Sum.inr b) (Finset.mem_filter.mp hb).2
            by_contra hne
            exact hna ⟨hab, hne, fun ⟨_, hsne, _⟩ => hsne (has.trans hbs.symm)⟩)
          ⟨z₁, z₂, ⟨h₁, hs₁⟩, ⟨h₂, hs₂⟩, hc⟩
        exact ⟨nm, fun z hz hs => hnm z ⟨hz, hs⟩⟩
      choose nmOf hnmOf using hlock_side
      obtain ⟨j₀, hj₀⟩ := hms
      let w₀ : Word r ℓ := (nmOf ⟨j₀, hj₀⟩).word
      have hdist : ∀ (j : ZMod ℓ) (hj : j ∈ multiSides),
          hammingDist (nmOf ⟨j, hj⟩).word w₀ ≤ d0 := by
        intro j hj
        by_cases hjj : j = j₀
        · subst hjj
          simp [w₀, hammingDist]
        · obtain ⟨z₁, z₂, h₁, hs₁, h₂, hs₂, hc₁₂⟩ := (Finset.mem_filter.mp hj₀).2
          obtain ⟨y₁, _, hy₁, hys₁, _⟩ := (Finset.mem_filter.mp hj).2
          have e1 : z₁.1 = nmOf ⟨j₀, hj₀⟩ := hnmOf ⟨j₀, hj₀⟩ z₁ h₁ hs₁
          have e2 : z₂.1 = nmOf ⟨j₀, hj₀⟩ := hnmOf ⟨j₀, hj₀⟩ z₂ h₂ hs₂
          have ey : y₁.1 = nmOf ⟨j, hj⟩ := hnmOf ⟨j, hj⟩ y₁ hy₁ hys₁
          have hpick : ∀ z ∈ S_word, z.1 = nmOf ⟨j₀, hj₀⟩ → z.1.side = j₀ → y₁.2 ≠ z.2 →
              hammingDist (nmOf ⟨j, hj⟩).word w₀ ≤ d0 := by
            intro z hz ez hzs hcd
            have hna := hS.1 (Sum.inr y₁) (Finset.mem_filter.mp hy₁).2
              (Sum.inr z) (Finset.mem_filter.mp hz).2
            have hne : y₁.1 ≠ z.1 := fun h => hjj (by rw [← hys₁, h, hzs])
            by_contra hgt
            exact hna ⟨hcd, hne, fun ⟨_, _, hd⟩ => hgt (by simpa [ey, ez, w₀] using hd)⟩
          by_cases hcy : y₁.2 = z₁.2
          · exact hpick z₂ h₂ e2 hs₂ (fun h => hc₁₂ (hcy.symm.trans h))
          · exact hpick z₁ h₁ e1 hs₁ hcy
      let badCoords : Finset (Fin r) :=
        Finset.univ.filter fun i =>
          ∃ (j : ZMod ℓ) (hj : j ∈ multiSides), (nmOf ⟨j, hj⟩).word i ≠ w₀ i
      have hbad_card : badCoords.card ≤ (ℓ - 1) * d0 := by
        let diff (j : ZMod ℓ) : Finset (Fin r) :=
          if hj : j ∈ multiSides then
            Finset.univ.filter fun i => (nmOf ⟨j, hj⟩).word i ≠ w₀ i
          else ∅
        have hsub : badCoords ⊆ (multiSides.erase j₀).biUnion diff := by
          intro i hi
          obtain ⟨j, hj, hne⟩ := (Finset.mem_filter.mp hi).2
          have hjj : j ≠ j₀ := fun h => by subst h; exact hne rfl
          exact Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_erase.mpr ⟨hjj, hj⟩, by
              simp only [diff, hj, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]; exact hne⟩
        calc badCoords.card ≤ ((multiSides.erase j₀).biUnion diff).card := Finset.card_le_card hsub
          _ ≤ ∑ j ∈ multiSides.erase j₀, (diff j).card := Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ multiSides.erase j₀, d0 := by
                apply Finset.sum_le_sum
                intro j hj
                have hjm := Finset.mem_of_mem_erase hj
                simp only [diff, hjm, ↓reduceDIte]
                exact hdist j hjm
          _ = (multiSides.erase j₀).card * d0 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (ℓ - 1) * d0 := by
                apply Nat.mul_le_mul_right
                have h1 : (multiSides.erase j₀).card = multiSides.card - 1 :=
                  Finset.card_erase_of_mem hj₀
                have h2 : multiSides.card ≤ ℓ := by
                  simpa [ZMod.card] using Finset.card_le_univ multiSides
                omega
      let goodPairs : Finset (Fin r × ZMod ℓ) :=
        (Finset.univ.filter fun i => i ∉ badCoords).sigma
          (fun i => Finset.univ.filter fun α : ZMod ℓ => α ≠ w₀ i) |>.map
          ⟨fun x => (x.1, x.2), fun a b h => by
            cases a; cases b; simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2)⟩
      let U : Finset g.Pt := goodPairs.image fun ia => grp.pt p₀ ia.1 ia.2
      have hU_card : U.card = (r - badCoords.card) * (ℓ - 1) := by
        rw [Finset.card_image_of_injective _ (fun a b h => by
          have := grp.inj p₀ a.1 a.2 b.1 b.2 h; exact Prod.ext this.1 this.2)]
        simp only [goodPairs, Finset.card_map, Finset.card_sigma]
        have hfib : ∀ i : Fin r, (Finset.univ.filter fun α : ZMod ℓ => α ≠ w₀ i).card = ℓ - 1 := by
          intro i
          rw [show (Finset.univ.filter fun α : ZMod ℓ => α ≠ w₀ i) = Finset.univ.erase (w₀ i) by
            ext α; simp]
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
        rw [Finset.sum_congr rfl fun i _ => hfib i, Finset.sum_const, smul_eq_mul]
        congr 1
        rw [show (Finset.univ.filter fun i : Fin r => i ∉ badCoords) = Finset.univ \ badCoords by
          ext i; simp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin]
      have h1 := card_mis_ge_of_good_positions hS hleaf U ((16 + (ℓ : ℝ)) * (lc : ℝ)) (by
        intro x hx
        obtain ⟨⟨i, α⟩, hia, rfl⟩ := Finset.mem_image.mp hx
        simp only [goodPairs, Finset.mem_map, Finset.mem_sigma, Finset.mem_filter,
          Finset.mem_univ, true_and] at hia
        obtain ⟨⟨i', α'⟩, ⟨hi_good, hα_ne⟩, heq⟩ := hia
        have hi_eq : i' = i := congrArg Prod.fst heq
        have hα_eq : α' = α := congrArg Prod.snd heq
        subst i'; subst α'
        refine hdom_bound (grp.pt p₀ i α) monoColors hmono_card ?_
        intro z idx hzS hadj
        have hzp : z.1.place = p₀ := hp₀ z hzS
        have hnotm : z.1.side ∉ multiSides := by
          intro hzm
          have hznm : z.1 = nmOf ⟨z.1.side, hzm⟩ := hnmOf ⟨z.1.side, hzm⟩ z hzS rfl
          have hweq : z.1.word i = w₀ i := by
            rw [hznm]
            by_contra hne
            exact hi_good (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.1.side, hzm, hne⟩)
          have hret : retains (gc := gc) grp z.1.place z.1.word (.leaf (grp.pt p₀ i α) z.2 idx) := by
            refine ⟨i, α, hweq.symm ▸ hα_ne, ?_⟩
            rw [hzp]
            exact ⟨grp.isBlock p₀ i α, rfl⟩
          exact hadj.2 hret
        exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzS, hnotm⟩, rfl⟩)
      have hbad_le_r : badCoords.card ≤ r := by simpa using Finset.card_le_univ badCoords
      have hU_ge : ((r : ℝ) - (r : ℝ) / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) ≤ (U.card : ℝ) := by
        rw [hU_card, Nat.cast_mul, Nat.cast_sub hbad_le_r, Nat.cast_sub (by omega : 1 ≤ ℓ),
          Nat.cast_one]
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        have hd0R : (d0 : ℝ) * (ℓ : ℝ) ^ 2 ≤ (r : ℝ) := by exact_mod_cast hd0
        have hbR : (badCoords.card : ℝ) ≤ (ℓ : ℝ) * (d0 : ℝ) := by
          have hle : badCoords.card ≤ ℓ * d0 := hbad_card.trans (Nat.mul_le_mul_right d0 (by omega))
          exact_mod_cast hle
        have hdl : (d0 : ℝ) * (ℓ : ℝ) ≤ (r : ℝ) / (ℓ : ℝ) := by
          rw [le_div_iff₀ hℓ_pos]; linarith
        linarith
      rw [mul_assoc, ← hper_eq]
      exact (mul_le_mul_of_nonneg_right hU_ge hper_nn).trans h1
    · -- No multicolored side: all word copies use colors in `monoColors` (`card ≤ ℓ`).
      apply hall_pts_bound
      intro x
      refine ⟨monoColors, hmono_card, fun z _ hzS _ => ?_⟩
      have hnotm : z.1.side ∉ multiSides := fun hm => hms ⟨z.1.side, hm⟩
      exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzS, hnotm⟩, rfl⟩
  · -- At most one color used globally in `S_word`.
    apply hall_pts_bound
    intro x
    by_cases hex : S_word.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hex
      refine ⟨{z₀.2}, by simp; omega, fun z _ hzS _ => ?_⟩
      simp only [Finset.mem_singleton]
      by_contra hc
      exact hmulti_glob ⟨z, z₀, hzS, hz₀, hc⟩
    · refine ⟨∅, by simp, fun z _ hzS _ => (hex ⟨z, hzS⟩).elim⟩

end

end JSP496
