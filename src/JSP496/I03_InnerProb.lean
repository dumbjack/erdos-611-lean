module

public import JSP496.I02_InnerCover
public import JSP496.P03_PinCompare

@[expose] public section

/- I03: Four bad-event probability bounds (heavy blocks, lost private cliques,
   lost selector placements, and conditional non-heavy hit blocks) and averaging
   to fix a single permutation choice `π` for `innerGraph`
   (`PIN-PROBABILITY.md` §Probability of hitting). -/

namespace JSP496

open scoped BigOperators
open OAI.LeanBlast.SecondKahnKalai
open GridParams (LocalVertex ValidLocalGraph BlockPerm)

attribute [local instance] Classical.propDecidable

noncomputable section

private theorem finiteLaw_prob_or_le {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (P Q : Ω → Prop) :
    μ.prob (fun ω => P ω ∨ Q ω) ≤ μ.prob P + μ.prob Q := by
  let f : Bool → Ω → Prop := fun b ω => if b then P ω else Q ω
  have hsub : μ.prob (fun ω => P ω ∨ Q ω) ≤ μ.prob (fun ω => ∃ b : Bool, f b ω) :=
    μ.prob_mono fun ω h => by
      rcases h with hp | hq
      · exact ⟨true, hp⟩
      · exact ⟨false, hq⟩
  calc μ.prob (fun ω => P ω ∨ Q ω)
      ≤ μ.prob (fun ω => ∃ b : Bool, f b ω) := hsub
    _ ≤ ∑ b : Bool, μ.prob (f b) := finiteLaw_prob_exists_le μ f
    _ = μ.prob P + μ.prob Q := by simp [f]

private theorem prod_le_pow_of_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (c : ℝ) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfc : ∀ i ∈ s, f i ≤ c) :
    ∏ i ∈ s, f i ≤ c ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have hac := hfc a (Finset.mem_insert_self a s)
    have hc0 : 0 ≤ c := ha0.trans hac
    exact mul_le_mul hac
      (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfc i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      hc0

private theorem finiteLaw_prob_false {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) :
    μ.prob (fun _ => False) = 0 := by
  simp [FiniteLaw.prob]

private theorem card_filter_prod_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) :
    (Finset.univ.filter fun ab : α × β => P ab.1 ab.2).card =
      ∑ a : α, (Finset.univ.filter fun b : β => P a b).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun ab _ => ⟨ab.1, ab.2⟩) ?_ ?_ ?_
  · intro ab hab
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hab).2⟩⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    injection h with ha hb
    subst ha
    exact Prod.ext rfl hb
  · rintro ⟨a, b⟩ h
    exact ⟨(a, b), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2⟩, rfl⟩

/-- Leaf pins at position `x` and color `c` inside `T`. -/
def innerLeafPins {g : GridParams} {m gsz w : ℕ}
    (T : Finset (InnerVertex g m gsz w)) (x : g.Pt) (c : Fin g.b) : Finset (Fin m) :=
  Finset.univ.filter fun i => Sum.inl (.leaf x c i) ∈ T

/-- Guard pins belonging to block `(p, x)` and color `c` inside `T`. -/
def innerGuardPins {g : GridParams} {m gsz w : ℕ}
    (T : Finset (InnerVertex g m gsz w)) (p : Fin g.t) (x : g.Pt) (c : Fin g.b) :
    Finset (Fin gsz) :=
  Finset.univ.filter fun i =>
    Sum.inl (.guard c (g.guardPt p x c) (g.binFin p x) i) ∈ T

/-- A block `(p, x)` is heavy at base pin rate `p₀` if any of its `2b` permutation classes
    has at least `4` times its expected number of pins (`4 * size * p₀`). -/
def innerBlockHeavy {g : GridParams} {m gsz w : ℕ} (p₀ : ℝ)
    (T : Finset (InnerVertex g m gsz w)) (p : Fin g.t) (x : g.Pt) : Prop :=
  (∃ c : Fin g.b, 4 * ((m : ℝ) * p₀) ≤ ((innerLeafPins T x c).card : ℝ)) ∨
  (∃ c : Fin g.b, 4 * ((gsz : ℝ) * p₀) ≤ ((innerGuardPins T p x c).card : ℝ))

/-- A single private name `(p, j, k)` is lost if at least one of its `b` colored copies is pinned. -/
def innerPrivLost {g : GridParams} {m gsz w : ℕ}
    (T : Finset (InnerVertex g m gsz w)) (p : Fin g.t) (j : Fin g.numBlocks) (k : Fin w) : Prop :=
  ∃ c : Fin g.b, Sum.inr (.priv p j k, c) ∈ T

/-- The private clique for `(p, j)` is lost if all `w` of its names are lost. -/
def innerCliqueLost {g : GridParams} {m gsz w : ℕ}
    (T : Finset (InnerVertex g m gsz w)) (p : Fin g.t) (j : Fin g.numBlocks) : Prop :=
  ∀ k : Fin w, innerPrivLost T p j k

/-- A single selector name `(p, i, k)` is lost if at least one of its `b` colored copies is pinned. -/
def innerSelLost {g : GridParams} {m gsz w : ℕ}
    (T : Finset (InnerVertex g m gsz w)) (p : Fin g.t) (ik : Fin g.numBlocks × Fin w) : Prop :=
  ∃ c : Fin g.b, Sum.inr (.sel p ik.1 ik.2, c) ∈ T

/-- Placement `p` loses its selectors if all `a * w` selector names of `p` are lost. -/
def innerPlaceSelLost {g : GridParams} {m gsz w : ℕ}
    (T : Finset (InnerVertex g m gsz w)) (p : Fin g.t) : Prop :=
  ∀ ik : Fin g.numBlocks × Fin w, innerSelLost T p ik

/-- A block `(p, x)` is non-heavy and locally hit under block permutation `σ`. -/
def innerNonHeavyHit {g : GridParams} {m gsz w : ℕ}
    (F : SimpleGraph (LocalVertex g.b m (fun _ => gsz))) (p₀ : ℝ)
    (T : Finset (InnerVertex g m gsz w)) (p : Fin g.t) (x : g.Pt)
    (σ : BlockPerm g.b m (fun _ => gsz)) : Prop :=
  ¬ innerBlockHeavy p₀ T p x ∧
    Hits F (blockPermPullback σ (innerLeafPins T x) (innerGuardPins T p x))

private def leafClassSet (g : GridParams) (m gsz w : ℕ) (x : g.Pt) (c : Fin g.b) :
    Finset (InnerVertex g m gsz w) :=
  Finset.univ.image fun i : Fin m => Sum.inl (.leaf x c i)

private def guardClassSet (g : GridParams) (m gsz w : ℕ) (p : Fin g.t) (x : g.Pt) (c : Fin g.b) :
    Finset (InnerVertex g m gsz w) :=
  Finset.univ.image fun i : Fin gsz =>
    Sum.inl (.guard c (g.guardPt p x c) (g.binFin p x) i)

private def blockSupp (g : GridParams) (m gsz w : ℕ) (p : Fin g.t) (x : g.Pt) :
    Finset (InnerVertex g m gsz w) :=
  (Finset.univ.biUnion fun c : Fin g.b => leafClassSet g m gsz w x c) ∪
  (Finset.univ.biUnion fun c : Fin g.b => guardClassSet g m gsz w p x c)

private theorem card_leafClassSet (g : GridParams) (m gsz w : ℕ) (x : g.Pt) (c : Fin g.b) :
    (leafClassSet g m gsz w x c).card = m := by
  rw [leafClassSet, Finset.card_image_of_injective]
  · simp
  · intro i₁ i₂ h; injection h with h'; injection h'

private theorem card_guardClassSet (g : GridParams) (m gsz w : ℕ)
    (p : Fin g.t) (x : g.Pt) (c : Fin g.b) :
    (guardClassSet g m gsz w p x c).card = gsz := by
  rw [guardClassSet, Finset.card_image_of_injective]
  · simp
  · intro i₁ i₂ h; injection h with h'; injection h' with _ _ _ hi

private theorem card_innerLeafPins_eq_inter {g : GridParams} {m gsz w : ℕ}
    (T : Finset (InnerVertex g m gsz w)) (x : g.Pt) (c : Fin g.b) :
    (innerLeafPins T x c).card = (T ∩ leafClassSet g m gsz w x c).card := by
  refine Finset.card_bij (fun i _ => Sum.inl (.leaf x c i)) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp hi).2, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  · intro i₁ _ i₂ _ h; injection h with h'; injection h'
  · intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huT, huS⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huS
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, huT⟩, rfl⟩

private theorem card_innerGuardPins_eq_inter {g : GridParams} {m gsz w : ℕ}
    (T : Finset (InnerVertex g m gsz w)) (p : Fin g.t) (x : g.Pt) (c : Fin g.b) :
    (innerGuardPins T p x c).card = (T ∩ guardClassSet g m gsz w p x c).card := by
  refine Finset.card_bij (fun i _ => Sum.inl (.guard c (g.guardPt p x c) (g.binFin p x) i))
    ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp hi).2, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  · intro i₁ _ i₂ _ h; injection h with h'; injection h' with _ _ _ hi
  · intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huT, huS⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huS
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, huT⟩, rfl⟩

private theorem single_blockHeavy_prob_le {g : GridParams} {m gsz w : ℕ}
    {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) (p : Fin g.t) (x : g.Pt) :
    bernoulliProbability p₀ (fun T : Finset (InnerVertex g m gsz w) => innerBlockHeavy p₀ T p x) ≤
      (g.b : ℝ) * Real.exp (-((m : ℝ) * p₀)) + (g.b : ℝ) * Real.exp (-((gsz : ℝ) * p₀)) := by
  let μ := bernoulliLaw (X := InnerVertex g m gsz w) p₀ hp0 hp1
  change μ.prob (fun T => innerBlockHeavy p₀ T p x) ≤ _
  refine (finiteLaw_prob_or_le μ _ _).trans (add_le_add ?_ ?_)
  · refine (finiteLaw_prob_exists_le μ _).trans ?_
    calc ∑ c : Fin g.b, μ.prob (fun T => 4 * ((m : ℝ) * p₀) ≤ ((innerLeafPins T x c).card : ℝ))
        ≤ ∑ _c : Fin g.b, Real.exp (-((m : ℝ) * p₀)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have h := bernoulli_card_inter_ge_four_mean hp0 hp1 (leafClassSet g m gsz w x c)
          rw [card_leafClassSet] at h
          refine (μ.prob_mono fun T hT => ?_).trans h
          rwa [← card_innerLeafPins_eq_inter]
      _ = (g.b : ℝ) * Real.exp (-((m : ℝ) * p₀)) := by simp
  · refine (finiteLaw_prob_exists_le μ _).trans ?_
    calc ∑ c : Fin g.b, μ.prob (fun T => 4 * ((gsz : ℝ) * p₀) ≤ ((innerGuardPins T p x c).card : ℝ))
        ≤ ∑ _c : Fin g.b, Real.exp (-((gsz : ℝ) * p₀)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have h := bernoulli_card_inter_ge_four_mean hp0 hp1 (guardClassSet g m gsz w p x c)
          rw [card_guardClassSet] at h
          refine (μ.prob_mono fun T hT => ?_).trans h
          rwa [← card_innerGuardPins_eq_inter]
      _ = (g.b : ℝ) * Real.exp (-((gsz : ℝ) * p₀)) := by simp

private theorem blockSupp_disjoint {g : GridParams} {m gsz w : ℕ}
    (idx : BlockIndex g) (p : Fin g.t) :
    ((Finset.univ : Finset (Fin g.numBlocks)) : Set (Fin g.numBlocks)).PairwiseDisjoint
      (fun j => blockSupp g m gsz w p (idx.pt p j)) := by
  intro j₁ _ j₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro u h₁ h₂
  rcases Finset.mem_union.mp h₁ with hL₁ | hG₁
  · obtain ⟨c₁, _, hL₁⟩ := Finset.mem_biUnion.mp hL₁
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hL₁
    rcases Finset.mem_union.mp h₂ with hL₂ | hG₂
    · obtain ⟨c₂, _, hL₂⟩ := Finset.mem_biUnion.mp hL₂
      obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hL₂
      injection heq with heq'; injection heq' with hx _ _
      exact hne (idx.inj p j₂ j₁ hx).symm
    · obtain ⟨c₂, _, hG₂⟩ := Finset.mem_biUnion.mp hG₂
      obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hG₂
      injection heq with heq'; cases heq'
  · obtain ⟨c₁, _, hG₁⟩ := Finset.mem_biUnion.mp hG₁
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hG₁
    rcases Finset.mem_union.mp h₂ with hL₂ | hG₂
    · obtain ⟨c₂, _, hL₂⟩ := Finset.mem_biUnion.mp hL₂
      obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hL₂
      injection heq with heq'; cases heq'
    · obtain ⟨c₂, _, hG₂⟩ := Finset.mem_biUnion.mp hG₂
      obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hG₂
      injection heq with heq'; injection heq' with hc hy hk _
      have hga : g.guardAddr p (idx.pt p j₂) c₂ = g.guardAddr p (idx.pt p j₁) c₁ :=
        Prod.ext hc (Prod.ext hy hk)
      exact hne (idx.inj p j₂ j₁ (g.guardAddr_inj hga).2).symm

private theorem innerBlockHeavy_local {g : GridParams} {m gsz w : ℕ}
    (p₀ : ℝ) (p : Fin g.t) (x : g.Pt) (T : Finset (InnerVertex g m gsz w)) :
    innerBlockHeavy p₀ T p x ↔ innerBlockHeavy p₀ (T ∩ blockSupp g m gsz w p x) p x := by
  have hL : ∀ c, innerLeafPins T x c = innerLeafPins (T ∩ blockSupp g m gsz w p x) x c := by
    intro c; ext i
    simp only [innerLeafPins, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      iff_self_and]
    intro _
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨c, Finset.mem_univ c, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  have hG : ∀ c, innerGuardPins T p x c = innerGuardPins (T ∩ blockSupp g m gsz w p x) p x c := by
    intro c; ext i
    simp only [innerGuardPins, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      iff_self_and]
    intro _
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨c, Finset.mem_univ c, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  simp only [innerBlockHeavy, hL, hG]

/-- **Bad event 1 (Heavy blocks):** Probability that some placement has at least `r_H` heavy blocks. -/
theorem I03_heavy_prob_le {g : GridParams} {m gsz w : ℕ}
    (idx : BlockIndex g) {p₀ qH : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1)
    (hqH : (g.b : ℝ) * Real.exp (-((m : ℝ) * p₀)) +
      (g.b : ℝ) * Real.exp (-((gsz : ℝ) * p₀)) ≤ qH)
    (rH : ℕ) :
    bernoulliProbability p₀ (fun T : Finset (InnerVertex g m gsz w) =>
      ∃ p : Fin g.t, rH ≤ (Finset.univ.filter fun j : Fin g.numBlocks =>
        innerBlockHeavy p₀ T p (idx.pt p j)).card) ≤
      (g.t : ℝ) * (2 : ℝ) ^ g.numBlocks * qH ^ rH := by
  have hqH0 : 0 ≤ qH := le_trans (by positivity) hqH
  let μ := bernoulliLaw (X := InnerVertex g m gsz w) p₀ hp0 hp1
  change μ.prob _ ≤ _
  calc μ.prob _
      ≤ ∑ p : Fin g.t, μ.prob (fun T =>
          rH ≤ (Finset.univ.filter fun j : Fin g.numBlocks =>
            innerBlockHeavy p₀ T p (idx.pt p j)).card) :=
        finiteLaw_prob_exists_le μ _
    _ ≤ ∑ _p : Fin g.t, (2 : ℝ) ^ g.numBlocks * qH ^ rH := by
        refine Finset.sum_le_sum fun p _ => ?_
        have h := bernoulliProbability_card_filter_ge_of_disjoint
          (X := InnerVertex g m gsz w) hp0 hp1 Finset.univ
          (fun j => blockSupp g m gsz w p (idx.pt p j))
          (fun j T => innerBlockHeavy p₀ T p (idx.pt p j))
          (by simpa using blockSupp_disjoint (m := m) (gsz := gsz) (w := w) idx p)
          (fun j _ T => innerBlockHeavy_local p₀ p (idx.pt p j) T)
          rH hqH0 (fun j _ => (single_blockHeavy_prob_le hp0 hp1 p (idx.pt p j)).trans hqH)
        simpa [μ] using h
    _ = (g.t : ℝ) * (2 : ℝ) ^ g.numBlocks * qH ^ rH := by simp [mul_assoc]

/-- **Bad event 2 (Lost private cliques):** Probability that at least `r_C` pairs `(p, j)` have
    all `w` of their private names lost. -/
theorem I03_clique_lost_prob_le {g : GridParams} {m gsz w : ℕ}
    {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) (hbp : (g.b : ℝ) * p₀ ≤ 1 / 2)
    (rC : ℕ) :
    bernoulliProbability p₀ (fun T : Finset (InnerVertex g m gsz w) =>
      rC ≤ (Finset.univ.filter fun pj : Fin g.t × Fin g.numBlocks =>
        innerCliqueLost T pj.1 pj.2).card) ≤
      (2 : ℝ) ^ (g.t * g.numBlocks) * ((1 / 2 : ℝ) ^ w) ^ rC := by
  let copySupp : Fin g.t → Fin g.numBlocks → Fin w → Finset (InnerVertex g m gsz w) :=
    fun p j k => Finset.univ.image fun c : Fin g.b => Sum.inr (.priv p j k, c)
  have hcopy_prob : ∀ p j k,
      bernoulliProbability p₀ (fun T : Finset (InnerVertex g m gsz w) => innerPrivLost T p j k) ≤
        1 / 2 := by
    intro p j k
    have h := bernoulliProbability_exists_mem_le hp0 hp1 (copySupp p j k)
    have hcard : (copySupp p j k).card = g.b := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro c₁ c₂ heq; injection heq with h'; exact (Prod.mk.inj h').2
    rw [hcard] at h
    have hev : (fun T : Finset (InnerVertex g m gsz w) => innerPrivLost T p j k) =
        (fun T => ∃ x ∈ copySupp p j k, x ∈ T) := by
      funext T; apply propext
      constructor
      · rintro ⟨c, hc⟩; exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c), hc⟩
      · rintro ⟨x, hx, hxT⟩; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨c, hxT⟩
    rw [hev]
    exact h.trans hbp
  have hcl_prob : ∀ pj : Fin g.t × Fin g.numBlocks,
      bernoulliProbability p₀ (fun T : Finset (InnerVertex g m gsz w) =>
        innerCliqueLost T pj.1 pj.2) ≤ (1 / 2 : ℝ) ^ w := by
    rintro ⟨p, j⟩
    have h := bernoulliProbability_forall_disjoint p₀ (Finset.univ : Finset (Fin w))
      (fun k => copySupp p j k) (fun k T => innerPrivLost T p j k)
      (by
        intro k₁ _ k₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro u h₁ h₂
        obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨c₂, _, heq⟩ := Finset.mem_image.mp h₂
        injection heq with h'
        have hnm := (Prod.mk.inj h').1
        injection hnm with _ _ hk
        exact hne hk.symm)
      (by
        intro k _ T
        simp only [innerPrivLost, Finset.mem_inter]
        constructor
        · rintro ⟨c, hc⟩; exact ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩
        · rintro ⟨c, hc, _⟩; exact ⟨c, hc⟩)
    have hev : (fun T : Finset (InnerVertex g m gsz w) => innerCliqueLost T p j) =
        (fun T => ∀ k ∈ (Finset.univ : Finset (Fin w)), innerPrivLost T p j k) := by
      funext T; simp [innerCliqueLost]
    rw [hev, h]
    simpa using prod_le_pow_of_le Finset.univ
      (fun k => bernoulliProbability p₀ (fun T => innerPrivLost T p j k)) (1 / 2)
      (fun k _ => (bernoulliLaw p₀ hp0 hp1).prob_nonneg _)
      (fun k _ => hcopy_prob p j k)
  let clSupp : Fin g.t × Fin g.numBlocks → Finset (InnerVertex g m gsz w) :=
    fun pj => Finset.univ.biUnion fun k : Fin w => copySupp pj.1 pj.2 k
  have h := bernoulliProbability_card_filter_ge_of_disjoint
    (X := InnerVertex g m gsz w) hp0 hp1
    (Finset.univ : Finset (Fin g.t × Fin g.numBlocks))
    clSupp (fun pj T => innerCliqueLost T pj.1 pj.2)
    (by
      rintro ⟨p₁, j₁⟩ _ ⟨p₂, j₂⟩ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro u h₁ h₂
      obtain ⟨k₁, _, h₁⟩ := Finset.mem_biUnion.mp h₁
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨k₂, _, h₂⟩ := Finset.mem_biUnion.mp h₂
      obtain ⟨c₂, _, heq⟩ := Finset.mem_image.mp h₂
      injection heq with h'
      have hnm := (Prod.mk.inj h').1
      injection hnm with hp hj _
      exact hne (Prod.ext hp.symm hj.symm))
    (by
      rintro ⟨p, j⟩ _ T
      simp only [innerCliqueLost, innerPrivLost, Finset.mem_inter]
      constructor
      · intro h k; obtain ⟨c, hc⟩ := h k
        exact ⟨c, hc, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
          Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩⟩
      · intro h k; obtain ⟨c, hc, _⟩ := h k; exact ⟨c, hc⟩)
    rC (by positivity) (fun pj _ => hcl_prob pj)
  simpa [Fintype.card_prod] using h

/-- **Bad event 3 (Lost selector placements):** Probability that at least `r_S` placements have
    all `a * w` of their selector names lost. -/
theorem I03_sel_lost_prob_le {g : GridParams} {m gsz w : ℕ}
    {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) (hbp : (g.b : ℝ) * p₀ ≤ 1 / 2)
    (rS : ℕ) :
    bernoulliProbability p₀ (fun T : Finset (InnerVertex g m gsz w) =>
      rS ≤ (Finset.univ.filter fun p : Fin g.t => innerPlaceSelLost T p).card) ≤
      (2 : ℝ) ^ g.t * ((1 / 2 : ℝ) ^ (g.numBlocks * w)) ^ rS := by
  let copySupp : Fin g.t → Fin g.numBlocks × Fin w → Finset (InnerVertex g m gsz w) :=
    fun p ik => Finset.univ.image fun c : Fin g.b => Sum.inr (.sel p ik.1 ik.2, c)
  have hcopy_prob : ∀ p ik,
      bernoulliProbability p₀ (fun T : Finset (InnerVertex g m gsz w) => innerSelLost T p ik) ≤
        1 / 2 := by
    intro p ik
    have h := bernoulliProbability_exists_mem_le hp0 hp1 (copySupp p ik)
    have hcard : (copySupp p ik).card = g.b := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro c₁ c₂ heq; injection heq with h'; exact (Prod.mk.inj h').2
    rw [hcard] at h
    have hev : (fun T : Finset (InnerVertex g m gsz w) => innerSelLost T p ik) =
        (fun T => ∃ x ∈ copySupp p ik, x ∈ T) := by
      funext T; apply propext
      constructor
      · rintro ⟨c, hc⟩; exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c), hc⟩
      · rintro ⟨x, hx, hxT⟩; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨c, hxT⟩
    rw [hev]
    exact h.trans hbp
  have hpl_prob : ∀ p : Fin g.t,
      bernoulliProbability p₀ (fun T : Finset (InnerVertex g m gsz w) =>
        innerPlaceSelLost T p) ≤ (1 / 2 : ℝ) ^ (g.numBlocks * w) := by
    intro p
    have h := bernoulliProbability_forall_disjoint p₀
      (Finset.univ : Finset (Fin g.numBlocks × Fin w))
      (fun ik => copySupp p ik) (fun ik T => innerSelLost T p ik)
      (by
        rintro ⟨i₁, k₁⟩ _ ⟨i₂, k₂⟩ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro u h₁ h₂
        obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨c₂, _, heq⟩ := Finset.mem_image.mp h₂
        injection heq with h'
        have hnm := (Prod.mk.inj h').1
        injection hnm with _ hi hk
        exact hne (Prod.ext hi.symm hk.symm))
      (by
        intro ik _ T
        simp only [innerSelLost, Finset.mem_inter]
        constructor
        · rintro ⟨c, hc⟩; exact ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩
        · rintro ⟨c, hc, _⟩; exact ⟨c, hc⟩)
    have hev : (fun T : Finset (InnerVertex g m gsz w) => innerPlaceSelLost T p) =
        (fun T => ∀ ik ∈ (Finset.univ : Finset (Fin g.numBlocks × Fin w)), innerSelLost T p ik) := by
      funext T; simp [innerPlaceSelLost]
    rw [hev, h]
    simpa [Fintype.card_prod] using prod_le_pow_of_le Finset.univ
      (fun ik => bernoulliProbability p₀ (fun T => innerSelLost T p ik)) (1 / 2)
      (fun ik _ => (bernoulliLaw p₀ hp0 hp1).prob_nonneg _)
      (fun ik _ => hcopy_prob p ik)
  let plSupp : Fin g.t → Finset (InnerVertex g m gsz w) :=
    fun p => Finset.univ.biUnion fun ik : Fin g.numBlocks × Fin w => copySupp p ik
  have h := bernoulliProbability_card_filter_ge_of_disjoint
    (X := InnerVertex g m gsz w) hp0 hp1
    (Finset.univ : Finset (Fin g.t))
    plSupp (fun p T => innerPlaceSelLost T p)
    (by
      intro p₁ _ p₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro u h₁ h₂
      obtain ⟨ik₁, _, h₁⟩ := Finset.mem_biUnion.mp h₁
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨ik₂, _, h₂⟩ := Finset.mem_biUnion.mp h₂
      obtain ⟨c₂, _, heq⟩ := Finset.mem_image.mp h₂
      injection heq with h'
      have hnm := (Prod.mk.inj h').1
      injection hnm with hp _ _
      exact hne hp.symm)
    (by
      intro p _ T
      simp only [innerPlaceSelLost, innerSelLost, Finset.mem_inter]
      constructor
      · intro h ik; obtain ⟨c, hc⟩ := h ik
        exact ⟨c, hc, Finset.mem_biUnion.mpr ⟨ik, Finset.mem_univ ik,
          Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩⟩
      · intro h ik; obtain ⟨c, hc, _⟩ := h ik; exact ⟨c, hc⟩)
    rS (by positivity) (fun p _ => hpl_prob p)
  simpa using h

/-- **Bad event 4 (Conditional non-heavy hit blocks):** Uniformly in the physical pin set `T`,
    the probability over independent uniform block permutations that at least `r_B` placement-block
    pairs are non-heavy and locally hit is at most `2^(t*a) * (2 * qF)^r_B`. -/
theorem I03_nonheavy_hit_prob_le {g : GridParams} {m gsz w : ℕ}
    (hm : 0 < m) (hgsz : 0 < gsz)
    (F : SimpleGraph (LocalVertex g.b m (fun _ => gsz)))
    (idx : BlockIndex g) {p qF : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hqF : bernoulliProbability p (Hits F) ≤ qF)
    (htail : (g.b : ℝ) * Real.exp (-((m : ℝ) * p) / 8) +
      (g.b : ℝ) * Real.exp (-((gsz : ℝ) * p) / 8) ≤ 1 / 2)
    (T : Finset (InnerVertex g m gsz w)) (rB : ℕ) :
    (FiniteLaw.pi (fun _ : Fin g.t × Fin g.numBlocks =>
        FiniteLaw.uniform (BlockPerm g.b m (fun _ => gsz)))).prob
      (fun ω => rB ≤ (Finset.univ.filter fun pj : Fin g.t × Fin g.numBlocks =>
        innerNonHeavyHit F (p / 16) T pj.1 (idx.pt pj.1 pj.2) (ω pj)).card) ≤
      (2 : ℝ) ^ (g.t * g.numBlocks) * (2 * qF) ^ rB := by
  have hqF0 : 0 ≤ qF := le_trans ((bernoulliLaw p hp0.le hp1).prob_nonneg _) hqF
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hgszR : (0 : ℝ) < (gsz : ℝ) := Nat.cast_pos.mpr hgsz
  have h := finiteLaw_pi_card_filter_ge_le
    (fun _ : Fin g.t × Fin g.numBlocks => FiniteLaw.uniform (BlockPerm g.b m (fun _ => gsz)))
    (Finset.univ : Finset (Fin g.t × Fin g.numBlocks))
    (fun pj σ => innerNonHeavyHit F (p / 16) T pj.1 (idx.pt pj.1 pj.2) σ)
    rB (q := 2 * qF) (by positivity) ?_
  · simpa [Fintype.card_prod] using h
  · rintro ⟨q, j⟩ _
    let μσ := FiniteLaw.uniform (BlockPerm g.b m (fun _ => gsz))
    by_cases hhv : innerBlockHeavy (p / 16) T q (idx.pt q j)
    · have h0 : μσ.prob (fun σ => innerNonHeavyHit F (p / 16) T q (idx.pt q j) σ) ≤ 0 := by
        refine (μσ.prob_mono (Q := fun _ => False) fun σ hσ => hσ.1 hhv).trans_eq ?_
        exact finiteLaw_prob_false μσ
      linarith
    · have hL : ∀ c : Fin g.b, ((innerLeafPins T (idx.pt q j) c).card : ℝ) < (m : ℝ) * p / 2 := by
        intro c
        have hnot : ¬ (4 * ((m : ℝ) * (p / 16)) ≤ ((innerLeafPins T (idx.pt q j) c).card : ℝ)) :=
          fun hc => hhv (Or.inl ⟨c, hc⟩)
        have hlt : ((innerLeafPins T (idx.pt q j) c).card : ℝ) < 4 * ((m : ℝ) * (p / 16)) :=
          lt_of_not_ge hnot
        have hmp : 0 < (m : ℝ) * p := mul_pos hmR hp0
        linarith
      have hG : ∀ c : Fin g.b,
          ((innerGuardPins T q (idx.pt q j) c).card : ℝ) < (gsz : ℝ) * p / 2 := by
        intro c
        have hnot : ¬ (4 * ((gsz : ℝ) * (p / 16)) ≤
            ((innerGuardPins T q (idx.pt q j) c).card : ℝ)) :=
          fun hc => hhv (Or.inr ⟨c, hc⟩)
        have hlt : ((innerGuardPins T q (idx.pt q j) c).card : ℝ) < 4 * ((gsz : ℝ) * (p / 16)) :=
          lt_of_not_ge hnot
        have hgp : 0 < (gsz : ℝ) * p := mul_pos hgszR hp0
        linarith
      have hb := blockPerm_hits_prob_le F hp0.le hp1
        (innerLeafPins T (idx.pt q j)) (innerGuardPins T q (idx.pt q j))
        hL hG (by simpa [Finset.sum_const, nsmul_eq_mul] using htail)
      exact (μσ.prob_mono fun σ hσ => hσ.2).trans (hb.trans (by linarith))

/-- Extend a permutation choice indexed by `(p, j)` (block index) to all `(p, x)` (`g.Pt`)
    using `idx`, setting non-block positions to the identity `BlockPerm`. -/
def extendBlockPerm {g : GridParams} {m gsz : ℕ} (idx : BlockIndex g)
    (ω : Fin g.t × Fin g.numBlocks → BlockPerm g.b m (fun _ => gsz))
    (p : Fin g.t) (x : g.Pt) : BlockPerm g.b m (fun _ => gsz) :=
  if hx : g.isBlock p x then
    ω (p, Classical.choose (idx.surj p x hx))
  else
    ⟨fun _ => 1, fun _ => 1⟩

private theorem extendBlockPerm_pt {g : GridParams} {m gsz : ℕ} (idx : BlockIndex g)
    (ω : Fin g.t × Fin g.numBlocks → BlockPerm g.b m (fun _ => gsz))
    (p : Fin g.t) (j : Fin g.numBlocks) :
    extendBlockPerm idx ω p (idx.pt p j) = ω (p, j) := by
  have hx : g.isBlock p (idx.pt p j) := idx.isBlock p j
  simp only [extendBlockPerm, hx, ↓reduceDIte]
  have heq : Classical.choose (idx.surj p (idx.pt p j) hx) = j :=
    idx.inj p _ j (Classical.choose_spec (idx.surj p (idx.pt p j) hx))
  rw [heq]

/-- **I03/I04 combined averaging lemma:** Given the four bad-event bounds and `TauStrict Hidx Da`,
    there exists a fixed permutation assignment `π` whose `innerGraph` satisfies the summed
    Bernoulli hitting bound at rate `p / 16`. -/
theorem I03_exists_perm_hit_le {g : GridParams} {m gsz w : ℕ}
    (ht : 0 < g.t) (hm : 0 < m) (hgsz : 0 < gsz)
    {F : SimpleGraph (LocalVertex g.b m (fun _ => gsz))} (hF : ValidLocalGraph F)
    (idx : BlockIndex g) (Hidx : SimpleGraph (Fin g.numBlocks))
    {Da p qH qF : ℝ} (hDa : 0 < Da) (hTau : TauStrict Hidx Da)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hbp : (g.b : ℝ) * (p / 16) ≤ 1 / 2)
    (hqH : (g.b : ℝ) * Real.exp (-((m : ℝ) * (p / 16))) +
      (g.b : ℝ) * Real.exp (-((gsz : ℝ) * (p / 16))) ≤ qH)
    (hqF : bernoulliProbability p (Hits F) ≤ qF)
    (htail : (g.b : ℝ) * Real.exp (-((m : ℝ) * p) / 8) +
      (g.b : ℝ) * Real.exp (-((gsz : ℝ) * p) / 8) ≤ 1 / 2) :
    ∃ π : Fin g.t → g.Pt → BlockPerm g.b m (fun _ => gsz),
      bernoulliProbability (p / 16) (Hits (innerGraph (w := w) F π idx Hidx)) ≤
        (g.t : ℝ) * (2 : ℝ) ^ g.numBlocks * qH ^ ⌈Da / 4⌉₊ +
        (2 : ℝ) ^ (g.t * g.numBlocks) * ((1 / 2 : ℝ) ^ w) ^ ⌈(g.t : ℝ) * Da / 16⌉₊ +
        (2 : ℝ) ^ g.t * ((1 / 2 : ℝ) ^ (g.numBlocks * w)) ^ ⌈(g.t : ℝ) / 4⌉₊ +
        (2 : ℝ) ^ (g.t * g.numBlocks) * (2 * qF) ^ ⌈(g.t : ℝ) * Da / 16⌉₊ := by
  have hp₀0 : 0 ≤ p / 16 := by linarith
  have hp₀1 : p / 16 ≤ 1 := by linarith
  have hqF0 : 0 ≤ qF := le_trans ((bernoulliLaw p hp0.le hp1).prob_nonneg _) hqF
  let rH := ⌈Da / 4⌉₊
  let rC := ⌈(g.t : ℝ) * Da / 16⌉₊
  let rS := ⌈(g.t : ℝ) / 4⌉₊
  let V := InnerVertex g m gsz w
  let Ω := Fin g.t × Fin g.numBlocks → BlockPerm g.b m (fun _ => gsz)
  let μ : FiniteLaw Ω := FiniteLaw.pi fun _ => FiniteLaw.uniform (BlockPerm g.b m (fun _ => gsz))
  let ν : FiniteLaw (Finset V) := bernoulliLaw (X := V) (p / 16) hp₀0 hp₀1
  let E1 : Finset V → Prop := fun T =>
    ∃ q : Fin g.t, rH ≤ (Finset.univ.filter fun j : Fin g.numBlocks =>
      innerBlockHeavy (p / 16) T q (idx.pt q j)).card
  let E2 : Finset V → Prop := fun T =>
    rC ≤ (Finset.univ.filter fun pj : Fin g.t × Fin g.numBlocks =>
      innerCliqueLost T pj.1 pj.2).card
  let E3 : Finset V → Prop := fun T =>
    rS ≤ (Finset.univ.filter fun q : Fin g.t => innerPlaceSelLost T q).card
  let Bad : Finset V → Prop := fun T => (E1 T ∨ E2 T) ∨ E3 T
  have hBad : ν.prob Bad ≤
      (g.t : ℝ) * (2 : ℝ) ^ g.numBlocks * qH ^ rH +
      (2 : ℝ) ^ (g.t * g.numBlocks) * ((1 / 2 : ℝ) ^ w) ^ rC +
      (2 : ℝ) ^ g.t * ((1 / 2 : ℝ) ^ (g.numBlocks * w)) ^ rS := by
    refine (finiteLaw_prob_or_le ν (fun T => E1 T ∨ E2 T) E3).trans ?_
    refine add_le_add ((finiteLaw_prob_or_le ν E1 E2).trans ?_) ?_
    · exact add_le_add (I03_heavy_prob_le idx hp₀0 hp₀1 hqH rH)
        (I03_clique_lost_prob_le hp₀0 hp₀1 hbp rC)
    · exact I03_sel_lost_prob_le hp₀0 hp₀1 hbp rS
  have hGood : ∀ T : Finset V, ¬ Bad T →
      μ.prob (fun ω => Hits (innerGraph (w := w) F (extendBlockPerm idx ω) idx Hidx) T) ≤
        (2 : ℝ) ^ (g.t * g.numBlocks) * (2 * qF) ^ rC := by
    intro T hnBad
    have hn1 : ¬ E1 T := fun h => hnBad (Or.inl (Or.inl h))
    have hn2 : ¬ E2 T := fun h => hnBad (Or.inl (Or.inr h))
    have hn3 : ¬ E3 T := fun h => hnBad (Or.inr h)
    refine (μ.prob_mono fun ω hhit => ?_).trans
      (I03_nonheavy_hit_prob_le hm hgsz F idx hp0 hp1 hqF htail T rC)
    by_contra hn4
    have h4lt : ((Finset.univ.filter fun pj : Fin g.t × Fin g.numBlocks =>
        innerNonHeavyHit F (p / 16) T pj.1 (idx.pt pj.1 pj.2) (ω pj)).card : ℝ) <
        (g.t : ℝ) * Da / 16 := Nat.lt_ceil.mp (lt_of_not_ge hn4)
    have h2lt : ((Finset.univ.filter fun pj : Fin g.t × Fin g.numBlocks =>
        innerCliqueLost T pj.1 pj.2).card : ℝ) < (g.t : ℝ) * Da / 16 :=
      Nat.lt_ceil.mp (lt_of_not_ge hn2)
    have h3lt : ((Finset.univ.filter fun q : Fin g.t => innerPlaceSelLost T q).card : ℝ) <
        (g.t : ℝ) / 4 := Nat.lt_ceil.mp (lt_of_not_ge hn3)
    have hB1 : ((Finset.univ.filter fun q : Fin g.t =>
        Da / 4 ≤ ((Finset.univ.filter fun j : Fin g.numBlocks =>
          innerNonHeavyHit F (p / 16) T q (idx.pt q j) (ω (q, j))).card : ℝ)).card : ℝ) <
        (g.t : ℝ) / 4 := by
      refine card_filter_ge_lt_of_sum_lt _ (by linarith) ?_
      rw [← Nat.cast_sum, ← card_filter_prod_eq_sum]
      linarith
    have hB2 : ((Finset.univ.filter fun q : Fin g.t =>
        Da / 4 ≤ ((Finset.univ.filter fun j : Fin g.numBlocks =>
          innerCliqueLost T q j).card : ℝ)).card : ℝ) < (g.t : ℝ) / 4 := by
      refine card_filter_ge_lt_of_sum_lt _ (by linarith) ?_
      rw [← Nat.cast_sum, ← card_filter_prod_eq_sum]
      linarith
    obtain ⟨q₀, hq1, hq2, hq3⟩ := exists_avoid_three_quarter ht hB1 hB2 h3lt
    have hq_sel : ¬ innerPlaceSelLost T q₀ := fun h =>
      hq3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp only [innerPlaceSelLost, not_forall] at hq_sel
    obtain ⟨⟨i₀, k₀⟩, hik₀⟩ := hq_sel
    have hsel_ok : ∀ c : Fin g.b, (Sum.inr (.sel q₀ i₀ k₀, c) : V) ∉ T := fun c hc =>
      hik₀ ⟨c, hc⟩
    let Hp : Finset (Fin g.numBlocks) :=
      Finset.univ.filter fun j => innerBlockHeavy (p / 16) T q₀ (idx.pt q₀ j)
    let Np : Finset (Fin g.numBlocks) :=
      Finset.univ.filter fun j => innerNonHeavyHit F (p / 16) T q₀ (idx.pt q₀ j) (ω (q₀, j))
    let Cp : Finset (Fin g.numBlocks) :=
      Finset.univ.filter fun j => innerCliqueLost T q₀ j
    have hHp_lt : (Hp.card : ℝ) < Da / 4 :=
      Nat.lt_ceil.mp (lt_of_not_ge fun h => hn1 ⟨q₀, h⟩)
    have hNp_lt : (Np.card : ℝ) < Da / 4 :=
      lt_of_not_ge fun h => hq1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hCp_lt : (Cp.card : ℝ) < Da / 4 :=
      lt_of_not_ge fun h => hq2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    let U : Finset (Fin g.numBlocks) := Hp ∪ (Np ∪ Cp)
    have hU_lt : (U.card : ℝ) < Da := by
      have hc : U.card ≤ Hp.card + (Np.card + Cp.card) :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      have hcR := Nat.cast_le (α := ℝ).mpr hc
      push_cast at hcR
      linarith
    have hU_nhit : ¬ Hits Hidx U := fun h => lt_asymm (hTau U h) hU_lt
    simp only [Hits, not_forall] at hU_nhit
    obtain ⟨J, hJ, hJ_not⟩ := hU_nhit
    have hJ_disj : ∀ j ∈ J, j ∉ U := fun j hjJ hjU => hJ_not ⟨j, hjJ, hjU⟩
    have hpriv_ok : ∀ j ∈ J, ∃ k : Fin w, ∀ c : Fin g.b, (Sum.inr (.priv q₀ j k, c) : V) ∉ T := by
      intro j hjJ
      have hnC : ¬ innerCliqueLost T q₀ j := fun hc =>
        hJ_disj j hjJ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)))
      simp only [innerCliqueLost, not_forall] at hnC
      obtain ⟨k, hk⟩ := hnC
      exact ⟨k, fun c hc => hk ⟨c, hc⟩⟩
    have hblk_ok : ∀ j ∈ J, ∃ M : Finset (LocalVertex g.b m (fun _ => gsz)),
        MIS F M ∧ ∀ u ∈ M,
          (Sum.inl (g.blockEmbed q₀ (idx.pt q₀ j)
            (extendBlockPerm idx ω q₀ (idx.pt q₀ j)) u) : V) ∉ T := by
      intro j hjJ
      have hnH : ¬ innerBlockHeavy (p / 16) T q₀ (idx.pt q₀ j) := fun hc =>
        hJ_disj j hjJ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
      have hnN : ¬ innerNonHeavyHit F (p / 16) T q₀ (idx.pt q₀ j) (ω (q₀, j)) := fun hc =>
        hJ_disj j hjJ (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)))
      have hnF : ¬ Hits F (blockPermPullback (ω (q₀, j))
          (innerLeafPins T (idx.pt q₀ j)) (innerGuardPins T q₀ (idx.pt q₀ j))) :=
        fun h => hnN ⟨hnH, h⟩
      let Tgrid : Finset (g.GridVertex m (fun _ => gsz)) :=
        Finset.univ.filter fun v => (Sum.inl v : V) ∈ T
      have hpb := blockPermPullback_eq_blockEmbed g q₀ (idx.pt q₀ j) (ω (q₀, j)) Tgrid
      have hL_eq : (fun c => Finset.univ.filter fun i =>
            GridParams.GridVertex.leaf (idx.pt q₀ j) c i ∈ Tgrid) =
          innerLeafPins T (idx.pt q₀ j) := by
        funext c; ext i; simp [Tgrid, innerLeafPins]
      have hG_eq : (fun c => Finset.univ.filter fun i =>
            GridParams.GridVertex.guard c (g.guardPt q₀ (idx.pt q₀ j) c)
              (g.binFin q₀ (idx.pt q₀ j)) i ∈ Tgrid) =
          innerGuardPins T q₀ (idx.pt q₀ j) := by
        funext c; ext i; simp [Tgrid, innerGuardPins]
      rw [hL_eq, hG_eq] at hpb
      rw [← hpb] at hnF
      simp only [Hits, not_forall] at hnF
      obtain ⟨M, hM_mis, hM_not⟩ := hnF
      refine ⟨M, hM_mis, fun u huM huT => ?_⟩
      rw [extendBlockPerm_pt] at huT
      exact hM_not ⟨u, huM, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huT⟩⟩⟩
    obtain ⟨S, hS_mis, hS_disj⟩ := innerGraph_exists_avoiding_mis hF (extendBlockPerm idx ω)
      idx Hidx T q₀ i₀ k₀ hsel_ok J hJ hpriv_ok hblk_ok
    obtain ⟨v, hvS, hvT⟩ := hhit S hS_mis
    exact Finset.disjoint_left.mp hS_disj hvS hvT
  obtain ⟨ω, hω⟩ := prob_exists_pair_of_prod_le μ ν
    (fun ω T => Hits (innerGraph (w := w) F (extendBlockPerm idx ω) idx Hidx) T)
    Bad (by positivity) hBad hGood
  exact ⟨extendBlockPerm idx ω, hω⟩

end

end JSP496
