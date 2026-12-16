module

public import JSP496.P03_PinCompare
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/- O01: Outer grid parameters, asymptotics, and uniform permutation existence
   (`LINEAR-TRANSVERSALS.md` §From random pins to arbitrary pins). -/

namespace JSP496

open scoped BigOperators
open Filter
open OAI.LeanBlast.SecondKahnKalai
open GridParams (LocalVertex ValidLocalGraph BlockPerm GridVertex)

attribute [local instance] Classical.propDecidable

noncomputable section

/-! ### Part 1: Finite uniform-permutation existence for arbitrary small pin sets -/

/-- Pullback of a grid pin set `T` into local vertices of block `(p, x)` under `π`. -/
def gridBlockPreimage {g : GridParams} {lc : ℕ} {gc : Fin g.b → ℕ}
    (p : Fin g.t) (x : g.Pt) (π : BlockPerm g.b lc gc)
    (T : Finset (g.GridVertex lc gc)) : Finset (LocalVertex g.b lc gc) :=
  Finset.univ.filter fun w => g.blockEmbed p x π w ∈ T

/-- Whether grid pin set `T` hits every `MIS` of `H` in block `(p, x)` under `π`. -/
def gridBlockHit {g : GridParams} {lc : ℕ} {gc : Fin g.b → ℕ}
    (H : SimpleGraph (LocalVertex g.b lc gc))
    (p : Fin g.t) (x : g.Pt) (π : BlockPerm g.b lc gc)
    (T : Finset (g.GridVertex lc gc)) : Prop :=
  Hits H (gridBlockPreimage p x π T)

private def isMarkedBlock {g : GridParams} {lc : ℕ} {gc : Fin g.b → ℕ}
    (p0 : ℝ) (T : Finset (g.GridVertex lc gc)) (p : Fin g.t) (x : g.Pt) : Prop :=
  (∃ c : Fin g.b, (lc : ℝ) * p0 / 4 ≤
      ((Finset.univ.filter fun i : Fin lc => GridVertex.leaf x c i ∈ T).card : ℝ)) ∨
  (∃ c : Fin g.b, (gc c : ℝ) * p0 / 4 ≤
      ((Finset.univ.filter fun i : Fin (gc c) =>
        GridVertex.guard c (g.guardPt p x c) (g.binFin p x) i ∈ T).card : ℝ))

private theorem card_markedBlocks_le {g : GridParams} {lc : ℕ} {gc : Fin g.b → ℕ}
    {k0 p0 ξ X : ℝ} (hk0 : 0 < k0) (hp0 : 0 < p0) (hX : 0 < X)
    (hlc : k0 * X ≤ (lc : ℝ)) (hgc : ∀ c, k0 * X ≤ (gc c : ℝ))
    {T : Finset (g.GridVertex lc gc)} (hT : (T.card : ℝ) ≤ ξ * (g.M : ℝ) * X)
    (p : Fin g.t) :
    (((g.blocks p).filter fun x => isMarkedBlock p0 T p x).card : ℝ) ≤
      4 * ξ * (g.M : ℝ) / (p0 * k0) := by
  let S := (g.blocks p).filter fun x => isMarkedBlock p0 T p x
  let slice : g.Pt → Finset (g.GridVertex lc gc) := fun x => T.filter fun v => g.inBlock p x v
  have hdisj : (S : Set g.Pt).PairwiseDisjoint slice := by
    intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne (g.inBlock_unique (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2)
  have hsub : S.biUnion slice ⊆ T := by
    intro v hv
    obtain ⟨x, _, hvx⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp hvx).1
  have hcard_sum : ∑ x ∈ S, (slice x).card ≤ T.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have heach : ∀ x ∈ S, k0 * X * p0 / 4 ≤ ((slice x).card : ℝ) := by
    intro x hx
    have hxb : g.isBlock p x := by
      have hm := (Finset.mem_filter.mp hx).1
      simpa [GridParams.blocks] using hm
    have hmk := (Finset.mem_filter.mp hx).2
    rcases hmk with ⟨c, hc⟩ | ⟨c, hc⟩
    · let A := Finset.univ.filter fun i : Fin lc => GridVertex.leaf x c i ∈ T
      let f : Fin lc → g.GridVertex lc gc := fun i => GridVertex.leaf x c i
      have hfinj : Function.Injective f := fun i₁ i₂ h => by
        cases h; rfl
      have hAsub : A.image f ⊆ slice x := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, ⟨hxb, rfl⟩⟩
      have hAle : A.card ≤ (slice x).card := by
        rw [← Finset.card_image_of_injective A hfinj]
        exact Finset.card_le_card hAsub
      have hAleR : (A.card : ℝ) ≤ ((slice x).card : ℝ) := Nat.cast_le.mpr hAle
      nlinarith
    · let A := Finset.univ.filter fun i : Fin (gc c) =>
        GridVertex.guard c (g.guardPt p x c) (g.binFin p x) i ∈ T
      let f : Fin (gc c) → g.GridVertex lc gc := fun i =>
        GridVertex.guard c (g.guardPt p x c) (g.binFin p x) i
      have hfinj : Function.Injective f := fun i₁ i₂ h => by
        simp only [f, GridVertex.guard.injEq] at h
        exact eq_of_heq h.2.2.2
      have hAsub : A.image f ⊆ slice x := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, ⟨hxb, rfl⟩⟩
      have hAle : A.card ≤ (slice x).card := by
        rw [← Finset.card_image_of_injective A hfinj]
        exact Finset.card_le_card hAsub
      have hAleR : (A.card : ℝ) ≤ ((slice x).card : ℝ) := Nat.cast_le.mpr hAle
      have hgcc := hgc c
      nlinarith
  have hsum_ge : (S.card : ℝ) * (k0 * X * p0 / 4) ≤ (T.card : ℝ) := by
    calc (S.card : ℝ) * (k0 * X * p0 / 4)
        = ∑ _x ∈ S, (k0 * X * p0 / 4) := by simp
      _ ≤ ∑ x ∈ S, ((slice x).card : ℝ) := Finset.sum_le_sum heach
      _ ≤ (T.card : ℝ) := by exact_mod_cast hcard_sum
  have hden : 0 < p0 * k0 := mul_pos hp0 hk0
  rw [le_div_iff₀ hden]
  have hXpos : 0 < X := hX
  nlinarith

/-- **O01 (Finite uniform-permutation existence):** If the union-bound over all grid pin sets
    and all choices of `⌈t * a / (16 * ℓ^3)⌉₊` unmarked hit blocks is strictly less than `1`,
    then there exists a single choice of per-block permutations `π` such that every grid pin set
    of size at most `ξ * M * X` has at least `t / 2` placements with at most `a / (4 * ℓ^3)`
    hit blocks. -/
theorem O01_exists_good_perms (g : GridParams) {lc : ℕ} {gc : Fin g.b → ℕ}
    (H : SimpleGraph (LocalVertex g.b lc gc))
    {k0 p0 qhit ξ X : ℝ} (hk0 : 0 < k0) (hp0 : 0 < p0) (hp1 : p0 ≤ 1)
    (hqhit0 : 0 ≤ qhit) (hX : 0 < X)
    (hlc : k0 * X ≤ (lc : ℝ)) (hgc : ∀ c, k0 * X ≤ (gc c : ℝ))
    (hqhit : 2 * bernoulliProbability p0 (Hits H) ≤ qhit)
    (htail : ∑ _c : Fin g.b, Real.exp (-((lc : ℝ) * p0) / 8) +
             ∑ c : Fin g.b, Real.exp (-((gc c : ℝ) * p0) / 8) ≤ 1 / 2)
    (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hmark : 4 * ξ * (g.M : ℝ) / (p0 * k0) ≤ (g.numBlocks : ℝ) / (8 * (ℓ : ℝ) ^ 3))
    (hunion : (2 : ℝ) ^ (Fintype.card (g.GridVertex lc gc) + g.t * g.numBlocks) *
        qhit ^ ⌈(g.t : ℝ) * (g.numBlocks : ℝ) / (16 * (ℓ : ℝ) ^ 3)⌉₊ < 1) :
    ∃ π : Fin g.t → g.Pt → BlockPerm g.b lc gc,
      ∀ T : Finset (g.GridVertex lc gc), (T.card : ℝ) ≤ ξ * (g.M : ℝ) * X →
        (g.t : ℝ) / 2 ≤
          ((Finset.univ.filter fun p : Fin g.t =>
            (((g.blocks p).filter fun x => gridBlockHit H p x (π p x) T).card : ℝ) ≤
              (g.numBlocks : ℝ) / (4 * (ℓ : ℝ) ^ 3)).card : ℝ) := by
  let Ω := Fin g.t → g.Pt → BlockPerm g.b lc gc
  let μ := FiniteLaw.uniform Ω
  let r_hit : ℕ := ⌈(g.t : ℝ) * (g.numBlocks : ℝ) / (16 * (ℓ : ℝ) ^ 3)⌉₊
  let Fail : Finset (g.GridVertex lc gc) → Ω → Prop := fun T π =>
    (T.card : ℝ) ≤ ξ * (g.M : ℝ) * X ∧
      ¬ ((g.t : ℝ) / 2 ≤
        ((Finset.univ.filter fun p : Fin g.t =>
          (((g.blocks p).filter fun x => gridBlockHit H p x (π p x) T).card : ℝ) ≤
            (g.numBlocks : ℝ) / (4 * (ℓ : ℝ) ^ 3)).card : ℝ))
  have hsingle : ∀ T : Finset (g.GridVertex lc gc),
      μ.prob (Fail T) ≤ (2 : ℝ) ^ (g.t * g.numBlocks) * qhit ^ r_hit := by
    intro T
    by_cases hT : (T.card : ℝ) ≤ ξ * (g.M : ℝ) * X
    · let allB : Finset (Fin g.t × g.Pt) :=
        Finset.univ.filter fun px => g.isBlock px.1 px.2
      have hallB_card : allB.card = g.t * g.numBlocks := by
        have heq : allB = Finset.univ.biUnion (fun p : Fin g.t => (g.blocks p).image (Prod.mk p)) := by
          ext ⟨p, x⟩
          simp [allB, GridParams.blocks]
        rw [heq, Finset.card_biUnion]
        · calc ∑ p : Fin g.t, ((g.blocks p).image (Prod.mk p)).card
              = ∑ p : Fin g.t, (g.blocks p).card := by
                apply Finset.sum_congr rfl; intro p _
                exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
            _ = ∑ _p : Fin g.t, g.numBlocks := by
                apply Finset.sum_congr rfl; intro p _; exact g.card_blocks p
            _ = g.t * g.numBlocks := by simp
        · intro p₁ _ p₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro px h₁ h₂
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁
          obtain ⟨_, _, heq'⟩ := Finset.mem_image.mp h₂
          exact hne (Prod.mk.inj heq').1.symm
      let U : Finset (Fin g.t × g.Pt) := allB.filter fun px => ¬ isMarkedBlock p0 T px.1 px.2
      have hU_le : U.card ≤ g.t * g.numBlocks :=
        (Finset.card_filter_le _ _).trans hallB_card.le
      let eC : Ω ≃ (Fin g.t × g.Pt → BlockPerm g.b lc gc) :=
        { toFun := fun π px => π px.1 px.2
          invFun := fun f p x => f (p, x)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hfail_imp : ∀ π : Ω, Fail T π →
          r_hit ≤ (U.filter fun px => gridBlockHit H px.1 px.2 (eC π px) T).card := by
        intro π ⟨_, hnot⟩
        push Not at hnot
        let GoodP := Finset.univ.filter fun p : Fin g.t =>
          (((g.blocks p).filter fun x => gridBlockHit H p x (π p x) T).card : ℝ) ≤
            (g.numBlocks : ℝ) / (4 * (ℓ : ℝ) ^ 3)
        let BadP := Finset.univ.filter fun p : Fin g.t =>
          (g.numBlocks : ℝ) / (4 * (ℓ : ℝ) ^ 3) <
            (((g.blocks p).filter fun x => gridBlockHit H p x (π p x) T).card : ℝ)
        have hBad_eq : BadP = Finset.univ.filter (fun p => p ∉ GoodP) := by
          ext p; simp [BadP, GoodP]
        have hadd : GoodP.card + BadP.card = g.t := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin g.t)))
            (p := fun p => p ∈ GoodP)
          rw [← hBad_eq] at this
          simpa [GoodP] using this
        have hBad_gt : (g.t : ℝ) / 2 < (BadP.card : ℝ) := by
          have : (GoodP.card : ℝ) + (BadP.card : ℝ) = (g.t : ℝ) := by exact_mod_cast hadd
          linarith
        have hsubU : BadP.biUnion (fun p =>
            ((g.blocks p).filter fun x =>
              gridBlockHit H p x (π p x) T ∧ ¬ isMarkedBlock p0 T p x).image (Prod.mk p)) ⊆
            U.filter fun px => gridBlockHit H px.1 px.2 (eC π px) T := by
          intro px hpx
          obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hpx
          obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨hxb, hhit, hunm⟩ := Finset.mem_filter.mp hx'
          have hxb' : g.isBlock p x := by simpa [GridParams.blocks] using hxb
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb'⟩, hunm⟩, hhit⟩
        have hcard_bi : (∑ p ∈ BadP,
            ((g.blocks p).filter fun x =>
              gridBlockHit H p x (π p x) T ∧ ¬ isMarkedBlock p0 T p x).card) ≤
            (U.filter fun px => gridBlockHit H px.1 px.2 (eC π px) T).card := by
          calc _ = ∑ p ∈ BadP, (((g.blocks p).filter fun x =>
                  gridBlockHit H p x (π p x) T ∧ ¬ isMarkedBlock p0 T p x).image (Prod.mk p)).card := by
                apply Finset.sum_congr rfl; intro p _
                exact (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
            _ = (BadP.biUnion _).card := by
                rw [Finset.card_biUnion]
                intro p₁ _ p₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro px h₁ h₂
                obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁
                obtain ⟨_, _, heq'⟩ := Finset.mem_image.mp h₂
                exact hne (Prod.mk.inj heq').1.symm
            _ ≤ _ := Finset.card_le_card hsubU
        have hp_each : ∀ p ∈ BadP, (g.numBlocks : ℝ) / (8 * (ℓ : ℝ) ^ 3) ≤
            (((g.blocks p).filter fun x =>
              gridBlockHit H p x (π p x) T ∧ ¬ isMarkedBlock p0 T p x).card : ℝ) := by
          intro p hp
          have hgt := (Finset.mem_filter.mp hp).2
          have hmk : (((g.blocks p).filter fun x => isMarkedBlock p0 T p x).card : ℝ) ≤
              (g.numBlocks : ℝ) / (8 * (ℓ : ℝ) ^ 3) :=
            (card_markedBlocks_le hk0 hp0 hX hlc hgc hT p).trans hmark
          have hcov : ((g.blocks p).filter fun x => gridBlockHit H p x (π p x) T) ⊆
              ((g.blocks p).filter fun x => isMarkedBlock p0 T p x) ∪
              ((g.blocks p).filter fun x =>
                gridBlockHit H p x (π p x) T ∧ ¬ isMarkedBlock p0 T p x) := by
            intro x hx
            obtain ⟨hxb, hhit⟩ := Finset.mem_filter.mp hx
            by_cases hm : isMarkedBlock p0 T p x
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxb, hm⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxb, hhit, hm⟩)
          have hcle : ((g.blocks p).filter fun x => gridBlockHit H p x (π p x) T).card ≤
              ((g.blocks p).filter fun x => isMarkedBlock p0 T p x).card +
              ((g.blocks p).filter fun x =>
                gridBlockHit H p x (π p x) T ∧ ¬ isMarkedBlock p0 T p x).card :=
            (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
          have hcleR : (((g.blocks p).filter fun x => gridBlockHit H p x (π p x) T).card : ℝ) ≤
              (((g.blocks p).filter fun x => isMarkedBlock p0 T p x).card : ℝ) +
              (((g.blocks p).filter fun x =>
                gridBlockHit H p x (π p x) T ∧ ¬ isMarkedBlock p0 T p x).card : ℝ) := by
            exact_mod_cast hcle
          have hℓpos : (0 : ℝ) < (ℓ : ℝ) ^ 3 := by positivity
          have : (g.numBlocks : ℝ) / (4 * (ℓ : ℝ) ^ 3) - (g.numBlocks : ℝ) / (8 * (ℓ : ℝ) ^ 3) =
              (g.numBlocks : ℝ) / (8 * (ℓ : ℝ) ^ 3) := by ring
          linarith
        have htot : (g.t : ℝ) * (g.numBlocks : ℝ) / (16 * (ℓ : ℝ) ^ 3) ≤
            ((U.filter fun px => gridBlockHit H px.1 px.2 (eC π px) T).card : ℝ) := by
          have ha_nn : 0 ≤ (g.numBlocks : ℝ) / (8 * (ℓ : ℝ) ^ 3) := by positivity
          have hsumR : (BadP.card : ℝ) * ((g.numBlocks : ℝ) / (8 * (ℓ : ℝ) ^ 3)) ≤
              ∑ p ∈ BadP, (((g.blocks p).filter fun x =>
                gridBlockHit H p x (π p x) T ∧ ¬ isMarkedBlock p0 T p x).card : ℝ) := by
            calc _ = ∑ _p ∈ BadP, ((g.numBlocks : ℝ) / (8 * (ℓ : ℝ) ^ 3)) := by simp
              _ ≤ _ := Finset.sum_le_sum hp_each
          have hcard_biR : (∑ p ∈ BadP, (((g.blocks p).filter fun x =>
                gridBlockHit H p x (π p x) T ∧ ¬ isMarkedBlock p0 T p x).card : ℝ)) ≤
              ((U.filter fun px => gridBlockHit H px.1 px.2 (eC π px) T).card : ℝ) := by
            exact_mod_cast hcard_bi
          have hmul : (g.t : ℝ) * (g.numBlocks : ℝ) / (16 * (ℓ : ℝ) ^ 3) =
              ((g.t : ℝ) / 2) * ((g.numBlocks : ℝ) / (8 * (ℓ : ℝ) ^ 3)) := by ring
          nlinarith
        exact Nat.ceil_le.mpr htot
      have hpx_prob : ∀ px ∈ U,
          (FiniteLaw.uniform (BlockPerm g.b lc gc)).prob
            (fun σ => gridBlockHit H px.1 px.2 σ T) ≤ qhit := by
        rintro ⟨p, x⟩ hpx
        have hunm := (Finset.mem_filter.mp hpx).2
        simp only [isMarkedBlock, not_or, not_exists, not_le] at hunm
        let Lp : Fin g.b → Finset (Fin lc) :=
          fun c => Finset.univ.filter fun i => GridVertex.leaf x c i ∈ T
        let Gp : ∀ c : Fin g.b, Finset (Fin (gc c)) :=
          fun c => Finset.univ.filter fun i =>
            GridVertex.guard c (g.guardPt p x c) (g.binFin p x) i ∈ T
        have hev : (fun σ : BlockPerm g.b lc gc => gridBlockHit H p x σ T) =
            (fun σ => Hits H (blockPermPullback σ Lp Gp)) := by
          funext σ
          simp only [gridBlockHit, gridBlockPreimage, blockPermPullback_eq_blockEmbed, Lp, Gp]
        rw [hev]
        have hL' : ∀ c, ((Lp c).card : ℝ) < (lc : ℝ) * p0 / 2 := by
          intro c
          have h1 := hunm.1 c
          have h2 : 0 < (lc : ℝ) * p0 := mul_pos (lt_of_lt_of_le (mul_pos hk0 hX) hlc) hp0
          linarith
        have hG' : ∀ c, ((Gp c).card : ℝ) < (gc c : ℝ) * p0 / 2 := by
          intro c
          have h1 := hunm.2 c
          have h2 : 0 < (gc c : ℝ) * p0 := mul_pos (lt_of_lt_of_le (mul_pos hk0 hX) (hgc c)) hp0
          linarith
        exact (blockPerm_hits_prob_le H hp0.le hp1 Lp Gp hL' hG' htail).trans hqhit
      calc μ.prob (Fail T)
          ≤ μ.prob (fun π => r_hit ≤ (U.filter fun px =>
              gridBlockHit H px.1 px.2 (eC π px) T).card) := μ.prob_mono hfail_imp
        _ = (FiniteLaw.uniform (Fin g.t × g.Pt → BlockPerm g.b lc gc)).prob
              (fun f => r_hit ≤ (U.filter fun px => gridBlockHit H px.1 px.2 (f px) T).card) :=
            finiteLaw_uniform_prob_comp_equiv eC
              (fun f => r_hit ≤ (U.filter fun px => gridBlockHit H px.1 px.2 (f px) T).card)
        _ = (FiniteLaw.pi (fun _ : Fin g.t × g.Pt => FiniteLaw.uniform (BlockPerm g.b lc gc))).prob
              (fun f => r_hit ≤ (U.filter fun px => gridBlockHit H px.1 px.2 (f px) T).card) :=
            (finiteLaw_pi_uniform_prob _).symm
        _ ≤ (2 : ℝ) ^ U.card * qhit ^ r_hit :=
            finiteLaw_pi_card_filter_ge_le _ U (fun px σ => gridBlockHit H px.1 px.2 σ T)
              r_hit hqhit0 hpx_prob
        _ ≤ (2 : ℝ) ^ (g.t * g.numBlocks) * qhit ^ r_hit := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg hqhit0 _)
            exact pow_le_pow_right₀ (by norm_num) hU_le
    · have hempty : μ.prob (Fail T) = 0 := le_antisymm
        (calc μ.prob (Fail T) ≤ μ.prob (fun _ => False) := μ.prob_mono (fun _ h => hT h.1)
          _ = 0 := by simp [FiniteLaw.prob])
        (μ.prob_nonneg _)
      rw [hempty]
      positivity
  have htot_lt : μ.prob (fun π => ∃ T : Finset (g.GridVertex lc gc), Fail T π) < 1 := by
    calc μ.prob (fun π => ∃ T : Finset (g.GridVertex lc gc), Fail T π)
        ≤ ∑ T : Finset (g.GridVertex lc gc), μ.prob (Fail T) := finiteLaw_prob_exists_le μ _
      _ ≤ ∑ _T : Finset (g.GridVertex lc gc), (2 : ℝ) ^ (g.t * g.numBlocks) * qhit ^ r_hit :=
          Finset.sum_le_sum fun T _ => hsingle T
      _ = (2 : ℝ) ^ Fintype.card (g.GridVertex lc gc) *
            ((2 : ℝ) ^ (g.t * g.numBlocks) * qhit ^ r_hit) := by
          simp [Fintype.card_finset]
      _ = (2 : ℝ) ^ (Fintype.card (g.GridVertex lc gc) + g.t * g.numBlocks) * qhit ^ r_hit := by
          rw [pow_add, mul_assoc]
      _ < 1 := hunion
  obtain ⟨π, hπ⟩ := finiteLaw_exists_not_of_prob_lt_one μ htot_lt
  refine ⟨π, fun T hT => ?_⟩
  by_contra hbad
  exact hπ ⟨T, hT, hbad⟩

/-! ### Part 2: Elementary exponential-log helpers for outer asymptotics -/

private theorem pow_le_mul_exp {z : ℝ} (hz : 0 ≤ z) (k : ℕ) :
    z ^ k ≤ (Nat.factorial k : ℝ) * Real.exp z := by
  have h := Real.pow_div_factorial_le_exp z hz k
  have hf : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  exact (div_le_iff₀ hf).mp h |>.trans_eq (mul_comm _ _)

private theorem exists_exp_dominates_pow4 (C : ℝ) (_hC : 0 ≤ C) :
    ∀ z : ℝ, max 1 (240 * C + 1) ≤ z → C * z ^ 4 ≤ Real.exp z / 2 := by
  intro z hz
  have hz1 : 1 ≤ z := le_trans (le_max_left _ _) hz
  have hzC : 240 * C + 1 ≤ z := le_trans (le_max_right _ _) hz
  have h5 := pow_le_mul_exp (by linarith : 0 ≤ z) 5
  have hfac : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hfac] at h5
  have hz4 : 0 ≤ z ^ 4 := by positivity
  have hstep : z ^ 5 = z * z ^ 4 := by ring
  nlinarith

private theorem exists_exp_dominates_sq :
    ∀ z : ℝ, 24 ≤ z → z ^ 2 ≤ Real.exp z / 4 := by
  intro z hz
  have h3 := pow_le_mul_exp (by linarith : 0 ≤ z) 3
  have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac] at h3
  have hz2 : 0 ≤ z ^ 2 := by positivity
  have hstep : z ^ 3 = z * z ^ 2 := by ring
  nlinarith

/-- Bundled outer grid + asymptotic parameters at a fixed `(b, k0, p0, η)` and large `n`. -/
structure OuterScale (b n : ℕ) where
  g : GridParams
  X : ℝ
  v : ℝ
  ℓ : ℕ
  r : ℕ
  d0 : ℕ
  q : ℕ
  hb_eq : g.b = b
  hℓ_eq : ℓ = Nat.sqrt b
  hℓ_ge : 2 ≤ ℓ
  hℓ_sq : ℓ ^ 2 ≤ b
  ht_pos : 0 < g.t
  hX_eq : X = (1 - 1 / (b : ℝ)) * (n : ℝ) / ((b : ℝ) * (g.M : ℝ))
  hv_eq : v = Real.log (Real.log X)
  hr_eq : r = g.numBlocks / ℓ
  hd0_eq : d0 = r / ℓ ^ 2
  hq_eq : q = ⌊(g.M : ℝ) * X / ((b : ℝ) ^ 2 * (ℓ : ℝ) * (g.t : ℝ) * (ℓ : ℝ) ^ r)⌋₊
  hX_pos : 0 < X
  hv_pos : 0 < v
  ha_ge_half : (g.M : ℝ) / 2 ≤ (g.numBlocks : ℝ)
  ha_ge_frac : (1 - 4 / (b : ℝ)) * (g.M : ℝ) ≤ (g.numBlocks : ℝ)
  ha_le_M : g.numBlocks ≤ g.M
  ha_large : 16 * b * ℓ ^ 3 ≤ g.numBlocks
  hr_mul_le : r * ℓ ≤ g.numBlocks
  hd0_mul_le : d0 * ℓ ^ 2 ≤ r
  hd0_ge_hit : (g.numBlocks : ℝ) / (4 * (ℓ : ℝ) ^ 3) ≤ (d0 : ℝ)
  hq_pos : 0 < q
  hq_lower : (g.M : ℝ) * X / 2 ≤ (b : ℝ) ^ 2 * (ℓ : ℝ) * (g.t : ℝ) * (ℓ : ℝ) ^ r * (q : ℝ)
  hq_upper : (b : ℝ) ^ 2 * (ℓ : ℝ) * (g.t : ℝ) * (ℓ : ℝ) ^ r * (q : ℝ) ≤ (g.M : ℝ) * X

/-- **O01 (Asymptotic parameter bundle):** For all sufficiently large `b` and any `k0, p0, η > 0`,
    `X0 : ℝ`, `z = log log log n`, `X = (1 - 1/b) n / (b M)`, `v = log log X` satisfy all
    asymptotic size, tail, and union-bound inequalities for all sufficiently large `n`. -/
theorem O01_asymptotics :
    ∀ᶠ b : ℕ in atTop,
      1000 ≤ b ∧
      ∀ (k0 p0 η X0 : ℝ), 0 < k0 → 0 < p0 → p0 < 1 → 0 < η →
        let ℓ := Nat.sqrt b
        let ξ := min (p0 * k0 / (64 * (ℓ : ℝ) ^ 3)) (1 / (8 * (b : ℝ) ^ 2 * (ℓ : ℝ)))
        0 < ξ ∧
        ∀ᶠ n : ℕ in atTop, ∃ sc : OuterScale b n,
          X0 ≤ sc.X ∧
          16 ≤ sc.X ∧
          2 * (b : ℝ) * Real.exp (-(k0 * sc.X * p0) / 8) ≤ 1 / 2 ∧
          4 * ξ * (sc.g.M : ℝ) / (p0 * k0) ≤ (sc.g.numBlocks : ℝ) / (8 * (ℓ : ℝ) ^ 3) ∧
          (∀ V : ℕ, (V : ℝ) ≤ (1 + 66 / (b : ℝ) ^ 2) * (b : ℝ) * (sc.g.M : ℝ) * sc.X →
            (2 : ℝ) ^ (V + sc.g.t * sc.g.numBlocks) *
              (2 * Real.exp (-η * sc.X / sc.v ^ 36)) ^
                ⌈(sc.g.t : ℝ) * (sc.g.numBlocks : ℝ) / (16 * (ℓ : ℝ) ^ 3)⌉₊ < 1) := by
  filter_upwards [GridParams.exists_of_G01, eventually_ge_atTop (1000 : ℕ)] with b hG01 hb
  refine ⟨hb, ?_⟩
  intro k0 p0 η X0 hk0 hp0 hp1 hη
  dsimp only
  set ℓ : ℕ := Nat.sqrt b with hℓ_def
  have hℓ_ge : 2 ≤ ℓ := by
    rw [hℓ_def]
    exact (Nat.le_sqrt).mpr (by omega)
  have hℓ_sq : ℓ ^ 2 ≤ b := by
    rw [hℓ_def, sq]; exact Nat.sqrt_le b
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  set ξ : ℝ := min (p0 * k0 / (64 * (ℓ : ℝ) ^ 3)) (1 / (8 * (b : ℝ) ^ 2 * (ℓ : ℝ))) with hξ_def
  have hξ_pos : 0 < ξ := by
    apply lt_min <;> positivity
  refine ⟨hξ_pos, ?_⟩
  rw [Filter.eventually_atTop] at hG01
  obtain ⟨Z_g01, hZ_g01⟩ := hG01
  let K_t : ℝ := (2 * (b : ℝ) + 1) * (64 * (ℓ : ℝ) ^ 3) / η + 4 / η + 16
  obtain ⟨Z0, hZ0_g01, hZ0_100, hZ0_pow4, hZ0_kt, hZ0_logX, hZ0_b⟩ :
      ∃ Z0 : ℝ,
        Z_g01 ≤ Z0 ∧ 100 ≤ Z0 ∧
        max 1 (240 * (4 * (b : ℝ) ^ 14) + 1) ≤ Z0 ∧
        37 + K_t ≤ Z0 ∧
        Real.log (max 16 (max X0 (32 * (b : ℝ) / (k0 * p0) + 16))) ≤ Z0 ∧
        4 * (b : ℝ) + 100 ≤ Z0 := by
    refine ⟨Z_g01 ⊔ 100 ⊔ max 1 (240 * (4 * (b : ℝ) ^ 14) + 1) ⊔ (37 + K_t) ⊔
      Real.log (max 16 (max X0 (32 * (b : ℝ) / (k0 * p0) + 16))) ⊔ (4 * (b : ℝ) + 100),
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  let N0 : ℕ := ⌈Real.exp (Real.exp (Real.exp Z0))⌉₊ + 1
  rw [Filter.eventually_atTop]
  refine ⟨N0, fun n hn => ?_⟩
  have hnR : Real.exp (Real.exp (Real.exp Z0)) ≤ (n : ℝ) := by
    have : (⌈Real.exp (Real.exp (Real.exp Z0))⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _ ≤ n)
    exact (Nat.le_ceil _).trans this
  set z : ℝ := Real.log (Real.log (Real.log (n : ℝ))) with hz_def
  have hlogn_ge : Real.exp (Real.exp Z0) ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp (Real.exp (Real.exp Z0))]
    exact Real.log_le_log (Real.exp_pos _) hnR
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogn_ge
  have hlln_ge : Real.exp Z0 ≤ Real.log (Real.log (n : ℝ)) := by
    rw [← Real.log_exp (Real.exp Z0)]
    exact Real.log_le_log (Real.exp_pos _) hlogn_ge
  have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := lt_of_lt_of_le (Real.exp_pos _) hlln_ge
  have hz_ge : Z0 ≤ z := by
    rw [hz_def, ← Real.log_exp Z0]
    exact Real.log_le_log (Real.exp_pos _) hlln_ge
  have hz_100 : 100 ≤ z := hZ0_100.trans hz_ge
  have hz_g01 : Z_g01 ≤ z := hZ0_g01.trans hz_ge
  have hz_exp : Real.log (Real.log (n : ℝ)) = Real.exp z := (Real.exp_log hlln_pos).symm
  have hln_exp : Real.log (n : ℝ) = Real.exp (Real.exp z) := by
    rw [← hz_exp, Real.exp_log hlogn_pos]
  obtain ⟨g, hgb, hgL, hgf, hgd, hgt, hgt_pos⟩ := hZ_g01 z hz_g01
  set X : ℝ := (1 - 1 / (b : ℝ)) * (n : ℝ) / ((b : ℝ) * (g.M : ℝ)) with hX_def
  set v : ℝ := Real.log (Real.log X) with hv_def
  have hM_pos : (0 : ℝ) < (g.M : ℝ) := Nat.cast_pos.mpr g.M_pos
  have hb_ge1000 : (1000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h1mb : (1 / 2 : ℝ) ≤ 1 - 1 / (b : ℝ) := by
    rw [le_sub_iff_add_le]
    have : 1 / (b : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  -- Bound `log M ≤ 4 * b^14 * z^4 ≤ exp z / 2`
  have hf_le : (g.f : ℝ) ≤ 2 * (b : ℝ) ^ 4 * z ^ 2 := by
    rw [hgf]
    have h1a : (1 : ℝ) ≤ (b : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hb_ge1000])
    have h1b : (1 : ℝ) ≤ z ^ 2 := one_le_pow₀ (by linarith only [hz_100])
    have h1 : 1 ≤ (b : ℝ) ^ 4 * z ^ 2 := one_le_mul_of_one_le_of_one_le h1a h1b
    linarith only [h1, (Nat.ceil_lt_add_one (by linarith only [h1] : 0 ≤ (b : ℝ) ^ 4 * z ^ 2)).le]
  have hL_R : (g.L : ℝ) = (b : ℝ) ^ 2 := by rw [hgL]; push_cast; ring
  have hQ_le : (g.Q : ℝ) ≤ 2 * (b : ℝ) ^ 6 * z ^ 2 := by
    have hQ : (g.Q : ℝ) = (g.L : ℝ) * (g.f : ℝ) := by simp [GridParams.Q]
    rw [hQ, hL_R]
    exact (mul_le_mul_of_nonneg_left hf_le (by positivity)).trans_eq (by ring)
  have hd_le : (g.d : ℝ) ≤ 2 * (b : ℝ) ^ 8 * z ^ 2 := by
    have hd : (g.d : ℝ) = (g.L : ℝ) ^ 2 * (g.f : ℝ) := by rw [hgd]; push_cast; ring
    rw [hd, hL_R]
    exact (mul_le_mul_of_nonneg_left hf_le (by positivity)).trans_eq (by ring)
  have hlogM_le : Real.log (g.M : ℝ) ≤ Real.exp z / 2 := by
    have hMeq : (g.M : ℝ) = (g.Q : ℝ) ^ g.d := by simp [GridParams.M]
    rw [hMeq, Real.log_pow]
    have hlogQ : Real.log (g.Q : ℝ) ≤ (g.Q : ℝ) :=
      (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr g.Q_pos)).trans (by linarith)
    have hprod : (g.d : ℝ) * Real.log (g.Q : ℝ) ≤ 4 * (b : ℝ) ^ 14 * z ^ 4 := by
      have hd_nn : 0 ≤ (g.d : ℝ) := Nat.cast_nonneg _
      have hQ_pos : 0 < (g.Q : ℝ) := Nat.cast_pos.mpr g.Q_pos
      have h1 : (g.d : ℝ) * Real.log (g.Q : ℝ) ≤ (g.d : ℝ) * (2 * (b : ℝ) ^ 6 * z ^ 2) :=
        mul_le_mul_of_nonneg_left (hlogQ.trans hQ_le) hd_nn
      have h2 : (g.d : ℝ) * (2 * (b : ℝ) ^ 6 * z ^ 2) ≤
          (2 * (b : ℝ) ^ 8 * z ^ 2) * (2 * (b : ℝ) ^ 6 * z ^ 2) :=
        mul_le_mul_of_nonneg_right hd_le (by positivity)
      linarith
    refine hprod.trans (exists_exp_dominates_pow4 (4 * (b : ℝ) ^ 14) (by positivity) z ?_)
    exact hZ0_pow4.trans hz_ge
  -- Lower bound `log X ≥ (1/2) * exp (exp z)`
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hnR
  have hX_pos : 0 < X := by
    rw [hX_def]; positivity
  have hexp_z_ge : 100 ≤ Real.exp z := by linarith only [hz_100, Real.add_one_le_exp z]
  have hexp_z_gt : 4 * (b : ℝ) + 100 ≤ Real.exp z := by
    have hzb : 4 * (b : ℝ) + 100 ≤ z := hZ0_b.trans hz_ge
    linarith only [hzb, Real.add_one_le_exp z]
  have hlogX_ge : Real.exp (Real.exp z) / 2 ≤ Real.log X := by
    have hXeq' : Real.log X = Real.log (1 - 1 / (b : ℝ)) + Real.log (n : ℝ) -
        Real.log (b : ℝ) - Real.log (g.M : ℝ) := by
      rw [hX_def, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by linarith) hn_pos.ne', Real.log_mul hb_pos.ne' hM_pos.ne']
      ring
    rw [hXeq', hln_exp]
    have hlog_half : -(1 : ℝ) ≤ Real.log (1 - 1 / (b : ℝ)) := by
      have : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      rw [← Real.log_exp (-1)]
      exact Real.log_le_log (Real.exp_pos _) (this.trans h1mb)
    have hlogb : Real.log (b : ℝ) ≤ (b : ℝ) :=
      (Real.log_le_sub_one_of_pos hb_pos).trans (by linarith)
    have hu_sq := exists_exp_dominates_sq (Real.exp z) (by linarith only [hexp_z_ge])
    have hez_le : Real.exp z ≤ (Real.exp z) ^ 2 / 4 := by nlinarith only [hexp_z_ge]
    linarith only [hlog_half, hlogb, hlogM_le, hu_sq, hez_le, hexp_z_gt, hexp_z_ge]
  -- Bound `X ≥ exp (log X) ≥ max 16 (max X0 ...)`
  have hlogX_ge_z : Real.exp z ≤ Real.log X := by
    have hu_sq := exists_exp_dominates_sq (Real.exp z) (by linarith only [hexp_z_ge])
    nlinarith only [hlogX_ge, hu_sq, hexp_z_ge]
  have hX_big_log : Real.log (max 16 (max X0 (32 * (b : ℝ) / (k0 * p0) + 16))) ≤ Real.log X := by
    have hz_log : Real.log (max 16 (max X0 (32 * (b : ℝ) / (k0 * p0) + 16))) ≤ z := hZ0_logX.trans hz_ge
    linarith only [hz_log, hlogX_ge_z, Real.add_one_le_exp z]
  have hX_big : max 16 (max X0 (32 * (b : ℝ) / (k0 * p0) + 16)) ≤ X := by
    have hpos : 0 < max 16 (max X0 (32 * (b : ℝ) / (k0 * p0) + 16)) := by positivity
    rw [← Real.exp_log hpos, ← Real.exp_log hX_pos]
    exact Real.exp_le_exp.mpr hX_big_log
  have hX_16 : 16 ≤ X := (le_max_left _ _).trans hX_big
  have hX_X0 : X0 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX_big)
  have hX_tail_req : 32 * (b : ℝ) / (k0 * p0) + 16 ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hX_big)
  -- Upper bound `X ≤ n` and hence `v ≤ exp z`
  have hX_le_n : X ≤ (n : ℝ) := by
    rw [hX_def]
    have hinv_nn : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    have h1 : (1 - 1 / (b : ℝ)) * (n : ℝ) ≤ (n : ℝ) := by nlinarith only [hinv_nn, hn_pos]
    have hM1 : (1 : ℝ) ≤ (g.M : ℝ) := by exact_mod_cast g.M_pos
    have h2 : (1 : ℝ) ≤ (b : ℝ) * (g.M : ℝ) := by nlinarith only [hb_ge1000, hM1]
    exact (div_le_iff₀ (mul_pos hb_pos hM_pos)).mpr (by nlinarith only [h1, h2, hn_pos])
  have hlogX_gt1 : 1 < Real.log X := by linarith only [hlogX_ge_z, hexp_z_ge]
  have hlogX_pos : 0 < Real.log X := by linarith only [hlogX_gt1]
  have hv_pos : 0 < v := Real.log_pos hlogX_gt1
  have hv_le : v ≤ Real.exp z := by
    rw [hv_def, ← hz_exp]
    exact Real.log_le_log hlogX_pos (Real.log_le_log hX_pos hX_le_n)
  -- Block count and `r, d0, q` bounds
  let p0_fin : Fin g.t := ⟨0, hgt_pos⟩
  have ha_ge_frac : (1 - 4 / (b : ℝ)) * (g.M : ℝ) ≤ (g.numBlocks : ℝ) := by
    have h := g.card_blocks_ge p0_fin
    rw [g.card_blocks p0_fin, hgb] at h
    exact h
  have ha_ge_half : (g.M : ℝ) / 2 ≤ (g.numBlocks : ℝ) := by
    have h4b : 4 / (b : ℝ) ≤ 1 / 2 :=
      (div_le_div_iff₀ hb_pos (by norm_num)).mpr (by linarith only [hb_ge1000])
    have hfac : (1 / 2 : ℝ) * (g.M : ℝ) ≤ (1 - 4 / (b : ℝ)) * (g.M : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [h4b]) hM_pos.le
    linarith only [hfac, ha_ge_frac]
  have ha_le_M : g.numBlocks ≤ g.M := by
    rw [← g.card_blocks p0_fin]
    exact (Finset.card_le_univ _).trans_eq g.card_Pt
  have ha_large : 16 * b * ℓ ^ 3 ≤ g.numBlocks := by
    have hℓ_le_b : ℓ ≤ b := by rw [hℓ_def]; exact Nat.sqrt_le_self b
    have hM_ge_f : ⌈(b : ℝ) ^ 4 * z ^ 2⌉₊ ≤ g.M := by
      rw [← hgf]
      have h1' : g.f ≤ g.Q := Nat.le_mul_of_pos_left g.f g.L_pos
      have h2' : 1 ≤ g.d := by rw [hgd]; exact Nat.mul_pos (pow_pos g.L_pos 2) g.hf
      exact h1'.trans (Nat.le_self_pow (by omega) g.Q)
    have hf_ge : 32 * (b : ℝ) ^ 4 ≤ (g.M : ℝ) := by
      have hz2 : (32 : ℝ) ≤ z ^ 2 := by nlinarith only [hz_100]
      have h' : (32 : ℝ) * (b : ℝ) ^ 4 ≤ (b : ℝ) ^ 4 * z ^ 2 :=
        (mul_le_mul_of_nonneg_left hz2 (by positivity)).trans_eq' (by ring)
      have h'' : (b : ℝ) ^ 4 * z ^ 2 ≤ (⌈(b : ℝ) ^ 4 * z ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h''' : (⌈(b : ℝ) ^ 4 * z ^ 2⌉₊ : ℝ) ≤ (g.M : ℝ) := by exact_mod_cast hM_ge_f
      linarith only [h', h'', h''']
    have hℓ3_le : (ℓ : ℝ) ^ 3 ≤ (b : ℝ) ^ 3 :=
      pow_le_pow_left₀ hℓ_pos.le (by exact_mod_cast hℓ_le_b) 3
    have h16 : (16 * (b : ℝ) * (ℓ : ℝ) ^ 3) ≤ 16 * (b : ℝ) ^ 4 :=
      (mul_le_mul_of_nonneg_left hℓ3_le (by positivity)).trans_eq (by ring)
    have h16R : ((16 * b * ℓ ^ 3 : ℕ) : ℝ) ≤ (g.numBlocks : ℝ) := by
      push_cast; linarith only [h16, hf_ge, ha_ge_half]
    exact_mod_cast h16R
  set r : ℕ := g.numBlocks / ℓ
  set d0 : ℕ := r / ℓ ^ 2
  have hr_mul_le : r * ℓ ≤ g.numBlocks := Nat.div_mul_le_self _ _
  have hd0_mul_le : d0 * ℓ ^ 2 ≤ r := Nat.div_mul_le_self _ _
  have hd0_eq' : d0 = g.numBlocks / ℓ ^ 3 := by
    rw [show d0 = (g.numBlocks / ℓ) / ℓ ^ 2 from rfl, Nat.div_div_eq_div_mul, ← pow_succ']
  have hd0_ge_hit : (g.numBlocks : ℝ) / (4 * (ℓ : ℝ) ^ 3) ≤ (d0 : ℝ) := by
    rw [hd0_eq']
    have hℓ3_pos : 0 < ℓ ^ 3 := by positivity
    have hdiv := Nat.div_add_mod g.numBlocks (ℓ ^ 3)
    have hmod := Nat.mod_lt g.numBlocks hℓ3_pos
    have h1 : g.numBlocks ≤ ℓ ^ 3 * (g.numBlocks / ℓ ^ 3) + ℓ ^ 3 := by omega
    have h1R : (g.numBlocks : ℝ) ≤ (ℓ : ℝ) ^ 3 * ((g.numBlocks / ℓ ^ 3 : ℕ) : ℝ) + (ℓ : ℝ) ^ 3 := by
      exact_mod_cast h1
    have ha4 : 4 * ℓ ^ 3 ≤ g.numBlocks := le_trans (Nat.mul_le_mul_right _ (by omega : 4 ≤ 16 * b)) ha_large
    have ha4R : 4 * (ℓ : ℝ) ^ 3 ≤ (g.numBlocks : ℝ) := by exact_mod_cast ha4
    rw [div_le_iff₀ (by positivity)]
    linarith only [h1R, ha4R]
  -- Bound `t`
  have ht_ge : Real.exp (z ^ 2) ≤ (g.t : ℝ) := by rw [hgt]; exact Nat.le_ceil _
  have ht_le : (g.t : ℝ) ≤ 2 * Real.exp (z ^ 2) := by
    rw [hgt]
    have he1 : (1 : ℝ) ≤ Real.exp (z ^ 2) := Real.one_le_exp (by positivity)
    linarith only [he1, (Nat.ceil_lt_add_one (Real.exp_pos (z ^ 2)).le).le]
  -- Bound `b^2 * ℓ * t * ℓ^r ≤ X / 2 ≤ M * X / 2`
  have hr_le_M : r ≤ g.M := (Nat.div_le_self _ _).trans ha_le_M
  have hℓ_le_b : (ℓ : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast (show ℓ ≤ b by rw [hℓ_def]; exact Nat.sqrt_le_self b)
  have hword_den_le : (b : ℝ) ^ 2 * (ℓ : ℝ) * (g.t : ℝ) * (ℓ : ℝ) ^ r ≤ (g.M : ℝ) * X / 2 := by
    have hM1 : (1 : ℝ) ≤ (g.M : ℝ) := by exact_mod_cast g.M_pos
    suffices hs : 2 * (b : ℝ) ^ 2 * (ℓ : ℝ) * (g.t : ℝ) * (ℓ : ℝ) ^ r ≤ X by
      nlinarith only [hs, hM1, hX_pos]
    have hpos_lhs : 0 < 2 * (b : ℝ) ^ 2 * (ℓ : ℝ) * (g.t : ℝ) * (ℓ : ℝ) ^ r := by
      have : (0 : ℝ) < (g.t : ℝ) := Nat.cast_pos.mpr hgt_pos
      positivity
    rw [← Real.exp_log hpos_lhs, ← Real.exp_log hX_pos]
    apply Real.exp_le_exp.mpr
    have hlog_lhs : Real.log (2 * (b : ℝ) ^ 2 * (ℓ : ℝ) * (g.t : ℝ) * (ℓ : ℝ) ^ r) ≤
        Real.log (4 * (b : ℝ) ^ 3) + z ^ 2 + (g.M : ℝ) * (b : ℝ) := by
      have ht_posR : (0 : ℝ) < (g.t : ℝ) := Nat.cast_pos.mpr hgt_pos
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) ht_posR.ne', Real.log_pow]
      have h1 : Real.log (2 * (b : ℝ) ^ 2 * (ℓ : ℝ)) + Real.log (g.t : ℝ) ≤
          Real.log (4 * (b : ℝ) ^ 3) + z ^ 2 := by
        have h1a : 2 * (b : ℝ) ^ 2 * (ℓ : ℝ) * (g.t : ℝ) ≤
            (4 * (b : ℝ) ^ 3) * Real.exp (z ^ 2) := by
          have hb2ℓ : (b : ℝ) ^ 2 * (ℓ : ℝ) ≤ (b : ℝ) ^ 3 :=
            (mul_le_mul_of_nonneg_left hℓ_le_b (by positivity)).trans_eq (by ring)
          have hp : 2 * ((b : ℝ) ^ 2 * (ℓ : ℝ)) * (g.t : ℝ) ≤
              (2 * (b : ℝ) ^ 3) * (2 * Real.exp (z ^ 2)) :=
            mul_le_mul (by linarith only [hb2ℓ]) ht_le ht_posR.le (by positivity)
          linarith only [hp]
        rw [← Real.log_mul (by positivity) ht_posR.ne',
          ← Real.log_exp (z ^ 2), ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
        exact Real.log_le_log (by positivity) h1a
      have h2 : (r : ℝ) * Real.log (ℓ : ℝ) ≤ (g.M : ℝ) * (b : ℝ) := by
        have hrR : (r : ℝ) ≤ (g.M : ℝ) := Nat.cast_le.mpr hr_le_M
        have hlℓ : Real.log (ℓ : ℝ) ≤ (b : ℝ) :=
          (Real.log_le_sub_one_of_pos hℓ_pos).trans (by linarith only [hℓ_le_b])
        have hlℓ_nn : 0 ≤ Real.log (ℓ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ℓ))
        exact mul_le_mul hrR hlℓ hlℓ_nn hM_pos.le
      linarith only [h1, h2]
    have hM_exp : (g.M : ℝ) ≤ Real.exp (Real.exp z / 2) := by
      rw [← Real.exp_log hM_pos]
      exact Real.exp_le_exp.mpr hlogM_le
    set u : ℝ := Real.exp z / 2
    have hu_ge : 2 * (b : ℝ) + 50 ≤ u := by simp only [u]; linarith only [hexp_z_gt]
    have heu_ge : 4 * (b : ℝ) ≤ Real.exp u := by
      have h2 := pow_le_mul_exp (by linarith only [hu_ge, hb_ge1000] : 0 ≤ u) 2
      have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
      rw [hfac] at h2
      nlinarith only [hu_ge, hb_ge1000, h2]
    have hMb_le : (g.M : ℝ) * (b : ℝ) ≤ Real.exp (Real.exp z) / 4 := by
      have hsq : Real.exp (Real.exp z) = Real.exp u * Real.exp u := by
        rw [← Real.exp_add]; congr 1; simp only [u]; ring
      have hpr : (g.M : ℝ) * (4 * (b : ℝ)) ≤ Real.exp u * Real.exp u :=
        mul_le_mul hM_exp heu_ge (by positivity) (Real.exp_pos _).le
      linarith only [hsq, hpr]
    have hfirst_le : Real.log (4 * (b : ℝ) ^ 3) + z ^ 2 ≤ Real.exp (Real.exp z) / 4 := by
      have hlb3 : Real.log (4 * (b : ℝ) ^ 3) ≤ 4 * (b : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        have hl4 : Real.log 4 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        have hlb : Real.log (b : ℝ) ≤ (b : ℝ) := (Real.log_le_sub_one_of_pos hb_pos).trans (by linarith only [hb_ge1000])
        linarith only [hl4, hlb, hb_ge1000]
      have hz2 : z ^ 2 ≤ Real.exp z / 4 := exists_exp_dominates_sq z (by linarith only [hz_100])
      have hez2 : Real.exp z ≤ Real.exp (Real.exp z) / 8 := by
        have hsq := exists_exp_dominates_sq (Real.exp z) (by linarith only [hexp_z_ge])
        nlinarith only [hsq, hexp_z_ge]
      linarith only [hlb3, hz2, hez2, hexp_z_gt]
    linarith only [hlog_lhs, hMb_le, hfirst_le, hlogX_ge]
  set q : ℕ := ⌊(g.M : ℝ) * X / ((b : ℝ) ^ 2 * (ℓ : ℝ) * (g.t : ℝ) * (ℓ : ℝ) ^ r)⌋₊
  set D_w : ℝ := (b : ℝ) ^ 2 * (ℓ : ℝ) * (g.t : ℝ) * (ℓ : ℝ) ^ r
  have hDw_pos : 0 < D_w := by
    have : (0 : ℝ) < (g.t : ℝ) := Nat.cast_pos.mpr hgt_pos
    positivity
  have hrat_ge : (2 : ℝ) ≤ (g.M : ℝ) * X / D_w := by
    rw [le_div_iff₀ hDw_pos]; linarith only [hword_den_le]
  have hq_pos : 0 < q := Nat.floor_pos.mpr (by linarith only [hrat_ge])
  have hq_lower : (g.M : ℝ) * X / 2 ≤ D_w * (q : ℝ) := by
    have hfl : (g.M : ℝ) * X / D_w - 1 < (q : ℝ) := Nat.sub_one_lt_floor _
    have hq_half : (g.M : ℝ) * X / D_w / 2 ≤ (q : ℝ) := by linarith only [hfl, hrat_ge]
    have := mul_le_mul_of_nonneg_left hq_half hDw_pos.le
    rw [show D_w * ((g.M : ℝ) * X / D_w / 2) = (g.M : ℝ) * X / 2 by field_simp] at this
    exact this
  have hq_upper : D_w * (q : ℝ) ≤ (g.M : ℝ) * X := by
    have hfl : (q : ℝ) ≤ (g.M : ℝ) * X / D_w := Nat.floor_le (by positivity)
    exact (le_div_iff₀' hDw_pos).mp hfl
  refine ⟨⟨g, X, v, ℓ, r, d0, q, hgb, hℓ_def, hℓ_ge, hℓ_sq, hgt_pos, hX_def, hv_def,
    rfl, rfl, rfl, hX_pos, hv_pos, ha_ge_half, ha_ge_frac, ha_le_M, ha_large, hr_mul_le,
    hd0_mul_le, hd0_ge_hit, hq_pos, hq_lower, hq_upper⟩, hX_X0, hX_16, ?_, ?_, ?_⟩
  · -- Tail bound: `2 * b * exp(-(k0 * X * p0) / 8) ≤ 1 / 2`
    have hkp : 0 < k0 * p0 := mul_pos hk0 hp0
    have hexp_ge : 4 * (b : ℝ) ≤ k0 * X * p0 / 8 := by
      have h1 := (div_le_iff₀ hkp).mp (by linarith only [hX_tail_req] : 32 * (b : ℝ) / (k0 * p0) ≤ X)
      have h2 : X * (k0 * p0) = k0 * X * p0 := by ring
      linarith only [h1, h2]
    have h1 : Real.exp (-(k0 * X * p0) / 8) ≤ 1 / (4 * (b : ℝ)) := by
      rw [neg_div, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith only [hexp_ge, Real.add_one_le_exp (k0 * X * p0 / 8)])
    calc 2 * (b : ℝ) * Real.exp (-(k0 * X * p0) / 8)
        ≤ 2 * (b : ℝ) * (1 / (4 * (b : ℝ))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 2 := by field_simp; norm_num
  · -- Marked blocks bound
    have hξ1 : ξ ≤ p0 * k0 / (64 * (ℓ : ℝ) ^ 3) := min_le_left _ _
    have hpk : 0 < p0 * k0 := mul_pos hp0 hk0
    have h1 : 4 * ξ / (p0 * k0) ≤ 1 / (16 * (ℓ : ℝ) ^ 3) := by
      rw [div_le_iff₀ hpk]
      have heq : p0 * k0 / (64 * (ℓ : ℝ) ^ 3) = (1 / (16 * (ℓ : ℝ) ^ 3)) * (p0 * k0) / 4 := by ring
      linarith only [hξ1, heq]
    calc 4 * ξ * (g.M : ℝ) / (p0 * k0)
        = (4 * ξ / (p0 * k0)) * (g.M : ℝ) := by ring
      _ ≤ (1 / (16 * (ℓ : ℝ) ^ 3)) * (g.M : ℝ) := mul_le_mul_of_nonneg_right h1 hM_pos.le
      _ ≤ (g.numBlocks : ℝ) / (8 * (ℓ : ℝ) ^ 3) := by
          have hpos : (0 : ℝ) < 8 * (ℓ : ℝ) ^ 3 := by positivity
          rw [show (1 / (16 * (ℓ : ℝ) ^ 3)) * (g.M : ℝ) = ((g.M : ℝ) / 2) / (8 * (ℓ : ℝ) ^ 3) by ring]
          exact div_le_div_of_nonneg_right ha_ge_half hpos.le
  · -- Union bound
    intro V hV
    have hv36_pos : 0 < v ^ 36 := pow_pos hv_pos 36
    have hv36_le : v ^ 36 ≤ Real.exp (36 * z) := by
      calc v ^ 36 ≤ (Real.exp z) ^ 36 := pow_le_pow_left₀ hv_pos.le hv_le 36
        _ = Real.exp (36 * z) := by rw [← Real.exp_nat_mul]; norm_num
    have hz_kt : 37 + K_t ≤ z := hZ0_kt.trans hz_ge
    have hkt_nn : 0 ≤ K_t := by positivity
    have ht_div_v : K_t * v ^ 36 ≤ (g.t : ℝ) := by
      have hdiff : K_t ≤ z ^ 2 - 36 * z := by nlinarith only [hz_kt, hz_100]
      have h1 : K_t * Real.exp (36 * z) ≤ Real.exp (z ^ 2) := by
        calc K_t * Real.exp (36 * z)
            ≤ Real.exp (z ^ 2 - 36 * z) * Real.exp (36 * z) :=
              mul_le_mul_of_nonneg_right
                (by linarith only [hdiff, Real.add_one_le_exp (z ^ 2 - 36 * z)])
                (Real.exp_pos _).le
          _ = Real.exp (z ^ 2) := by rw [← Real.exp_add]; ring_nf
      exact (mul_le_mul_of_nonneg_left hv36_le hkt_nn).trans (h1.trans ht_ge)
    have ht_le_X : (g.t : ℝ) ≤ X := by
      have hz2 := exists_exp_dominates_sq z (by linarith only [hz_100])
      have hlogt : z ^ 2 + 1 ≤ Real.log X := by linarith only [hz2, hexp_z_ge, hlogX_ge_z]
      calc (g.t : ℝ) ≤ 2 * Real.exp (z ^ 2) := ht_le
        _ ≤ Real.exp 1 * Real.exp (z ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_gt_d9]) (Real.exp_pos _).le
        _ = Real.exp (z ^ 2 + 1) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr hlogt
        _ = X := Real.exp_log hX_pos
    have hhalf_hit : 2 * Real.exp (-η * X / v ^ 36) ≤ Real.exp (-η * X / (2 * v ^ 36)) := by
      have h1 : (2 : ℝ) ≤ Real.exp (η * X / (2 * v ^ 36)) := by
        have h4 : 4 / η ≤ K_t := by
          have hnn : 0 ≤ (2 * (b : ℝ) + 1) * (64 * (ℓ : ℝ) ^ 3) / η := by positivity
          change 4 / η ≤ (2 * (b : ℝ) + 1) * (64 * (ℓ : ℝ) ^ 3) / η + 4 / η + 16
          linarith only [hnn]
        have hηkt : 4 ≤ η * K_t := (div_le_iff₀' hη).mp h4
        have h4v : 4 * v ^ 36 ≤ η * X := by
          have ha := mul_le_mul_of_nonneg_right hηkt hv36_pos.le
          have hb' := mul_le_mul_of_nonneg_left (ht_div_v.trans ht_le_X) hη.le
          linarith only [ha, hb']
        have hηx : 2 ≤ η * X / (2 * v ^ 36) := (le_div_iff₀ (by positivity)).mpr (by linarith only [h4v])
        linarith only [hηx, Real.add_one_le_exp (η * X / (2 * v ^ 36))]
      calc 2 * Real.exp (-η * X / v ^ 36)
          ≤ Real.exp (η * X / (2 * v ^ 36)) * Real.exp (-η * X / v ^ 36) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-η * X / (2 * v ^ 36)) := by
            rw [← Real.exp_add]; congr 1; field_simp; ring
    set r_hit : ℕ := ⌈(g.t : ℝ) * (g.numBlocks : ℝ) / (16 * (ℓ : ℝ) ^ 3)⌉₊
    have hV_le2 : (V : ℝ) + (g.t : ℝ) * (g.numBlocks : ℝ) ≤ (2 * (b : ℝ) + 1) * (g.M : ℝ) * X := by
      have h66 : 66 / (b : ℝ) ^ 2 ≤ 1 :=
        (div_le_one (by positivity)).mpr (by nlinarith only [hb_ge1000])
      have hV1 : (V : ℝ) ≤ 2 * (b : ℝ) * (g.M : ℝ) * X := by
        have hnn : 0 ≤ (b : ℝ) * (g.M : ℝ) * X := by positivity
        nlinarith only [hV, h66, hnn]
      have ha_R : (g.numBlocks : ℝ) ≤ (g.M : ℝ) := Nat.cast_le.mpr ha_le_M
      have hta : (g.t : ℝ) * (g.numBlocks : ℝ) ≤ (g.M : ℝ) * X :=
        (mul_le_mul ht_le_X ha_R (Nat.cast_nonneg _) hX_pos.le).trans_eq (mul_comm _ _)
      linarith only [hV1, hta]
    have hlog2_lt1 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    have hlhs_exp : (2 : ℝ) ^ (V + g.t * g.numBlocks) ≤
        Real.exp ((2 * (b : ℝ) + 1) * (g.M : ℝ) * X * Real.log 2) := by
      have hlhs : (2 : ℝ) ^ (V + g.t * g.numBlocks) =
          Real.exp (((V + g.t * g.numBlocks : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [hlhs]
      apply Real.exp_le_exp.mpr
      push_cast
      exact mul_le_mul_of_nonneg_right hV_le2 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    have hrhs_exp : (2 * Real.exp (-η * X / v ^ 36)) ^ r_hit ≤
        Real.exp (-(η * X / (2 * v ^ 36)) * ((g.t : ℝ) * (g.numBlocks : ℝ) / (16 * (ℓ : ℝ) ^ 3))) := by
      calc (2 * Real.exp (-η * X / v ^ 36)) ^ r_hit
          ≤ (Real.exp (-η * X / (2 * v ^ 36))) ^ r_hit :=
            pow_le_pow_left₀ (by positivity) hhalf_hit r_hit
        _ = Real.exp (-(η * X / (2 * v ^ 36)) * (r_hit : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(η * X / (2 * v ^ 36)) *
              ((g.t : ℝ) * (g.numBlocks : ℝ) / (16 * (ℓ : ℝ) ^ 3))) :=
            exp_neg_mul_ceil_le (by positivity) _
    calc (2 : ℝ) ^ (V + g.t * g.numBlocks) * (2 * Real.exp (-η * X / v ^ 36)) ^ r_hit
        ≤ Real.exp ((2 * (b : ℝ) + 1) * (g.M : ℝ) * X * Real.log 2) *
          Real.exp (-(η * X / (2 * v ^ 36)) *
            ((g.t : ℝ) * (g.numBlocks : ℝ) / (16 * (ℓ : ℝ) ^ 3))) :=
          mul_le_mul hlhs_exp hrhs_exp (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((2 * (b : ℝ) + 1) * (g.M : ℝ) * X * Real.log 2 -
            (η * X / (2 * v ^ 36)) *
              ((g.t : ℝ) * (g.numBlocks : ℝ) / (16 * (ℓ : ℝ) ^ 3))) := by
          rw [← Real.exp_add]; ring_nf
      _ < Real.exp 0 := by
          apply Real.exp_lt_exp.mpr
          have hkt_main : (2 * (b : ℝ) + 1) * (64 * (ℓ : ℝ) ^ 3) ≤ η * K_t := by
            have hnn : 0 ≤ 4 / η := by positivity
            have hle : (2 * (b : ℝ) + 1) * (64 * (ℓ : ℝ) ^ 3) / η ≤ K_t := by
              change _ ≤ (2 * (b : ℝ) + 1) * (64 * (ℓ : ℝ) ^ 3) / η + 4 / η + 16
              linarith only [hnn]
            exact (div_le_iff₀' hη).mp hle
          have ht_nn : (0 : ℝ) ≤ (g.t : ℝ) := Nat.cast_nonneg _
          have hta_ge : (g.t : ℝ) * (g.M : ℝ) / 2 ≤ (g.t : ℝ) * (g.numBlocks : ℝ) :=
            (mul_le_mul_of_nonneg_left ha_ge_half ht_nn).trans_eq' (by ring)
          have hden_pos : 0 < 2 * v ^ 36 * (16 * (ℓ : ℝ) ^ 3) := by positivity
          have hterm : (2 * (b : ℝ) + 1) * (g.M : ℝ) * X ≤
              (η * X / (2 * v ^ 36)) * ((g.t : ℝ) * (g.numBlocks : ℝ) / (16 * (ℓ : ℝ) ^ 3)) := by
            rw [div_mul_div_comm, le_div_iff₀ hden_pos]
            have h1 : (2 * (b : ℝ) + 1) * (64 * (ℓ : ℝ) ^ 3) * v ^ 36 ≤ η * (g.t : ℝ) := by
              have h1a := mul_le_mul_of_nonneg_right hkt_main hv36_pos.le
              have h1b := mul_le_mul_of_nonneg_left ht_div_v hη.le
              linarith only [h1a, h1b, mul_assoc η K_t (v ^ 36)]
            have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos (div_pos hM_pos (by norm_num : (0 : ℝ) < 2)) hX_pos).le
            have h3 := mul_le_mul_of_nonneg_left hta_ge (mul_pos hη hX_pos).le
            have heqL : (2 * (b : ℝ) + 1) * (g.M : ℝ) * X * (2 * v ^ 36 * (16 * (ℓ : ℝ) ^ 3)) =
                (2 * (b : ℝ) + 1) * (64 * (ℓ : ℝ) ^ 3) * v ^ 36 * ((g.M : ℝ) / 2 * X) := by ring
            have heqR : η * (g.t : ℝ) * ((g.M : ℝ) / 2 * X) =
                η * X * ((g.t : ℝ) * (g.M : ℝ) / 2) := by ring
            linarith only [h2, h3, heqL, heqR]
          have hpos_mx : 0 < (2 * (b : ℝ) + 1) * (g.M : ℝ) * X := by positivity
          nlinarith only [hlog2_lt1, hterm, hpos_mx]
      _ = 1 := Real.exp_zero

/-- **O01 (Combined outer grid witness parameterized by an `I04`-style inner pin input):**
    Produces, for every sufficiently large `b`, a constant `ξ > 0` (depending only on `b, k0, p0`)
    with `ξ ≤ 1 / (8 * b^2 * ℓ)` and, for all sufficiently large `n`, an outer scale `sc`,
    a valid local graph `H` (from `F_X`) with `LocalCoverBound H (16 * (b * lc) / b)` and
    a single choice of block permutations `π` defeating every small grid pin set. -/
theorem O01_outer_grid_of_I04
    (hI04 : ∀ᶠ b : ℕ in atTop,
      ∃ k0 p0 η : ℝ, 0 < k0 ∧ 0 < p0 ∧ p0 < 1 ∧ 0 < η ∧
        ∀ᶠ X : ℝ in atTop, ∃ (n A : ℕ) (F : LeafGuard b n),
          F.Valid ∧ F.leaves.card = A ∧
          (1 - 1 / (b : ℝ) ^ 10) * (b : ℝ) * X ≤ (A : ℝ) ∧
          (A : ℝ) ≤ (b : ℝ) * X ∧
          (∀ j, (F.leafColor j).card * b = A ∧
            k0 * X ≤ ((F.leafColor j).card : ℝ) ∧
            k0 * X ≤ ((F.guardColor j).card : ℝ) ∧
            ((F.guardColor j).card : ℝ) ≤ 66 * X / (b : ℝ) ^ 4) ∧
          F.CoverBound (16 * (A : ℝ) / (b : ℝ)) ∧
          hitWeight F.graph p0 ≤ Real.exp (-η * X / (Real.log (Real.log X)) ^ 36)) :
    ∀ᶠ b : ℕ in atTop,
      1000 ≤ b ∧
      ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 / (8 * (b : ℝ) ^ 2 * (Nat.sqrt b : ℝ)) ∧
        ∀ᶠ n : ℕ in atTop,
          ∃ (sc : OuterScale b n) (lc : ℕ) (gc : Fin sc.g.b → ℕ)
            (H : SimpleGraph (LocalVertex sc.g.b lc gc))
            (π : Fin sc.g.t → sc.g.Pt → BlockPerm sc.g.b lc gc),
            ValidLocalGraph H ∧
            (1 - 1 / (b : ℝ) ^ 10) * (b : ℝ) * sc.X ≤ ((b * lc : ℕ) : ℝ) ∧
            ((b * lc : ℕ) : ℝ) ≤ (b : ℝ) * sc.X ∧
            (∀ c, (gc c : ℝ) ≤ 66 * sc.X / (b : ℝ) ^ 4) ∧
            LocalCoverBound H (16 * (lc : ℝ)) ∧
            (Fintype.card (sc.g.GridVertex lc gc) : ℝ) ≤
              (1 + 66 / (b : ℝ) ^ 2) * (b : ℝ) * (sc.g.M : ℝ) * sc.X ∧
            (∀ T : Finset (sc.g.GridVertex lc gc), (T.card : ℝ) ≤ ξ * (sc.g.M : ℝ) * sc.X →
              (sc.g.t : ℝ) / 2 ≤
                ((Finset.univ.filter fun p : Fin sc.g.t =>
                  (((sc.g.blocks p).filter fun x => gridBlockHit H p x (π p x) T).card : ℝ) ≤
                    (sc.g.numBlocks : ℝ) / (4 * (sc.ℓ : ℝ) ^ 3)).card : ℝ)) := by
  filter_upwards [hI04, O01_asymptotics] with b hIb ⟨hb, hAs⟩
  obtain ⟨k0, p0, η, hk0, hp0, hp1, hη, hFX⟩ := hIb
  rw [Filter.eventually_atTop] at hFX
  obtain ⟨X0, hX0⟩ := hFX
  obtain ⟨hξ_pos, hEv⟩ := hAs k0 p0 η X0 hk0 hp0 hp1 hη
  refine ⟨hb, _, hξ_pos, min_le_right _ _, ?_⟩
  filter_upwards [hEv] with n ⟨sc, hXX0, _, htail_sc, hmark_sc, hunion_sc⟩
  obtain ⟨m, A, F, hFV, hFA, hAlo, hAhi, hFcl, hFcov, hFhit⟩ := hX0 sc.X hXX0
  have hb_pos : 0 < b := by omega
  have hb_posR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  let lc : ℕ := (F.leafColor ⟨0, hb_pos⟩).card
  have hlc_eq : ∀ j : Fin b, (F.leafColor j).card = lc := by
    intro j
    have h1 := (hFcl j).1
    have h2 := (hFcl ⟨0, hb_pos⟩).1
    exact Nat.eq_of_mul_eq_mul_right hb_pos (h1.trans h2.symm)
  have hA_eq : b * lc = A := by
    rw [mul_comm]; exact (hFcl ⟨0, hb_pos⟩).1
  let gc0 : Fin b → ℕ := fun j => (F.guardColor j).card
  have hcov_r : 16 * (A : ℝ) / (b : ℝ) = 16 * (lc : ℝ) := by
    rw [← hA_eq]; push_cast; field_simp
  rw [hcov_r] at hFcov
  obtain ⟨H0, hH0V, hH0cov, hH0bern⟩ := leafGuard_to_local F hFV hlc_eq (fun _ => rfl) hFcov
  -- Transport across `sc.hb_eq : sc.g.b = b`
  have htransport :
      ∀ {b' : ℕ} (heq : b' = b),
        ∃ (gc : Fin b' → ℕ) (H : SimpleGraph (LocalVertex b' lc gc)),
          ValidLocalGraph H ∧
          LocalCoverBound H (16 * (lc : ℝ)) ∧
          (∀ p, bernoulliProbability p (Hits H) = hitWeight F.graph p) ∧
          (∀ c, k0 * sc.X ≤ (gc c : ℝ) ∧ (gc c : ℝ) ≤ 66 * sc.X / (b : ℝ) ^ 4) := by
    rintro _ rfl
    exact ⟨gc0, H0, hH0V, hH0cov, hH0bern, fun j => ⟨(hFcl j).2.2.1, (hFcl j).2.2.2⟩⟩
  obtain ⟨gc, H, hHV, hHcov, hHbern, hgc_bds⟩ := htransport sc.hb_eq
  have hlc_ge : k0 * sc.X ≤ (lc : ℝ) := (hFcl ⟨0, hb_pos⟩).2.1
  have hgc_ge : ∀ c, k0 * sc.X ≤ (gc c : ℝ) := fun c => (hgc_bds c).1
  have hgc_le : ∀ c, (gc c : ℝ) ≤ 66 * sc.X / (b : ℝ) ^ 4 := fun c => (hgc_bds c).2
  have hV_card : (Fintype.card (sc.g.GridVertex lc gc) : ℝ) ≤
      (1 + 66 / (b : ℝ) ^ 2) * (b : ℝ) * (sc.g.M : ℝ) * sc.X := by
    rw [sc.g.card_gridVertex, sc.g.hL]
    have hgbR : (sc.g.b : ℝ) = (b : ℝ) := by exact_mod_cast sc.hb_eq
    push_cast
    rw [hgbR]
    have hsum_gc : ∑ c : Fin sc.g.b, (gc c : ℝ) ≤ (b : ℝ) * (66 * sc.X / (b : ℝ) ^ 4) := by
      calc ∑ c : Fin sc.g.b, (gc c : ℝ)
          ≤ ∑ _c : Fin sc.g.b, (66 * sc.X / (b : ℝ) ^ 4) := Finset.sum_le_sum fun c _ => hgc_le c
        _ = (sc.g.b : ℝ) * (66 * sc.X / (b : ℝ) ^ 4) := by simp
        _ = (b : ℝ) * (66 * sc.X / (b : ℝ) ^ 4) := by rw [sc.hb_eq]
    have hblc : (b : ℝ) * (lc : ℝ) ≤ (b : ℝ) * sc.X := by
      have : ((b * lc : ℕ) : ℝ) = (A : ℝ) := by exact_mod_cast hA_eq
      push_cast at this; linarith
    have hguard_term : (b : ℝ) ^ 2 * ∑ c : Fin sc.g.b, (gc c : ℝ) ≤
        (66 / (b : ℝ) ^ 2) * (b : ℝ) * sc.X := by
      calc (b : ℝ) ^ 2 * ∑ c : Fin sc.g.b, (gc c : ℝ)
          ≤ (b : ℝ) ^ 2 * ((b : ℝ) * (66 * sc.X / (b : ℝ) ^ 4)) :=
            mul_le_mul_of_nonneg_left hsum_gc (by positivity)
        _ = (66 / (b : ℝ) ^ 2) * (b : ℝ) * sc.X := by field_simp
    have hM_nn : (0 : ℝ) ≤ (sc.g.M : ℝ) := Nat.cast_nonneg _
    nlinarith
  have htail' : ∑ _c : Fin sc.g.b, Real.exp (-((lc : ℝ) * p0) / 8) +
      ∑ c : Fin sc.g.b, Real.exp (-((gc c : ℝ) * p0) / 8) ≤ 1 / 2 := by
    have h1 : ∑ _c : Fin sc.g.b, Real.exp (-((lc : ℝ) * p0) / 8) ≤
        (b : ℝ) * Real.exp (-(k0 * sc.X * p0) / 8) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sc.hb_eq]
      apply mul_le_mul_of_nonneg_left _ hb_posR.le
      apply Real.exp_le_exp.mpr; nlinarith
    have h2 : ∑ c : Fin sc.g.b, Real.exp (-((gc c : ℝ) * p0) / 8) ≤
        (b : ℝ) * Real.exp (-(k0 * sc.X * p0) / 8) := by
      calc ∑ c : Fin sc.g.b, Real.exp (-((gc c : ℝ) * p0) / 8)
          ≤ ∑ _c : Fin sc.g.b, Real.exp (-(k0 * sc.X * p0) / 8) :=
            Finset.sum_le_sum fun c _ => Real.exp_le_exp.mpr (by have := hgc_ge c; nlinarith)
        _ = (b : ℝ) * Real.exp (-(k0 * sc.X * p0) / 8) := by simp [sc.hb_eq]
    linarith
  have hqhit : 2 * bernoulliProbability p0 (Hits H) ≤
      2 * Real.exp (-η * sc.X / sc.v ^ 36) := by
    rw [hHbern p0, sc.hv_eq]; linarith
  obtain ⟨π, hπ⟩ := O01_exists_good_perms sc.g H hk0 hp0 hp1.le (by positivity) sc.hX_pos
    hlc_ge hgc_ge hqhit htail' sc.ℓ (by have := sc.hℓ_ge; omega)
    (by rw [sc.hℓ_eq]; exact hmark_sc)
    (by rw [sc.hℓ_eq]; exact hunion_sc (Fintype.card (sc.g.GridVertex lc gc)) hV_card)
  refine ⟨sc, lc, gc, H, π, hHV, ?_, ?_, hgc_le, hHcov, hV_card, hπ⟩
  · rwa [hA_eq]
  · rwa [hA_eq]

end

end JSP496
