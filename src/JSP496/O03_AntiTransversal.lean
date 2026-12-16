module

public import JSP496.O02_WordGraph

@[expose] public section

/- O03: Cyclic-shift word tuples and anti-transversal (pin avoidance) lemma
   (`LINEAR-TRANSVERSALS.md` §Avoiding every small set of pins). -/

namespace JSP496

open scoped BigOperators

attribute [local instance] Classical.propDecidable

noncomputable section

/-- A block `(p, x)` is hit by outer pin set `P` if every `MIS` of the local graph `H`
    embedded via `π p x` meets `P`. -/
def blockHit {g : GridParams} {lc : ℕ} {gc : Fin g.b → ℕ} {r ℓ q : ℕ}
    (H : SimpleGraph (GridParams.LocalVertex g.b lc gc))
    (π : Fin g.t → g.Pt → GridParams.BlockPerm g.b lc gc)
    (P : Finset (OuterVertex g lc gc r ℓ q)) (p : Fin g.t) (x : g.Pt) : Prop :=
  ∀ M : Finset (GridParams.LocalVertex g.b lc gc), MIS H M →
    ∃ w ∈ M, (Sum.inl (g.blockEmbed p x (π p x) w) : OuterVertex g lc gc r ℓ q) ∈ P

/-- Helper: finite-set pigeonhole across pairwise disjoint subsets. -/
private theorem exists_disjoint_of_card_lt {α ι : Type*} [Fintype ι] [DecidableEq α]
    (P : Finset α) (F : ι → Finset α)
    (hdisj : ∀ a b, a ≠ b → Disjoint (F a) (F b))
    (hlt : P.card < Fintype.card ι) :
    ∃ a : ι, Disjoint (F a) P := by
  by_contra hall
  push Not at hall
  have hpick : ∀ a : ι, ∃ x, x ∈ F a ∧ x ∈ P := fun a => Finset.not_disjoint_iff.mp (hall a)
  choose f hf using hpick
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj a b hne) (hf a).1 (hab ▸ (hf b).1)
  have hle : (Finset.univ.image f).card ≤ P.card :=
    Finset.card_le_card fun x hx => by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hf a).2
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at hle
  omega

/-- **O03 (Anti-transversal for outer graph):** If `P` has a set `GoodP` of placements each
    having at most `d0` coordinates containing a hit block, and `P.card < GoodP.card * ℓ^r * q`,
    then `outerGraph` admits a maximal independent set disjoint from `P`. -/
theorem O03_exists_avoiding_mis {g : GridParams} {lc : ℕ} {gc : Fin g.b → ℕ}
    {r ℓ q : ℕ} [NeZero ℓ]
    (H : SimpleGraph (GridParams.LocalVertex g.b lc gc))
    (π : Fin g.t → g.Pt → GridParams.BlockPerm g.b lc gc)
    (G_grid : SimpleGraph (g.GridVertex lc gc))
    (hsep : ∀ {p : Fin g.t} {x₁ x₂ : g.Pt}, g.isBlock p x₁ → g.isBlock p x₂ →
      ∀ w₁ w₂ : GridParams.LocalVertex g.b lc gc,
        G_grid.Adj (g.blockEmbed p x₁ (π p x₁) w₁) (g.blockEmbed p x₂ (π p x₂) w₂) ↔
          x₁ = x₂ ∧ H.Adj w₁ w₂)
    (grp : BlockGrouping g r ℓ) (d0 : ℕ)
    (P : Finset (OuterVertex g lc gc r ℓ q))
    (GoodP : Finset (Fin g.t))
    (hgood : ∀ p ∈ GoodP,
      (Finset.univ.filter fun i : Fin r =>
        ∃ α : ZMod ℓ, blockHit H π P p (grp.pt p i α)).card ≤ d0)
    (hlt : P.card < GoodP.card * ℓ ^ r * q) :
    ∃ S : Finset (OuterVertex g lc gc r ℓ q),
      MIS (outerGraph G_grid grp d0) S ∧ Disjoint S P := by
  have hb2 : 2 ≤ g.b := by have := g.hb; omega
  let bad (p : Fin g.t) : Finset (Fin r) :=
    Finset.univ.filter fun i : Fin r => ∃ α : ZMod ℓ, blockHit H π P p (grp.pt p i α)
  let tupleName (p : Fin g.t) (y : Word r ℓ) (k : Fin q) (j : ZMod ℓ) : WordName g.t r ℓ q :=
    ⟨p, j, shiftWord (bad p) y j, k⟩
  let tupleVerts (idx : {p : Fin g.t // p ∈ GoodP} × Word r ℓ × Fin q) :
      Finset (OuterVertex g lc gc r ℓ q) :=
    (Finset.univ : Finset (ZMod ℓ × Fin g.b)).image fun jc =>
      Sum.inr (tupleName idx.1.1 idx.2.1 idx.2.2 jc.1, jc.2)
  have hdisj : ∀ a b, a ≠ b → Disjoint (tupleVerts a) (tupleVerts b) := by
    rintro ⟨⟨p₁, _⟩, y₁, k₁⟩ ⟨⟨p₂, _⟩, y₂, k₂⟩ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨⟨j₁, c₁⟩, _, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨⟨j₂, c₂⟩, _, heq⟩ := Finset.mem_image.mp hv₂
    simp only [Sum.inr.injEq, Prod.mk.injEq, tupleName, WordName.mk.injEq] at heq
    rcases heq with ⟨⟨rfl, rfl, hw, rfl⟩, rfl⟩
    have hy : y₁ = y₂ := (O03_disjoint_tuples (bad p₂) j₂).1 hw.symm
    subst hy
    exact hne rfl
  have hcard_idx : Fintype.card ({p : Fin g.t // p ∈ GoodP} × Word r ℓ × Fin q) =
      GoodP.card * ℓ ^ r * q := by
    simp only [Fintype.card_prod, Fintype.card_coe, Word, Fintype.card_pi, ZMod.card,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  obtain ⟨⟨⟨p, hp⟩, y, k⟩, htuple_disj⟩ :=
    exists_disjoint_of_card_lt P tupleVerts hdisj (hcard_idx.symm ▸ hlt)
  let nm : ZMod ℓ → WordName g.t r ℓ q := tupleName p y k
  have hnm_notP : ∀ (j : ZMod ℓ) (c : Fin g.b),
      (Sum.inr (nm j, c) : OuterVertex g lc gc r ℓ q) ∉ P := fun j c =>
    Finset.disjoint_left.mp htuple_disj
      (Finset.mem_image.mpr ⟨(j, c), Finset.mem_univ _, rfl⟩)
  -- For each coordinate `i ∉ bad p` and label `α ≠ y i`, pick a local MIS avoiding `P`.
  let retainedPairs : Finset (Fin r × ZMod ℓ) :=
    Finset.univ.filter fun ia => ia.1 ∉ bad p ∧ ia.2 ≠ y ia.1
  have hloc_ex : ∀ ia : {ia : Fin r × ZMod ℓ // ia ∈ retainedPairs},
      ∃ M : Finset (GridParams.LocalVertex g.b lc gc), MIS H M ∧
        ∀ w ∈ M, (Sum.inl (g.blockEmbed p (grp.pt p ia.1.1 ia.1.2)
          (π p (grp.pt p ia.1.1 ia.1.2)) w) : OuterVertex g lc gc r ℓ q) ∉ P := by
    rintro ⟨⟨i, α⟩, hia⟩
    have hi : i ∉ bad p := (Finset.mem_filter.mp hia).2.1
    have hnh : ¬ blockHit H π P p (grp.pt p i α) :=
      fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, α, h⟩)
    unfold blockHit at hnh
    push Not at hnh
    exact hnh
  choose Mloc hMloc_mis hMloc_notP using hloc_ex
  let W_sel : Finset (OuterVertex g lc gc r ℓ q) := tupleVerts (⟨p, hp⟩, y, k)
  let blockVerts (ia : {ia : Fin r × ZMod ℓ // ia ∈ retainedPairs}) :
      Finset (OuterVertex g lc gc r ℓ q) :=
    (Mloc ia).image fun w =>
      Sum.inl (g.blockEmbed p (grp.pt p ia.1.1 ia.1.2) (π p (grp.pt p ia.1.1 ia.1.2)) w)
  let G_sel : Finset (OuterVertex g lc gc r ℓ q) := Finset.univ.biUnion blockVerts
  refine ⟨W_sel ∪ G_sel, ⟨?_, ?_⟩, ?_⟩
  · -- Independence
    have hW_ind : ∀ u ∈ W_sel, ∀ v ∈ W_sel, ¬ (outerGraph G_grid grp d0).Adj u v := by
      intro u hu v hv hadj
      obtain ⟨⟨j₁, c₁⟩, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨⟨j₂, c₂⟩, _, rfl⟩ := Finset.mem_image.mp hv
      rcases hadj with ⟨_, hne, hnot⟩
      by_cases hjj : j₁ = j₂
      · subst hjj; exact hne rfl
      · apply hnot
        refine ⟨rfl, hjj, ?_⟩
        exact (Finset.card_le_card (O03_shift_support (bad p) y j₁ j₂)).trans (hgood p hp)
    have hG_ind : ∀ u ∈ G_sel, ∀ v ∈ G_sel, ¬ (outerGraph G_grid grp d0).Adj u v := by
      intro u hu v hv hadj
      obtain ⟨ia₁, _, hu₁⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨ia₂, _, hv₂⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hv₂
      obtain ⟨hpt, hHadj⟩ := (hsep (grp.isBlock p ia₁.1.1 ia₁.1.2)
        (grp.isBlock p ia₂.1.1 ia₂.1.2) w₁ w₂).mp hadj
      have ⟨ei, eα⟩ := grp.inj p ia₁.1.1 ia₁.1.2 ia₂.1.1 ia₂.1.2 hpt
      have eia : ia₁ = ia₂ := Subtype.ext (Prod.ext ei eα)
      subst eia
      exact (hMloc_mis ia₁).1 w₁ hw₁ w₂ hw₂ hHadj
    have hWG_ind : ∀ u ∈ W_sel, ∀ v ∈ G_sel, ¬ (outerGraph G_grid grp d0).Adj u v := by
      intro u hu v hv hadj
      obtain ⟨⟨j, c⟩, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨ia, _, hv'⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv'
      have hia := (Finset.mem_filter.mp ia.2).2
      have hret : retains grp p (shiftWord (bad p) y j)
          (g.blockEmbed p (grp.pt p ia.1.1 ia.1.2) (π p (grp.pt p ia.1.1 ia.1.2)) w) := by
        refine ⟨ia.1.1, ia.1.2, ?_,
          g.blockEmbed_inBlock (grp.isBlock p ia.1.1 ia.1.2) _ w⟩
        simpa [shiftWord, hia.1] using hia.2
      cases hbe : g.blockEmbed p (grp.pt p ia.1.1 ia.1.2) (π p (grp.pt p ia.1.1 ia.1.2)) w with
      | leaf x cv idx =>
        rw [hbe] at hret
        exact (by simpa [outerGraph, hbe, gridWordAdj, tupleName] using hadj :
          cv = c ∧ ¬ retains grp p (shiftWord (bad p) y j) (.leaf x cv idx)).2 hret
      | guard cv yv kv idx =>
        rw [hbe] at hret
        exact (by simpa [outerGraph, hbe, gridWordAdj, tupleName] using hadj :
          cv ≠ c ∧ ¬ retains grp p (shiftWord (bad p) y j) (.guard cv yv kv idx)).2 hret
    intro u hu v hv hadj
    rcases Finset.mem_union.mp hu with huW | huG <;>
      rcases Finset.mem_union.mp hv with hvW | hvG
    · exact hW_ind u huW v hvW hadj
    · exact hWG_ind u huW v hvG hadj
    · exact hWG_ind v hvW u huG hadj.symm
    · exact hG_ind u huG v hvG hadj
  · -- Maximality
    intro u hu
    rcases u with v | ⟨nm', c'⟩
    · by_cases hret : ∃ (i : Fin r) (α : ZMod ℓ),
          i ∉ bad p ∧ α ≠ y i ∧ g.inBlock p (grp.pt p i α) v
      · obtain ⟨i, α, hi, hα, hin⟩ := hret
        let ia : {ia : Fin r × ZMod ℓ // ia ∈ retainedPairs} :=
          ⟨(i, α), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hα⟩⟩
        obtain ⟨w, hw_eq⟩ := g.exists_preimage_inBlock (π p (grp.pt p i α)) hin
        have hw_notM : w ∉ Mloc ia := fun hwM => hu <| Finset.mem_union_right _ <|
          Finset.mem_biUnion.mpr ⟨ia, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨w, hwM, hw_eq ▸ rfl⟩⟩
        obtain ⟨w', hw'M, hHadj⟩ := (hMloc_mis ia).2 w hw_notM
        refine ⟨Sum.inl (g.blockEmbed p (grp.pt p i α) (π p (grp.pt p i α)) w'),
          Finset.mem_union_right _ <| Finset.mem_biUnion.mpr ⟨ia, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨w', hw'M, rfl⟩⟩, ?_⟩
        rw [← hw_eq]
        exact (hsep (grp.isBlock p i α) (grp.isBlock p i α) w' w).mpr ⟨rfl, hHadj⟩
      · have hrej : ∃ j : ZMod ℓ, ¬ retains grp p (shiftWord (bad p) y j) v := by
          by_cases hbad_v : ∃ (i : Fin r) (α : ZMod ℓ), i ∈ bad p ∧ g.inBlock p (grp.pt p i α) v
          · obtain ⟨i, α, hi, hin⟩ := hbad_v
            obtain ⟨j, hj⟩ := (O03_every_label_on_mask (bad p) y i hi).2 α
            refine ⟨j, ?_⟩
            rintro ⟨i', α', hne, hin'⟩
            have hpt := g.inBlock_unique hin hin'
            obtain ⟨rfl, rfl⟩ := grp.inj p i α i' α' hpt
            exact hne hj.symm
          · refine ⟨0, ?_⟩
            rintro ⟨i, α, hne, hin⟩
            have hi : i ∉ bad p := fun hib => hbad_v ⟨i, α, hib, hin⟩
            have hα : α ≠ y i := by simpa [shiftWord, hi] using hne
            exact hret ⟨i, α, hi, hα, hin⟩
        obtain ⟨j, hj⟩ := hrej
        cases v with
        | leaf x cv idx =>
          exact ⟨Sum.inr (nm j, cv),
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j, cv), Finset.mem_univ _, rfl⟩),
            rfl, hj⟩
        | guard cv yv kv idx =>
          obtain ⟨c, hc⟩ := exists_ne_color hb2 cv
          exact ⟨Sum.inr (nm j, c),
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j, c), Finset.mem_univ _, rfl⟩),
            hc.symm, hj⟩
    · obtain ⟨c, hc⟩ := exists_ne_color hb2 c'
      by_cases hpp : nm'.place = p
      · refine ⟨Sum.inr (nm nm'.side, c),
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(nm'.side, c), Finset.mem_univ _, rfl⟩),
          hc, ?_, ?_⟩
        · intro heq
          apply hu
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(nm'.side, c'), Finset.mem_univ _, ?_⟩)
          exact congrArg Sum.inr (Prod.ext heq rfl)
        · rintro ⟨_, hsne, _⟩
          exact hsne rfl
      · refine ⟨Sum.inr (nm 0, c),
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(0, c), Finset.mem_univ _, rfl⟩),
          hc, fun heq => hpp (congrArg WordName.place heq).symm,
          fun ⟨hpeq, _, _⟩ => hpp hpeq.symm⟩
  · -- Disjointness from `P`
    rw [Finset.disjoint_union_left]
    refine ⟨htuple_disj, Finset.disjoint_left.mpr ?_⟩
    intro v hv
    obtain ⟨ia, _, hv'⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨w, hwM, rfl⟩ := Finset.mem_image.mp hv'
    exact hMloc_notP ia w hwM

end

end JSP496
