module

public import JSP496.I01_InnerGraph

@[expose] public section

/- I02: Leaf coverage bound (`≤ 16 * m * M`) for any independent set of nonleaves in
   `innerGraph`, plus the deterministic pin-avoiding MIS assembly lemma used by I04
   (`PIN-PROBABILITY.md` §§Minimum size, Probability of hitting). -/

namespace JSP496

open scoped BigOperators
open GridParams (LocalVertex ValidLocalGraph BlockPerm)

attribute [local instance] Classical.propDecidable

noncomputable section

private theorem exists_ne_fin {n : ℕ} (hn : 2 ≤ n) (c : Fin n) : ∃ c' : Fin n, c' ≠ c := by
  by_cases h0 : c.val = 0
  · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
    have := congrArg Fin.val h; dsimp at this; omega
  · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
    have := congrArg Fin.val h; dsimp at this; omega

/-- Helper: cardinality of complement of `g.blocks p` in `g.Pt` is at most `4 * M / b`. -/
private theorem card_compl_blocks_le (g : GridParams) (p : Fin g.t) :
    ((Finset.univ \ g.blocks p).card : ℝ) ≤ 4 * (g.M : ℝ) / (g.b : ℝ) := by
  have hsub : g.blocks p ⊆ Finset.univ := Finset.subset_univ _
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, g.card_Pt]
  have hle : (g.blocks p).card ≤ g.M := by simpa [g.card_Pt] using Finset.card_le_univ (g.blocks p)
  rw [Nat.cast_sub hle]
  have hge := g.card_blocks_ge p
  linarith [show (1 - 4 / (g.b : ℝ)) * (g.M : ℝ) = (g.M : ℝ) - 4 * (g.M : ℝ) / (g.b : ℝ) by ring]

/-- **I02 (Inner leaf coverage bound):** Every independent set `I` of nonleaves in `innerGraph`
    dominates at most `16 * m * M` leaves (equivalently `16 * A / b` where `A = b * m * M`). -/
theorem I02_inner_cover_bound {g : GridParams} {m gsz w : ℕ}
    {F : SimpleGraph (LocalVertex g.b m (fun _ => gsz))} (hF : ValidLocalGraph F)
    (hFcov : LocalCoverBound F (2 * (m : ℝ)))
    (π : Fin g.t → g.Pt → BlockPerm g.b m (fun _ => gsz))
    (idx : BlockIndex g) (Hidx : SimpleGraph (Fin g.numBlocks))
    (P : Finset (Fin g.numBlocks))
    (hPcard : (1 - 2 / (g.b : ℝ)) * (g.numBlocks : ℝ) ≤ (P.card : ℝ))
    (hPclique : ∀ v ∈ P, ∀ x y, x ≠ y → Hidx.Adj v x → Hidx.Adj v y → Hidx.Adj x y)
    (hPcov : ∀ J : Finset (Fin g.numBlocks), Indep Hidx J →
      ((P.filter fun v => ∃ u ∈ J, Hidx.Adj u v).card : ℝ) ≤
        2 * (g.numBlocks : ℝ) / (g.b : ℝ))
    (I : Finset (InnerVertex g m gsz w)) (hI : Indep (innerGraph F π idx Hidx) I)
    (hInl : ∀ u ∈ I, ¬ u.isLeaf) :
    ((Finset.univ.filter fun u : InnerVertex g m gsz w =>
        u.isLeaf ∧ ∃ v ∈ I, (innerGraph F π idx Hidx).Adj v u).card : ℝ) ≤
      16 * (m : ℝ) * (g.M : ℝ) := by
  have hb4 : 4 ≤ g.b := g.hb
  have hb_pos : (0 : ℝ) < (g.b : ℝ) := by exact_mod_cast (by omega : 0 < g.b)
  have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  let G : SimpleGraph (InnerVertex g m gsz w) := innerGraph (w := w) F π idx Hidx
  -- Split `I` into grid guards, selectors, and private names.
  let I_grid : Finset (g.GridVertex m (fun _ => gsz)) :=
    Finset.univ.filter fun v => Sum.inl v ∈ I
  have hIg_ind : Indep (g.fullGraph F π) I_grid := fun u hu v hv huv =>
    hI _ (Finset.mem_filter.mp hu).2 _ (Finset.mem_filter.mp hv).2 huv
  have hIg_nl : ∀ v ∈ I_grid, ¬ v.isLeaf := fun v hv hl => by
    cases v with
    | leaf _ _ _ => exact hInl _ (Finset.mem_filter.mp hv).2 trivial
    | guard _ _ _ _ => exact hl
  let I_sel : Finset ((Fin g.t × Fin g.numBlocks × Fin w) × Fin g.b) :=
    Finset.univ.filter fun z => Sum.inr (.sel z.1.1 z.1.2.1 z.1.2.2, z.2) ∈ I
  let I_priv : Finset ((Fin g.t × Fin g.numBlocks × Fin w) × Fin g.b) :=
    Finset.univ.filter fun z => Sum.inr (.priv z.1.1 z.1.2.1 z.1.2.2, z.2) ∈ I
  -- 1. Selectors: build `badSel` with `|badSel| ≤ 4 * M / b`.
  have hsel' : ∃ badSel : Finset g.Pt,
      (badSel.card : ℝ) ≤ 4 * (g.M : ℝ) / (g.b : ℝ) ∧
      ∀ x : g.Pt, x ∉ badSel → ∃ c : Fin g.b,
        ∀ z ∈ I_sel, ¬ g.isBlock z.1.1 x → z.2 = c := by
    by_cases hms : ∃ z₁ z₂, z₁ ∈ I_sel ∧ z₂ ∈ I_sel ∧ z₁.2 ≠ z₂.2
    · obtain ⟨nm₀, hnm₀⟩ := G04_color_lock Prod.fst Prod.snd (fun z => z ∈ I_sel)
        (fun a b ha hb hc => by
          by_contra hne
          exact hI _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2 ⟨hc, hne⟩)
        hms
      refine ⟨Finset.univ \ g.blocks nm₀.1, card_compl_blocks_le g nm₀.1, fun x hx => ?_⟩
      have hblk : g.isBlock nm₀.1 x := by
        by_contra hnb
        exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => hnb (Finset.mem_filter.mp hm).2⟩)
      refine ⟨⟨0, by omega⟩, fun z hz hnb => ?_⟩
      have hp : z.1.1 = nm₀.1 := congrArg Prod.fst (hnm₀ z hz)
      exact (hnb (hp.symm ▸ hblk)).elim
    · refine ⟨∅, by simp; positivity, fun x _ => ?_⟩
      by_cases hex : I_sel.Nonempty
      · obtain ⟨z₀, hz₀⟩ := hex
        refine ⟨z₀.2, fun z hz _ => ?_⟩
        by_contra hc
        exact hms ⟨z, z₀, hz, hz₀, hc⟩
      · exact ⟨⟨0, by omega⟩, fun z hz _ => (hex ⟨z, hz⟩).elim⟩
  obtain ⟨badSel, hbadSel_card, hbadSel_prop⟩ := hsel'
  -- 2. Private names: build `badPriv` with `|badPriv| ≤ 8 * M / b`.
  have hpriv : ∃ badPriv : Finset g.Pt,
      (badPriv.card : ℝ) ≤ 8 * (g.M : ℝ) / (g.b : ℝ) ∧
      ∀ x : g.Pt, x ∉ badPriv → ∃ c : Fin g.b,
        ∀ z ∈ I_priv, (∃ j' : Fin g.numBlocks, Hidx.Adj z.1.2.1 j' ∧ idx.pt z.1.1 j' = x) →
          z.2 = c := by
    by_cases hmp : ∃ z₁ z₂, z₁ ∈ I_priv ∧ z₂ ∈ I_priv ∧ z₁.2 ≠ z₂.2
    · obtain ⟨p_r, hp_r⟩ := G04_color_lock (fun z => z.1.1) Prod.snd (fun z => z ∈ I_priv)
        (fun a b ha hb hc => by
          by_contra hnp
          exact hI _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2
            ⟨hc, Or.inl hnp⟩)
        hmp
      let multiJK : Finset (Fin g.numBlocks × Fin w) :=
        Finset.univ.filter fun jk =>
          ∃ c₁ c₂ : Fin g.b, ((p_r, jk.1, jk.2), c₁) ∈ I_priv ∧
            ((p_r, jk.1, jk.2), c₂) ∈ I_priv ∧ c₁ ≠ c₂
      let J : Finset (Fin g.numBlocks) := multiJK.image Prod.fst
      have hJ_ind : Indep Hidx J := by
        intro j₁ hj₁ j₂ hj₂ hadj
        obtain ⟨⟨j₁', k₁⟩, hm₁, rfl⟩ := Finset.mem_image.mp hj₁
        obtain ⟨⟨j₂', k₂⟩, hm₂, rfl⟩ := Finset.mem_image.mp hj₂
        obtain ⟨c₁, c₂, h1, h2, hc₁₂⟩ := (Finset.mem_filter.mp hm₁).2
        obtain ⟨c₃, _, h3, _, _⟩ := (Finset.mem_filter.mp hm₂).2
        by_cases he : c₃ = c₁
        · exact hI _ (Finset.mem_filter.mp h2).2 _ (Finset.mem_filter.mp h3).2
            ⟨fun h => hc₁₂ (he ▸ h.symm), Or.inr (Or.inr hadj)⟩
        · exact hI _ (Finset.mem_filter.mp h1).2 _ (Finset.mem_filter.mp h3).2
            ⟨fun h => he h.symm, Or.inr (Or.inr hadj)⟩
      let E₁ : Finset g.Pt := Finset.univ \ g.blocks p_r
      let E₂ : Finset g.Pt := (Finset.univ \ P).image (idx.pt p_r)
      let E₃ : Finset g.Pt := (P.filter fun v => ∃ u ∈ J, Hidx.Adj u v).image (idx.pt p_r)
      have ha_le_M : (g.numBlocks : ℝ) ≤ (g.M : ℝ) := by
        rw [← g.card_blocks p_r, ← g.card_Pt]
        exact_mod_cast Finset.card_le_univ (g.blocks p_r)
      have hE₁ : (E₁.card : ℝ) ≤ 4 * (g.M : ℝ) / (g.b : ℝ) := card_compl_blocks_le g p_r
      have hE₂ : (E₂.card : ℝ) ≤ 2 * (g.M : ℝ) / (g.b : ℝ) := by
        have h1 : E₂.card ≤ (Finset.univ \ P).card := Finset.card_image_le
        have h2 : (Finset.univ \ P).card = g.numBlocks - P.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have hPl : P.card ≤ g.numBlocks := by simpa using Finset.card_le_univ P
        have h3 : (E₂.card : ℝ) ≤ (g.numBlocks : ℝ) - (P.card : ℝ) := by
          have := Nat.cast_le (α := ℝ).mpr (h1.trans_eq h2)
          rwa [Nat.cast_sub hPl] at this
        have h4 : 2 * (g.numBlocks : ℝ) / (g.b : ℝ) ≤ 2 * (g.M : ℝ) / (g.b : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hb_pos.le
        linarith [show (1 - 2 / (g.b : ℝ)) * (g.numBlocks : ℝ) = (g.numBlocks : ℝ) - 2 * (g.numBlocks : ℝ) / (g.b : ℝ) by ring]
      have hE₃ : (E₃.card : ℝ) ≤ 2 * (g.M : ℝ) / (g.b : ℝ) := by
        have h1 : (E₃.card : ℝ) ≤ ((P.filter fun v => ∃ u ∈ J, Hidx.Adj u v).card : ℝ) :=
          Nat.cast_le.mpr Finset.card_image_le
        have h2 := hPcov J hJ_ind
        have h3 : 2 * (g.numBlocks : ℝ) / (g.b : ℝ) ≤ 2 * (g.M : ℝ) / (g.b : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hb_pos.le
        linarith
      refine ⟨E₁ ∪ (E₂ ∪ E₃), ?_, fun x hx => ?_⟩
      · have hu : ((E₁ ∪ (E₂ ∪ E₃)).card : ℝ) ≤ (E₁.card : ℝ) + (E₂.card : ℝ) + (E₃.card : ℝ) := by
          have : (E₁ ∪ (E₂ ∪ E₃)).card ≤ E₁.card + (E₂.card + E₃.card) :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
          have := Nat.cast_le (α := ℝ).mpr this
          push_cast at this; linarith
        linarith [show 4 * (g.M : ℝ) / (g.b : ℝ) + 2 * (g.M : ℝ) / (g.b : ℝ) + 2 * (g.M : ℝ) / (g.b : ℝ) = 8 * (g.M : ℝ) / (g.b : ℝ) by ring]
      · have hx1 : x ∉ E₁ := fun h => hx (Finset.mem_union_left _ h)
        have hx2 : x ∉ E₂ := fun h => hx (Finset.mem_union_right _ (Finset.mem_union_left _ h))
        have hx3 : x ∉ E₃ := fun h => hx (Finset.mem_union_right _ (Finset.mem_union_right _ h))
        have hblk : g.isBlock p_r x := by
          by_contra hnb
          exact hx1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => hnb (Finset.mem_filter.mp hm).2⟩)
        obtain ⟨v, rfl⟩ := idx.surj p_r x hblk
        have hvP : v ∈ P := by
          by_contra hnv
          exact hx2 (Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnv⟩, rfl⟩)
        have hvJ : ∀ u ∈ J, ¬ Hidx.Adj u v := fun u huJ huv =>
          hx3 (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvP, u, huJ, huv⟩, rfl⟩)
        let activeX := I_priv.filter fun z =>
          ∃ j' : Fin g.numBlocks, Hidx.Adj z.1.2.1 j' ∧ idx.pt z.1.1 j' = idx.pt p_r v
        by_cases hax : activeX.Nonempty
        · obtain ⟨z₀, hz₀⟩ := hax
          rcases Finset.mem_filter.mp hz₀ with ⟨hz₀I, j₀', hj₀', heq₀⟩
          have hp₀ : z₀.1.1 = p_r := hp_r z₀ hz₀I
          have ej₀ : j₀' = v := idx.inj p_r j₀' v (by simpa [hp₀] using heq₀)
          rw [ej₀] at hj₀'
          refine ⟨z₀.2, fun z hz ⟨j', hj', heq⟩ => ?_⟩
          have hpz : z.1.1 = p_r := hp_r z hz
          have ej' : j' = v := idx.inj p_r j' v (by simpa [hpz] using heq)
          rw [ej'] at hj'
          by_contra hc
          rcases z with ⟨⟨pz, jz, kz⟩, cz⟩
          rcases z₀ with ⟨⟨p₀, j₀, k₀⟩, c₀⟩
          dsimp at hpz hp₀ hj' hj₀' hc
          subst hpz; subst hp₀
          by_cases hjj : jz = j₀
          · subst hjj
            by_cases hkk : kz = k₀
            · subst hkk
              have hjzJ : jz ∈ J := Finset.mem_image.mpr
                ⟨(jz, kz), Finset.mem_filter.mpr ⟨Finset.mem_univ _, cz, c₀, hz, hz₀I, hc⟩, rfl⟩
              exact hvJ jz hjzJ hj'
            · exact hI _ (Finset.mem_filter.mp hz).2 _ (Finset.mem_filter.mp hz₀I).2
                ⟨hc, Or.inr (Or.inl ⟨rfl, hkk⟩)⟩
          · exact hI _ (Finset.mem_filter.mp hz).2 _ (Finset.mem_filter.mp hz₀I).2
              ⟨hc, Or.inr (Or.inr (hPclique v hvP jz j₀ hjj hj'.symm hj₀'.symm))⟩
        · refine ⟨⟨0, by omega⟩, fun z hz hex => ?_⟩
          exact (hax ⟨z, Finset.mem_filter.mpr ⟨hz, hex⟩⟩).elim
    · refine ⟨∅, by simp; positivity, fun x _ => ?_⟩
      by_cases hex : I_priv.Nonempty
      · obtain ⟨z₀, hz₀⟩ := hex
        refine ⟨z₀.2, fun z hz _ => ?_⟩
        by_contra hc
        exact hmp ⟨z, z₀, hz, hz₀, hc⟩
      · exact ⟨⟨0, by omega⟩, fun z hz _ => (hex ⟨z, hz⟩).elim⟩
  obtain ⟨badPriv, hbadPriv_card, hbadPriv_prop⟩ := hpriv
  -- 3. Sum dominated leaves over all `x : g.Pt`.
  let bad : Finset g.Pt := badSel ∪ badPriv
  have hbad_card : (bad.card : ℝ) ≤ 12 * (g.M : ℝ) / (g.b : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr (Finset.card_union_le badSel badPriv)
    push_cast at h
    linarith [show 4 * (g.M : ℝ) / (g.b : ℝ) + 8 * (g.M : ℝ) / (g.b : ℝ) = 12 * (g.M : ℝ) / (g.b : ℝ) by ring]
  let domAt (x : g.Pt) : Finset (Fin g.b × Fin m) :=
    Finset.univ.filter fun ci => ∃ v ∈ I, G.Adj v (Sum.inl (.leaf x ci.1 ci.2))
  have htot_eq : (Finset.univ.filter fun u : InnerVertex g m gsz w =>
      u.isLeaf ∧ ∃ v ∈ I, G.Adj v u).card = ∑ x : g.Pt, (domAt x).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun u hu =>
        match h : u with
        | Sum.inl (.leaf x c i) => ⟨x, (c, i)⟩
        | Sum.inl (.guard _ _ _ _) =>
            False.elim (by have := (Finset.mem_filter.mp hu).2.1; exact this)
        | Sum.inr _ =>
            False.elim (by have := (Finset.mem_filter.mp hu).2.1; exact this))
      ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_, hul, v, hvI, hadj⟩
      cases u with
      | inl a =>
        cases a with
        | leaf x c i =>
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ x,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvI, hadj⟩⟩
        | guard _ _ _ _ => exact hul.elim
      | inr _ => exact hul.elim
    · intro u₁ hu₁ u₂ hu₂ heq
      have hl₁ := (Finset.mem_filter.mp hu₁).2.1
      have hl₂ := (Finset.mem_filter.mp hu₂).2.1
      cases u₁ with
      | inl a =>
        cases a with
        | leaf x₁ c₁ i₁ =>
          cases u₂ with
          | inl b =>
            cases b with
            | leaf x₂ c₂ i₂ =>
              dsimp at heq
              have hx : x₁ = x₂ := congrArg Sigma.fst heq
              subst hx
              have hci : (c₁, i₁) = (c₂, i₂) := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
              rw [Prod.mk.injEq] at hci
              rcases hci with ⟨rfl, rfl⟩
              rfl
            | guard _ _ _ _ => exact hl₂.elim
          | inr _ => exact hl₂.elim
        | guard _ _ _ _ => exact hl₁.elim
      | inr _ => exact hl₁.elim
    · rintro ⟨x, ⟨c, i⟩⟩ h
      have h' := (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2
      exact ⟨Sum.inl (.leaf x c i),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial, h'⟩, rfl⟩
  have hgood_bound : ∀ x : g.Pt, x ∉ bad → ((domAt x).card : ℝ) ≤ 4 * (m : ℝ) := by
    intro x hx
    obtain ⟨cs, hcs⟩ := hbadSel_prop x (fun h => hx (Finset.mem_union_left _ h))
    obtain ⟨cp, hcp⟩ := hbadPriv_prop x (fun h => hx (Finset.mem_union_right _ h))
    let Dg := g.dominatedLeavesAt F π I_grid x
    let Ds : Finset (Fin g.b × Fin m) := Finset.univ.image fun i => (cs, i)
    let Dp : Finset (Fin g.b × Fin m) := Finset.univ.image fun i => (cp, i)
    have hsub : domAt x ⊆ Dg ∪ (Ds ∪ Dp) := by
      rintro ⟨c, i⟩ hci
      obtain ⟨v, hvI, hadj⟩ := (Finset.mem_filter.mp hci).2
      rcases v with gv | ⟨nm, cn⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, gv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvI⟩, hadj.symm⟩)
      · rcases hadj with ⟨hcc, hna⟩
        subst hcc
        cases nm with
        | sel p si sk =>
          have hnb : ¬ g.isBlock p x := fun hb => hna hb
          have hec : c = cs := hcs ((p, si, sk), c)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvI⟩) hnb
          subst hec
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        | priv p pj pk =>
          obtain ⟨j', hj', hin⟩ := hna
          have hec : c = cp := hcp ((p, pj, pk), c)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvI⟩) ⟨j', hj', hin.2.symm⟩
          subst hec
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hDg : (Dg.card : ℝ) ≤ 2 * (m : ℝ) := by
      have h := g.guard_leaf_coverage hF hFcov π hIg_ind hIg_nl x
      exact h.trans (max_le (by linarith) le_rfl)
    have hDs : Ds.card ≤ m := (Finset.card_image_le).trans_eq (by simp)
    have hDp : Dp.card ≤ m := (Finset.card_image_le).trans_eq (by simp)
    have hc : (domAt x).card ≤ Dg.card + (Ds.card + Dp.card) :=
      (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have hcR : ((domAt x).card : ℝ) ≤ (Dg.card : ℝ) + (Ds.card : ℝ) + (Dp.card : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr hc; push_cast at this; linarith
    have hDsR : (Ds.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hDs
    have hDpR : (Dp.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hDp
    linarith
  have hbad_bound : ∀ x : g.Pt, ((domAt x).card : ℝ) ≤ (g.b : ℝ) * (m : ℝ) := fun x => by
    have : (domAt x).card ≤ g.b * m := by simpa using Finset.card_le_univ (domAt x)
    exact_mod_cast this
  have hsplit : ∑ x : g.Pt, ((domAt x).card : ℝ) =
      ∑ x ∈ bad, ((domAt x).card : ℝ) + ∑ x ∈ Finset.univ \ bad, ((domAt x).card : ℝ) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff)]
    congr 1; ext x; by_cases hx : x ∈ bad <;> simp [hx]
  rw [htot_eq, Nat.cast_sum, hsplit]
  have hs1 : ∑ x ∈ bad, ((domAt x).card : ℝ) ≤ (bad.card : ℝ) * ((g.b : ℝ) * (m : ℝ)) := by
    calc _ ≤ ∑ _x ∈ bad, ((g.b : ℝ) * (m : ℝ)) := Finset.sum_le_sum fun x _ => hbad_bound x
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hs2 : ∑ x ∈ Finset.univ \ bad, ((domAt x).card : ℝ) ≤ (g.M : ℝ) * (4 * (m : ℝ)) := by
    calc _ ≤ ∑ _x ∈ Finset.univ \ bad, (4 * (m : ℝ)) :=
          Finset.sum_le_sum fun x hx => hgood_bound x (Finset.mem_sdiff.mp hx).2
      _ = ((Finset.univ \ bad).card : ℝ) * (4 * (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (g.M : ℝ) * (4 * (m : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          have : (Finset.univ \ bad).card ≤ g.M := by
            simpa [g.card_Pt] using Finset.card_le_univ (Finset.univ \ bad)
          exact_mod_cast this
  have hs1' : (bad.card : ℝ) * ((g.b : ℝ) * (m : ℝ)) ≤ 12 * (m : ℝ) * (g.M : ℝ) := by
    calc _ ≤ (12 * (g.M : ℝ) / (g.b : ℝ)) * ((g.b : ℝ) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hbad_card (by positivity)
      _ = 12 * (m : ℝ) * (g.M : ℝ) := by field_simp
  linarith

/-- **I04 deterministic avoiding-MIS lemma:** Given a placement `p` with an intact selector,
    and an `MIS` `J` of `Hidx` where every `j ∈ J` has an intact private name and a pin-avoiding
    local `MIS` in block `(p, idx.pt p j)`, `innerGraph` admits an `MIS` disjoint from `T`. -/
theorem innerGraph_exists_avoiding_mis {g : GridParams} {m gsz w : ℕ}
    {F : SimpleGraph (LocalVertex g.b m (fun _ => gsz))} (hF : ValidLocalGraph F)
    (π : Fin g.t → g.Pt → BlockPerm g.b m (fun _ => gsz))
    (idx : BlockIndex g) (Hidx : SimpleGraph (Fin g.numBlocks))
    (T : Finset (InnerVertex g m gsz w))
    (p : Fin g.t) (i₀ : Fin g.numBlocks) (k₀ : Fin w)
    (hsel : ∀ c : Fin g.b, (Sum.inr (.sel p i₀ k₀, c) : InnerVertex g m gsz w) ∉ T)
    (J : Finset (Fin g.numBlocks)) (hJ : MIS Hidx J)
    (hpriv : ∀ j ∈ J, ∃ k : Fin w,
      ∀ c : Fin g.b, (Sum.inr (.priv p j k, c) : InnerVertex g m gsz w) ∉ T)
    (hblk : ∀ j ∈ J, ∃ M : Finset (LocalVertex g.b m (fun _ => gsz)),
      MIS F M ∧ ∀ u ∈ M,
        (Sum.inl (g.blockEmbed p (idx.pt p j) (π p (idx.pt p j)) u) : InnerVertex g m gsz w) ∉ T) :
    ∃ S : Finset (InnerVertex g m gsz w),
      MIS (innerGraph F π idx Hidx) S ∧ Disjoint S T := by
  have hb2 : 2 ≤ g.b := by have := g.hb; omega
  choose kOf hkOf using fun j : {j // j ∈ J} => hpriv j.1 j.2
  choose MOf hMOf_mis hMOf_notT using fun j : {j // j ∈ J} => hblk j.1 j.2
  let Sel : Finset (InnerVertex g m gsz w) :=
    Finset.univ.image fun c : Fin g.b => Sum.inr (.sel p i₀ k₀, c)
  let Priv : Finset (InnerVertex g m gsz w) :=
    Finset.univ.biUnion fun j : {j // j ∈ J} =>
      Finset.univ.image fun c : Fin g.b => Sum.inr (.priv p j.1 (kOf j), c)
  let GSel : Finset (InnerVertex g m gsz w) :=
    Finset.univ.biUnion fun j : {j // j ∈ J} =>
      (MOf j).image fun u => Sum.inl (g.blockEmbed p (idx.pt p j.1) (π p (idx.pt p j.1)) u)
  let G : SimpleGraph (InnerVertex g m gsz w) := innerGraph (w := w) F π idx Hidx
  refine ⟨Sel ∪ (Priv ∪ GSel), ⟨?_, ?_⟩, ?_⟩
  · -- Independence
    have hSS : ∀ a ∈ Sel, ∀ b ∈ Sel, ¬ G.Adj a b := by
      intro a ha b hb hadj
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hb
      exact hadj.2 rfl
    have hSP : ∀ a ∈ Sel, ∀ b ∈ Priv, ¬ G.Adj a b := by
      intro a ha b hb hadj
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, hb'⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hb'
      exact hadj.2 rfl
    have hSG : ∀ a ∈ Sel, ∀ b ∈ GSel, ¬ G.Adj a b := by
      intro a ha b hb hadj
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, hb'⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb'
      have hinp : g.inPlacement p (g.blockEmbed p (idx.pt p j.1) (π p (idx.pt p j.1)) u) :=
        (g.inPlacement_iff_exists_inBlock p _).mpr
          ⟨idx.pt p j.1, g.blockEmbed_inBlock (idx.isBlock p j.1) _ u⟩
      cases hbe : g.blockEmbed p (idx.pt p j.1) (π p (idx.pt p j.1)) u with
      | leaf x cv ix =>
        rw [hbe] at hinp hadj; exact hadj.2 hinp
      | guard cv yv kv ix =>
        rw [hbe] at hinp hadj; exact hadj.2 hinp
    have hPP : ∀ a ∈ Priv, ∀ b ∈ Priv, ¬ G.Adj a b := by
      intro a ha b hb hadj
      obtain ⟨j₁, _, ha'⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨j₂, _, hb'⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hb'
      rcases hadj.2 with hp | ⟨hj, hk⟩ | haH
      · exact hp rfl
      · have ej : j₁ = j₂ := Subtype.ext hj
        subst ej; exact hk rfl
      · exact hJ.1 j₁.1 j₁.2 j₂.1 j₂.2 haH
    have hPG : ∀ a ∈ Priv, ∀ b ∈ GSel, ¬ G.Adj a b := by
      intro a ha b hb hadj
      obtain ⟨j₁, _, ha'⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨j₂, _, hb'⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb'
      have hin₂ := g.blockEmbed_inBlock (idx.isBlock p j₂.1) (π p (idx.pt p j₂.1)) u
      have hna : ∃ j', Hidx.Adj j₁.1 j' ∧
          g.inBlock p (idx.pt p j') (g.blockEmbed p (idx.pt p j₂.1) (π p (idx.pt p j₂.1)) u) := by
        cases hbe : g.blockEmbed p (idx.pt p j₂.1) (π p (idx.pt p j₂.1)) u with
        | leaf _ _ _ => rw [hbe] at hadj; exact hadj.2
        | guard _ _ _ _ => rw [hbe] at hadj; exact hadj.2
      obtain ⟨j', hj', hin'⟩ := hna
      have ej' : j' = j₂.1 := idx.inj p j' j₂.1 (g.inBlock_unique hin' hin₂)
      subst ej'
      exact hJ.1 j₁.1 j₁.2 j₂.1 j₂.2 hj'
    have hGG : ∀ a ∈ GSel, ∀ b ∈ GSel, ¬ G.Adj a b := by
      intro a ha b hb hadj
      obtain ⟨j₁, _, ha'⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨j₂, _, hb'⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hb'
      obtain ⟨hpt, hFadj⟩ := (g.second_separation hF π
        (idx.isBlock p j₁.1) (idx.isBlock p j₂.1) u₁ u₂).mp hadj
      have ej : j₁ = j₂ := Subtype.ext (idx.inj p j₁.1 j₂.1 hpt)
      subst ej
      exact (hMOf_mis j₁).1 u₁ hu₁ u₂ hu₂ hFadj
    intro a ha b hb hadj
    rcases Finset.mem_union.mp ha with haS | haPG
    · rcases Finset.mem_union.mp hb with hbS | hbPG
      · exact hSS a haS b hbS hadj
      · rcases Finset.mem_union.mp hbPG with hbP | hbG
        · exact hSP a haS b hbP hadj
        · exact hSG a haS b hbG hadj
    · rcases Finset.mem_union.mp haPG with haP | haG
      · rcases Finset.mem_union.mp hb with hbS | hbPG
        · exact hSP b hbS a haP hadj.symm
        · rcases Finset.mem_union.mp hbPG with hbP | hbG
          · exact hPP a haP b hbP hadj
          · exact hPG a haP b hbG hadj
      · rcases Finset.mem_union.mp hb with hbS | hbPG
        · exact hSG b hbS a haG hadj.symm
        · rcases Finset.mem_union.mp hbPG with hbP | hbG
          · exact hPG b hbP a haG hadj.symm
          · exact hGG a haG b hbG hadj
  · -- Maximality
    intro u hu
    rcases u with v | ⟨nm, c'⟩
    · by_cases hinp : g.inPlacement p v
      · obtain ⟨x, hinx⟩ := (g.inPlacement_iff_exists_inBlock p v).mp hinp
        have hblkx : g.isBlock p x := by
          cases v with
          | leaf _ _ _ => exact hinx.1
          | guard _ _ _ _ => exact hinx.1
        obtain ⟨j', rfl⟩ := idx.surj p x hblkx
        by_cases hj'J : j' ∈ J
        · let j : {j // j ∈ J} := ⟨j', hj'J⟩
          obtain ⟨w, hw_eq⟩ := g.exists_preimage_inBlock (π p (idx.pt p j')) hinx
          have hw_not : w ∉ MOf j := fun hwM => hu <|
            Finset.mem_union_right _ <| Finset.mem_union_right _ <|
              Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
                Finset.mem_image.mpr ⟨w, hwM, hw_eq ▸ rfl⟩⟩
          obtain ⟨w', hw'M, hFadj⟩ := (hMOf_mis j).2 w hw_not
          refine ⟨Sum.inl (g.blockEmbed p (idx.pt p j') (π p (idx.pt p j')) w'),
            Finset.mem_union_right _ <| Finset.mem_union_right _ <|
              Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
                Finset.mem_image.mpr ⟨w', hw'M, rfl⟩⟩, ?_⟩
          rw [← hw_eq]
          exact (g.fullGraph_adj_blockEmbed hF π hblkx w' w).mpr hFadj
        · obtain ⟨j, hjJ, hjj'⟩ := hJ.2 j' hj'J
          let js : {j // j ∈ J} := ⟨j, hjJ⟩
          have hna : innerGridNameAdj idx Hidx v (.priv p j (kOf js)) := ⟨j', hjj', hinx⟩
          cases v with
          | leaf xv cv iv =>
            exact ⟨Sum.inr (.priv p j (kOf js), cv),
              Finset.mem_union_right _ <| Finset.mem_union_left _ <|
                Finset.mem_biUnion.mpr ⟨js, Finset.mem_univ _,
                  Finset.mem_image.mpr ⟨cv, Finset.mem_univ _, rfl⟩⟩,
              rfl, hna⟩
          | guard cv yv kv iv =>
            obtain ⟨c, hc⟩ := exists_ne_fin hb2 cv
            exact ⟨Sum.inr (.priv p j (kOf js), c),
              Finset.mem_union_right _ <| Finset.mem_union_left _ <|
                Finset.mem_biUnion.mpr ⟨js, Finset.mem_univ _,
                  Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩,
              hc.symm, hna⟩
      · cases v with
        | leaf xv cv iv =>
          exact ⟨Sum.inr (.sel p i₀ k₀, cv),
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨cv, Finset.mem_univ _, rfl⟩),
            rfl, hinp⟩
        | guard cv yv kv iv =>
          obtain ⟨c, hc⟩ := exists_ne_fin hb2 cv
          exact ⟨Sum.inr (.sel p i₀ k₀, c),
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩),
            hc.symm, hinp⟩
    · obtain ⟨c, hc⟩ := exists_ne_fin hb2 c'
      cases nm with
      | sel p' i' k' =>
        have hne : (p, i₀, k₀) ≠ (p', i', k') := by
          intro heq
          rcases Prod.mk.inj heq with ⟨rfl, hik⟩
          rcases Prod.mk.inj hik with ⟨rfl, rfl⟩
          exact hu (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c', Finset.mem_univ _, rfl⟩))
        exact ⟨Sum.inr (.sel p i₀ k₀, c),
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩),
          hc, hne⟩
      | priv p' j' k' =>
        by_cases hpp : p = p'
        · subst hpp
          by_cases hj'J : j' ∈ J
          · let js : {j // j ∈ J} := ⟨j', hj'J⟩
            have hkne : kOf js ≠ k' := fun hke => hu <|
              Finset.mem_union_right _ <| Finset.mem_union_left _ <|
                Finset.mem_biUnion.mpr ⟨js, Finset.mem_univ _,
                  Finset.mem_image.mpr ⟨c', Finset.mem_univ _, by simp [js, hke]⟩⟩
            exact ⟨Sum.inr (.priv p j' (kOf js), c),
              Finset.mem_union_right _ <| Finset.mem_union_left _ <|
                Finset.mem_biUnion.mpr ⟨js, Finset.mem_univ _,
                  Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩,
              hc, Or.inr (Or.inl ⟨rfl, hkne⟩)⟩
          · obtain ⟨j, hjJ, hjj'⟩ := hJ.2 j' hj'J
            let js : {j // j ∈ J} := ⟨j, hjJ⟩
            exact ⟨Sum.inr (.priv p j (kOf js), c),
              Finset.mem_union_right _ <| Finset.mem_union_left _ <|
                Finset.mem_biUnion.mpr ⟨js, Finset.mem_univ _,
                  Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩,
              hc, Or.inr (Or.inr hjj')⟩
        · exact ⟨Sum.inr (.sel p i₀ k₀, c),
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩),
            hc, hpp⟩
  · -- Disjointness from `T`
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_⟩
    · intro u hu
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu
      exact hsel c
    · intro u hu
      obtain ⟨j, _, hu'⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu'
      exact hkOf j c
    · intro u hu
      obtain ⟨j, _, hu'⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu'
      exact hMOf_notT j w hw

end

end JSP496
