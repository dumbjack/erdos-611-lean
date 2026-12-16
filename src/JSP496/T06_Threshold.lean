module

public import JSP496.Bridge
public import JSP496.T03_LocalAvoid
public import JSP496.T04_Incidence

@[expose] public section

/- T05 (assembly), T06 (simultaneous success), T07 (integer orders), and R02 (Part II
   conditional on O04). Matches `THRESHOLD.md` §§"Assembly and simultaneous success"
   and "Integer orders and the strict inequality". -/

namespace JSP496

open Filter
open scoped BigOperators
open OAI.LeanBlast.SecondKahnKalai

attribute [local instance] Classical.propDecidable

noncomputable section

/-- Assemble per-edge permuted copies of a local graph `L` on `ι × Fin m` over a linear
    hypergraph `E` on `Fin N`, adding all edges between fibres in no common hyperedge. -/
def assembledGraph {ι : Type*} {N m : ℕ}
    (E : Finset (Finset (Fin N)))
    (role : ∀ e : {e // e ∈ E}, ι ≃ {p // p ∈ e.1})
    (L : SimpleGraph (ι × Fin m))
    (π : ∀ _e : {e // e ∈ E}, ι → Equiv.Perm (Fin m)) :
    SimpleGraph (Fin N × Fin m) where
  Adj u v :=
    u.1 ≠ v.1 ∧
    ((¬ ∃ e ∈ E, u.1 ∈ e ∧ v.1 ∈ e) ∨
      ∃ (e : {e // e ∈ E}) (hu : u.1 ∈ e.1) (hv : v.1 ∈ e.1),
        L.Adj ((role e).symm ⟨u.1, hu⟩, (π e ((role e).symm ⟨u.1, hu⟩)).symm u.2)
              ((role e).symm ⟨v.1, hv⟩, (π e ((role e).symm ⟨v.1, hv⟩)).symm v.2))
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, h.elim (fun hno => Or.inl fun ⟨e, he, hv, hu⟩ => hno ⟨e, he, hu, hv⟩) ?_⟩
    rintro ⟨e, hu, hv, hadj⟩
    exact Or.inr ⟨e, hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- The physical embedding of edge `e`'s local graph under `role` and `π`. -/
def edgeEmbed {ι : Type*} {N m : ℕ}
    {E : Finset (Finset (Fin N))}
    (role : ∀ e : {e // e ∈ E}, ι ≃ {p // p ∈ e.1})
    (π : ∀ _e : {e // e ∈ E}, ι → Equiv.Perm (Fin m))
    (e : {e // e ∈ E}) : (ι × Fin m) ↪ (Fin N × Fin m) where
  toFun a := ((role e a.1).1, π e a.1 a.2)
  inj' := by
    rintro ⟨α₁, x₁⟩ ⟨α₂, x₂⟩ h
    have hα : α₁ = α₂ := (role e).injective (Subtype.ext (congrArg Prod.fst h))
    subst hα
    exact Prod.ext rfl ((π e α₁).injective (by simpa using congrArg Prod.snd h))

@[simp] lemma edgeEmbed_apply {ι : Type*} {N m : ℕ}
    {E : Finset (Finset (Fin N))}
    (role : ∀ e : {e // e ∈ E}, ι ≃ {p // p ∈ e.1})
    (π : ∀ _e : {e // e ∈ E}, ι → Equiv.Perm (Fin m))
    (e : {e // e ∈ E}) (a : ι × Fin m) :
    edgeEmbed role π e a = ((role e a.1).1, π e a.1 a.2) := rfl

/-- When `E` is linear and each fibre of `L` is independent, `edgeEmbed` is an induced embedding. -/
lemma assembledGraph_adj_embed {ι : Type*} {N m : ℕ}
    {E : Finset (Finset (Fin N))}
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    (role : ∀ e : {e // e ∈ E}, ι ≃ {p // p ∈ e.1})
    (L : SimpleGraph (ι × Fin m))
    (hfib : ∀ α x y, ¬ L.Adj (α, x) (α, y))
    (π : ∀ _e : {e // e ∈ E}, ι → Equiv.Perm (Fin m))
    (e : {e // e ∈ E}) (a b : ι × Fin m) :
    (assembledGraph E role L π).Adj (edgeEmbed role π e a) (edgeEmbed role π e b) ↔ L.Adj a b := by
  by_cases hα : a.1 = b.1
  · rcases a with ⟨α, x⟩; rcases b with ⟨β, y⟩
    dsimp only at hα; subst hα
    constructor
    · rintro ⟨hne, _⟩; exact absurd rfl hne
    · intro h; exact absurd h (hfib α x y)
  · have hne : (role e a.1).1 ≠ (role e b.1).1 :=
      fun h => hα ((role e).injective (Subtype.ext h))
    have ha : (role e a.1).1 ∈ e.1 := (role e a.1).2
    have hb : (role e b.1).1 ∈ e.1 := (role e b.1).2
    constructor
    · rintro ⟨_, hno | ⟨e', ha', hb', hadj⟩⟩
      · exact absurd ⟨e.1, e.2, ha, hb⟩ hno
      · have hee' : e' = e := Subtype.ext (pair_edge_unique E hlin e'.2 e.2 hne ha' hb' ha hb)
        subst hee'
        simpa using hadj
    · intro hadj
      refine ⟨hne, Or.inr ⟨e, ha, hb, ?_⟩⟩
      simpa using hadj

/-- Every independent set of `assembledGraph` meeting `≥ 2` points has support in a unique edge. -/
lemma indep_support_in_unique_edge {ι : Type*} {N m k : ℕ} {ρ : ℝ}
    {E : Finset (Finset (Fin N))} (hE : IncidenceGood N k ρ E)
    (role : ∀ e : {e // e ∈ E}, ι ≃ {p // p ∈ e.1})
    (L : SimpleGraph (ι × Fin m))
    (π : ∀ _e : {e // e ∈ E}, ι → Equiv.Perm (Fin m))
    (I : Finset (Fin N × Fin m)) (hI : Indep (assembledGraph E role L π) I)
    (hs : 2 ≤ (I.image Prod.fst).card) :
    ∃! e : Finset (Fin N), e ∈ E ∧ I.image Prod.fst ⊆ e := by
  refine T05_support_collapse E hE (I.image Prod.fst) hs ?_
  intro p hp q hq hpq
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
  by_contra hno
  exact hI u hu v hv ⟨hpq, Or.inl hno⟩

/-- T05 (assembly, part 1): Every `MIS` of `assembledGraph` has size `≥ min (m, r)` whenever
    `MISLower L r` and `0 < N`, `0 < m`. -/
theorem T05_assembled_misLower {ι : Type*} [Fintype ι] {N m k : ℕ} {ρ r : ℝ}
    (hN : 0 < N) (hm : 0 < m)
    {E : Finset (Finset (Fin N))} (hE : IncidenceGood N k ρ E)
    (role : ∀ e : {e // e ∈ E}, ι ≃ {p // p ∈ e.1})
    (L : SimpleGraph (ι × Fin m))
    (hfib : ∀ α x y, ¬ L.Adj (α, x) (α, y))
    (hLr : MISLower L r) (hrm : r ≤ (m : ℝ))
    (π : ∀ _e : {e // e ∈ E}, ι → Equiv.Perm (Fin m)) :
    MISLower (assembledGraph E role L π) r := by
  intro I hI
  let S := I.image Prod.fst
  by_cases hs : 2 ≤ S.card
  · obtain ⟨e₀, ⟨he₀, hsub⟩, _⟩ := indep_support_in_unique_edge hE role L π I hI.1 hs
    let e : {e // e ∈ E} := ⟨e₀, he₀⟩
    let I₀ : Finset (ι × Fin m) := Finset.univ.filter fun a => edgeEmbed role π e a ∈ I
    have hcard : I₀.card = I.card := by
      refine Finset.card_bij (fun a _ => edgeEmbed role π e a) ?_ ?_ ?_
      · intro a ha; exact (Finset.mem_filter.mp ha).2
      · intro a _ b _ hab; exact (edgeEmbed role π e).injective hab
      · intro v hv
        have hve : v.1 ∈ e.1 := hsub (Finset.mem_image_of_mem Prod.fst hv)
        let α := (role e).symm ⟨v.1, hve⟩
        let x := (π e α).symm v.2
        have heq : edgeEmbed role π e (α, x) = v := Prod.ext (by simp [α]) (by simp [x])
        exact ⟨(α, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hv⟩, heq⟩
    have hI₀ : MIS L I₀ := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        exact hI.1 _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2
          ((assembledGraph_adj_embed hE.2.1 role L hfib π e a b).mpr hab)
      · intro a ha
        have hv : edgeEmbed role π e a ∉ I :=
          fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        obtain ⟨u, hu, hua⟩ := hI.2 _ hv
        have hue : u.1 ∈ e.1 := hsub (Finset.mem_image_of_mem Prod.fst hu)
        let α := (role e).symm ⟨u.1, hue⟩
        let x := (π e α).symm u.2
        have heq : edgeEmbed role π e (α, x) = u := Prod.ext (by simp [α]) (by simp [x])
        refine ⟨(α, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hu⟩, ?_⟩
        exact (assembledGraph_adj_embed hE.2.1 role L hfib π e (α, x) a).mp (heq.symm ▸ hua)
    rw [← hcard]; exact hLr I₀ hI₀
  · by_cases hs0 : S.card = 0
    · exfalso
      have hIempty : I = ∅ := Finset.card_eq_zero.mp (by
        have := Finset.card_eq_zero.mp hs0
        simpa [S] using this)
      obtain ⟨u, hu, _⟩ := hI.2 (⟨0, hN⟩, ⟨0, hm⟩) (by simp [hIempty])
      simp [hIempty] at hu
    · have hs1 : S.card = 1 := by omega
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hs1
      have hmem : ∀ x : Fin m, (p, x) ∈ I := by
        intro x
        apply mem_mis_of_no_adj hI
        intro u hu hadj
        have hup : u.1 = p := by
          have : u.1 ∈ S := Finset.mem_image_of_mem Prod.fst hu
          simpa [hp] using this
        exact hadj.1 hup
      have hsub : (Finset.univ : Finset (Fin m)).map ⟨fun x => (p, x), fun _ _ h =>
          congrArg Prod.snd h⟩ ⊆ I := by
        intro v hv
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv
        exact hmem x
      have hc : m ≤ I.card := by
        simpa [Finset.card_map] using Finset.card_le_card hsub
      exact hrm.trans (by exact_mod_cast hc)

/-- T05 (assembly, part 2): Any local `MIS` on edge `e` meeting `≥ 2` distinct fibres embeds
    as a global `MIS` of `assembledGraph`. -/
theorem T05_local_mis_lifts {ι : Type*} {N m k : ℕ} {ρ : ℝ}
    {E : Finset (Finset (Fin N))} (hE : IncidenceGood N k ρ E)
    (role : ∀ e : {e // e ∈ E}, ι ≃ {p // p ∈ e.1})
    (L : SimpleGraph (ι × Fin m))
    (hfib : ∀ α x y, ¬ L.Adj (α, x) (α, y))
    (π : ∀ _e : {e // e ∈ E}, ι → Equiv.Perm (Fin m))
    (e : {e // e ∈ E}) (I₀ : Finset (ι × Fin m)) (hI₀ : MIS L I₀)
    (htwo : ∃ a ∈ I₀, ∃ b ∈ I₀, a.1 ≠ b.1) :
    MIS (assembledGraph E role L π) (I₀.map (edgeEmbed role π e)) := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    exact hI₀.1 a ha b hb ((assembledGraph_adj_embed hE.2.1 role L hfib π e a b).mp huv)
  · rintro ⟨q, y⟩ hqy
    by_cases hqe : q ∈ e.1
    · let α := (role e).symm ⟨q, hqe⟩
      let x := (π e α).symm y
      have heq : edgeEmbed role π e (α, x) = (q, y) := Prod.ext (by simp [α]) (by simp [x])
      have hnot : (α, x) ∉ I₀ := fun h => hqy (heq ▸ Finset.mem_map_of_mem _ h)
      obtain ⟨w, hw, hwa⟩ := hI₀.2 (α, x) hnot
      exact ⟨edgeEmbed role π e w, Finset.mem_map_of_mem _ hw,
        heq ▸ (assembledGraph_adj_embed hE.2.1 role L hfib π e w (α, x)).mpr hwa⟩
    · by_contra hno
      push Not at hno
      have hind : Indep (assembledGraph E role L π) (insert (q, y) (I₀.map (edgeEmbed role π e))) := by
        intro u hu v hv
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact (assembledGraph E role L π).loopless.irrefl _
          · exact fun hadj => hno v hv' hadj.symm
        · rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact hno u hu'
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu'
            obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv'
            exact fun hadj => hI₀.1 a ha b hb
              ((assembledGraph_adj_embed hE.2.1 role L hfib π e a b).mp hadj)
      obtain ⟨a, ha, b, hb, hab⟩ := htwo
      let pa := (role e a.1).1
      let pb := (role e b.1).1
      have hpab : pa ≠ pb := fun h => hab ((role e).injective (Subtype.ext h))
      have hpa_mem : pa ∈ (insert (q, y) (I₀.map (edgeEmbed role π e))).image Prod.fst :=
        Finset.mem_image.mpr ⟨edgeEmbed role π e a,
          Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ ha), rfl⟩
      have hpb_mem : pb ∈ (insert (q, y) (I₀.map (edgeEmbed role π e))).image Prod.fst :=
        Finset.mem_image.mpr ⟨edgeEmbed role π e b,
          Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hb), rfl⟩
      have hcard2 : 2 ≤ ((insert (q, y) (I₀.map (edgeEmbed role π e))).image Prod.fst).card :=
        Finset.one_lt_card.mpr ⟨pa, hpa_mem, pb, hpb_mem, hpab⟩
      obtain ⟨e', ⟨he', hsub⟩, _⟩ := indep_support_in_unique_edge hE role L π _ hind hcard2
      have hee' : e' = e.1 := pair_edge_unique E hE.2.1 he' e.2 hpab
        (hsub hpa_mem) (hsub hpb_mem) (role e a.1).2 (role e b.1).2
      have hq_mem : q ∈ (insert (q, y) (I₀.map (edgeEmbed role π e))).image Prod.fst :=
        Finset.mem_image.mpr ⟨(q, y), Finset.mem_insert_self _ _, rfl⟩
      exact hqe (hee' ▸ hsub hq_mem)

/-- Averaging across fibres: if `|W| ≥ ρ N m`, at least `ρ N / 2` fibres meet `W` in `≥ ρ m / 2`. -/
private lemma dense_fibres_count {N m : ℕ} (hm : 0 < m) (ρ : ℝ) (hρ0 : 0 < ρ)
    (W : Finset (Fin N × Fin m)) (hW : ρ * ((N * m : ℕ) : ℝ) ≤ (W.card : ℝ)) :
    ρ * (N : ℝ) / 2 ≤
      ((Finset.univ.filter fun p : Fin N =>
        ρ * (m : ℝ) / 2 ≤ (((W.filter fun v => v.1 = p).image Prod.snd).card : ℝ)).card : ℝ) := by
  let _ := hρ0
  let slice : Fin N → Finset (Fin m) := fun p => (W.filter fun v => v.1 = p).image Prod.snd
  have hsum : ∑ p : Fin N, (slice p).card = W.card := by
    have hcard : ∀ p : Fin N, (slice p).card = (W.filter fun v => v.1 = p).card := by
      intro p; apply Finset.card_image_of_injOn
      intro a ha b hb hab
      exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab
    simp_rw [hcard]
    have h := Finset.sum_fiberwise_of_maps_to (s := W) (t := (Finset.univ : Finset (Fin N)))
      (g := Prod.fst) (f := fun _ => (1 : ℕ)) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h; exact h
  let Good : Finset (Fin N) := Finset.univ.filter fun p => ρ * (m : ℝ) / 2 ≤ ((slice p).card : ℝ)
  by_contra hlt
  push Not at hlt
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1 : ∑ p ∈ Good, ((slice p).card : ℝ) ≤ (Good.card : ℝ) * (m : ℝ) := by
    calc ∑ p ∈ Good, ((slice p).card : ℝ)
        ≤ ∑ _p ∈ Good, (m : ℝ) := Finset.sum_le_sum fun p _ => by
          exact_mod_cast (by simpa using Finset.card_le_univ (slice p))
      _ = (Good.card : ℝ) * (m : ℝ) := by simp [nsmul_eq_mul]
  have h2 : ∑ p ∈ Goodᶜ, ((slice p).card : ℝ) ≤ (N : ℝ) * (ρ * (m : ℝ) / 2) := by
    have hc : Goodᶜ.card ≤ N := by simpa using Finset.card_le_univ Goodᶜ
    calc ∑ p ∈ Goodᶜ, ((slice p).card : ℝ)
        ≤ ∑ _p ∈ Goodᶜ, (ρ * (m : ℝ) / 2) := Finset.sum_le_sum fun p hp => by
          have hp' : p ∉ Good := Finset.mem_compl.mp hp
          simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp'
          exact hp'.le
      _ = (Goodᶜ.card : ℝ) * (ρ * (m : ℝ) / 2) := by simp [nsmul_eq_mul]
      _ ≤ (N : ℝ) * (ρ * (m : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have hsplit : (W.card : ℝ) = ∑ p ∈ Good, ((slice p).card : ℝ) +
      ∑ p ∈ Goodᶜ, ((slice p).card : ℝ) := by
    rw [← hsum, Nat.cast_sum, Finset.sum_add_sum_compl]
  have hstrict : (Good.card : ℝ) * (m : ℝ) < (ρ * (N : ℝ) / 2) * (m : ℝ) :=
    mul_lt_mul_of_pos_right hlt hm_pos
  push_cast at hW
  linarith

/-- T06: Simultaneous success across all dense sets `W ⊆ Fin N × Fin m` via independent
    per-edge uniform fibre permutations. -/
theorem T06_amplification {s m N u k : ℕ} {lam ρ : ℝ}
    (hN : 0 < N) (hm : 0 < m) (hu : 0 < u) (hρ0 : 0 < ρ) (hlam1 : lam < 1)
    (H' : SimpleGraph (Fin s × Fin m))
    (hpart : ∀ c x y, ¬ H'.Adj (c, x) (c, y))
    (hMIS : MISLower H' (lam * (m : ℝ)))
    (hlocal : ∀ W : BlowupFibre s u → Finset (Fin m),
      (∀ α, ρ * (m : ℝ) / 2 ≤ ((W α).card : ℝ)) →
      (FiniteLaw.pi fun _ : BlowupFibre s u => FiniteLaw.uniform (Equiv.Perm (Fin m))).prob
        (fun π => ¬ LocalSuccess H' W π) ≤ Real.exp (-(m : ℝ)))
    (E : Finset (Finset (Fin N))) (hE : IncidenceGood N k ρ E)
    (hk : Fintype.card (BlowupFibre s u) = k) :
    ∃ G : SimpleGraph (Fin (N * m)),
      MISLower G (lam * (m : ℝ)) ∧ TauStrict G ((1 - ρ) * ((N * m : ℕ) : ℝ)) := by
  have hrole_ex : ∀ e : {e // e ∈ E}, Nonempty (BlowupFibre s u ≃ {p // p ∈ e.1}) := by
    intro e
    apply Fintype.card_eq.mp
    rw [hk, Fintype.card_coe, hE.1 e.1 e.2]
  let role : ∀ e : {e // e ∈ E}, BlowupFibre s u ≃ {p // p ∈ e.1} :=
    fun e => Classical.choice (hrole_ex e)
  let L := cliqueBlowup u H'
  have hfib : ∀ α x y, ¬ L.Adj (α, x) (α, y) := cliqueBlowup_fibre_indep H' hpart
  have hLmis : MISLower L (lam * (m : ℝ)) := cliqueBlowup_misLower H' hu hMIS
  have hrm : lam * (m : ℝ) ≤ (m : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    nlinarith
  let μe := FiniteLaw.pi fun _ : BlowupFibre s u => FiniteLaw.uniform (Equiv.Perm (Fin m))
  let μ := FiniteLaw.pi fun _ : {e // e ∈ E} => μe
  let DenseW : Finset (Finset (Fin N × Fin m)) := Finset.univ.filter fun W =>
    ρ * ((N * m : ℕ) : ℝ) ≤ (W.card : ℝ)
  let BadW : Finset (Fin N × Fin m) → _ → Prop := fun W π =>
    ¬ ∃ I : Finset (Fin N × Fin m), MIS (assembledGraph E role L π) I ∧ I ⊆ W
  have heach : ∀ W ∈ DenseW, μ.prob (BadW W) ≤ Real.exp (-2 * ((N * m : ℕ) : ℝ)) := by
    intro W hWmem
    have hW := (Finset.mem_filter.mp hWmem).2
    let slice : Fin N → Finset (Fin m) := fun p => (W.filter fun v => v.1 = p).image Prod.snd
    let GoodP : Finset (Fin N) := Finset.univ.filter fun p => ρ * (m : ℝ) / 2 ≤ ((slice p).card : ℝ)
    have hGP : ρ * (N : ℝ) / 2 ≤ (GoodP.card : ℝ) := dense_fibres_count hm ρ hρ0 W hW
    let GoodE : Finset {e // e ∈ E} := Finset.univ.filter fun e => e.1 ⊆ GoodP
    have hGE_card : 2 * N ≤ GoodE.card := by
      have h2N := hE.2.2.2 GoodP hGP
      have heq : GoodE.card = (E.filter fun e => e ⊆ GoodP).card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he; exact Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
        · intro a _ b _ hab; exact Subtype.ext hab
        · intro e he
          have he' := Finset.mem_filter.mp he
          exact ⟨⟨e, he'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.2⟩, rfl⟩
      omega
    let We : {e // e ∈ E} → BlowupFibre s u → Finset (Fin m) := fun e α => slice (role e α).1
    have himp : ∀ π, BadW W π → ∀ e ∈ GoodE, ¬ LocalSuccess H' (We e) (π e) := by
      intro π hbad e he hsucc
      apply hbad
      obtain ⟨I₀, hI₀, hI₀W, htwo⟩ := hsucc
      refine ⟨I₀.map (edgeEmbed role π e), T05_local_mis_lifts hE role L hfib π e I₀ hI₀ htwo, ?_⟩
      intro v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hv
      have hmem : π e a.1 a.2 ∈ slice (role e a.1).1 := hI₀W a ha
      obtain ⟨w, hw, hws⟩ := Finset.mem_image.mp hmem
      obtain ⟨hwW, hwf⟩ := Finset.mem_filter.mp hw
      have hw_eq : w = edgeEmbed role π e a := Prod.ext hwf hws
      exact hw_eq ▸ hwW
    have hpi := finiteLaw_pi_prob_forall_mem (fun _ : {e // e ∈ E} => μe) GoodE
      (fun e πe => ¬ LocalSuccess H' (We e) πe)
    have hprod_le : ∀ S : Finset {e // e ∈ E}, S ⊆ GoodE →
        ∏ e ∈ S, μe.prob (fun πe => ¬ LocalSuccess H' (We e) πe) ≤
          (Real.exp (-(m : ℝ))) ^ S.card := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        have haG : a ∈ GoodE := hS (Finset.mem_insert_self a S)
        have hstep : μe.prob (fun πe => ¬ LocalSuccess H' (We a) πe) ≤ Real.exp (-(m : ℝ)) := by
          apply hlocal (We a)
          intro α
          have hmemP : (role a α).1 ∈ GoodP := (Finset.mem_filter.mp haG).2 (role a α).2
          exact (Finset.mem_filter.mp hmemP).2
        exact mul_le_mul hstep (ih (fun x hx => hS (Finset.mem_insert_of_mem hx)))
          (Finset.prod_nonneg fun _ _ => FiniteLaw.prob_nonneg _ _) (Real.exp_pos _).le
    calc μ.prob (BadW W)
        ≤ μ.prob (fun π => ∀ e ∈ GoodE, ¬ LocalSuccess H' (We e) (π e)) := μ.prob_mono himp
      _ = ∏ e ∈ GoodE, μe.prob (fun πe => ¬ LocalSuccess H' (We e) πe) := by convert hpi
      _ ≤ (Real.exp (-(m : ℝ))) ^ GoodE.card := hprod_le GoodE subset_rfl
      _ = Real.exp (-((GoodE.card : ℝ) * (m : ℝ))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-2 * ((N * m : ℕ) : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hGE' : 2 * (N : ℝ) ≤ (GoodE.card : ℝ) := by exact_mod_cast hGE_card
          push_cast
          have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          nlinarith
  have hDenseCard : DenseW.card ≤ 2 ^ (N * m) := by
    calc DenseW.card ≤ (Finset.univ : Finset (Finset (Fin N × Fin m))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ (N * m) := by simp
  have hbase : (2 : ℝ) * Real.exp (-2) ≤ 2 / 3 := by
    have he2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) he2
  have hlt : μ.prob (fun π => ∃ W ∈ DenseW, BadW W π) < 1 := by
    calc μ.prob (fun π => ∃ W ∈ DenseW, BadW W π)
        ≤ ∑ W ∈ DenseW, μ.prob (BadW W) := finiteLaw_prob_exists_mem_le μ DenseW BadW
      _ ≤ ∑ _W ∈ DenseW, Real.exp (-2 * ((N * m : ℕ) : ℝ)) := Finset.sum_le_sum heach
      _ = (DenseW.card : ℝ) * Real.exp (-2 * ((N * m : ℕ) : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (N * m) * Real.exp (-2 * ((N * m : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hDenseCard) (Real.exp_pos _).le
      _ = ((2 : ℝ) * Real.exp (-2)) ^ (N * m) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      _ ≤ (2 / 3 : ℝ) ^ (N * m) := pow_le_pow_left₀ (by positivity) hbase (N * m)
      _ ≤ (2 / 3 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_pos hN hm)
      _ < 1 := by norm_num
  obtain ⟨π, hπ⟩ := finiteLaw_exists_not_of_prob_lt_one μ hlt
  let eFin : Fin (N * m) ≃ Fin N × Fin m := finProdFinEquiv.symm
  let G₀ := assembledGraph E role L π
  let G : SimpleGraph (Fin (N * m)) :=
    { Adj := fun a b => G₀.Adj (eFin a) (eFin b)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => G₀.loopless.irrefl (eFin a) h⟩ }
  refine ⟨G, ?_, ?_⟩
  · intro I hI
    have hI' : MIS G₀ (I.map eFin.toEmbedding) := (mis_map_equiv G eFin G₀ (fun _ _ => Iff.rfl) I).mp hI
    have hle := T05_assembled_misLower hN hm hE role L hfib hLmis hrm π _ hI'
    rwa [Finset.card_map] at hle
  · intro T hT
    by_contra hle
    push Not at hle
    let T' : Finset (Fin N × Fin m) := T.map eFin.toEmbedding
    have hT'c : T'.card = T.card := Finset.card_map _
    let W := T'ᶜ
    have hWc : (W.card : ℝ) = ((N * m : ℕ) : ℝ) - (T.card : ℝ) := by
      have h1 : W.card = N * m - T.card := by
        simp only [W, Finset.card_compl, Fintype.card_prod, Fintype.card_fin, hT'c]
      have h2 : T.card ≤ N * m := by simpa using Finset.card_le_univ T
      rw [h1, Nat.cast_sub h2]
    have hWmem : W ∈ DenseW := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    have hnotBad : ¬ BadW W π := fun hb => hπ ⟨W, hWmem, hb⟩
    simp only [BadW, not_not] at hnotBad
    obtain ⟨I', hI', hI'W⟩ := hnotBad
    let I : Finset (Fin (N * m)) := I'.map eFin.symm.toEmbedding
    have hIeq : I.map eFin.toEmbedding = I' := by ext v; simp [I]
    have hI : MIS G I := (mis_map_equiv G eFin G₀ (fun _ _ => Iff.rfl) I).mpr (hIeq ▸ hI')
    obtain ⟨x, hxI, hxT⟩ := hT I hI
    have hxI' : eFin x ∈ I' := hIeq ▸ Finset.mem_map_of_mem _ hxI
    have hxW : eFin x ∈ T'ᶜ := hI'W hxI'
    exact (Finset.mem_compl.mp hxW) (Finset.mem_map_of_mem _ hxT)

/-- T07: Integer-order witnesses for all `0 < c < 1`, from a fixed balanced amplification input. -/
theorem T07_threshold_witness
    (hO04 : ∀ c : ℝ, 0 < c → c < 1 →
      ∃ (δ : ℝ) (s : ℕ), 0 < δ ∧ 0 < s ∧
        ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
          Multipartite G s ∧ MISLower G (c * (n : ℝ)) ∧ TauLower G (δ * (n : ℝ))) :
    ∀ c : ℝ, 0 < c → c < 1 →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
        MISLower G (ε * (n : ℝ)) ∧ MISLower G 2 ∧ TauStrict G ((1 - c) * (n : ℝ)) := by
  obtain ⟨lam, s, hlam0, hlam1, hs, hEv⟩ := T01_fixed_input hO04
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hEv
  intro c hc hc1
  let ρ : ℝ := c / 2
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  obtain ⟨u, hu, hlocal⟩ := T03_local_avoid s lam ρ hs hlam0 hρ0 hρ1
  let k : ℕ := Fintype.card (BlowupFibre s u)
  have hk2 : 2 ≤ k := by
    have : k = s * (2 * u) := by simp [k]
    nlinarith
  obtain ⟨N, E, hN, hE⟩ := T04_incidence k ρ hk2 hρ0 hρ1
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine ⟨lam / (2 * (N : ℝ)), by positivity, ?_⟩
  let M₁ : ℕ := max 1 (max M₀ (max s ⌈2 / lam⌉₊))
  let N₀ : ℕ := max (N * M₁) (⌈2 * (N : ℝ) / c⌉₊ + 1)
  filter_upwards [eventually_ge_atTop N₀] with n hn
  let m : ℕ := n / N
  have hNM₁ : N * M₁ ≤ n := (le_max_left _ _).trans hn
  have hm_ge : M₁ ≤ m := (Nat.le_div_iff_mul_le hN).mpr (by rwa [mul_comm])
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm_ge
  have hmM₀ : M₀ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm_ge
  have hms : s ≤ m := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hm_ge
  have hm_lam2 : 2 ≤ lam * (m : ℝ) := by
    have h1 : ⌈2 / lam⌉₊ ≤ m :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hm_ge
    have h2 : 2 / lam ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    exact ((div_le_iff₀ hlam0).mp h2).trans_eq (mul_comm _ _)
  obtain ⟨H, hHmp, hHmis, hHtau⟩ := hM₀ m hmM₀
  obtain ⟨H', hpart, hH'mis, hH'tau⟩ := T02_balanced_pad H hms hHmp
  obtain ⟨G₁, hG₁mis, hG₁tau⟩ := T06_amplification hN hm1 hu hρ0 hlam1 H' hpart
    (hH'mis _ hHmis) (hlocal m hm_lam2 H' (hH'mis _ hHmis) (hH'tau _ hHtau)) E hE rfl
  have hNm_pos : 0 < N * m := Nat.mul_pos hN hm1
  have hNm_le : N * m ≤ n := Nat.mul_div_le n N
  obtain ⟨G, hGmis_tr, _, hGtau_tr, _⟩ := B03_pad_to_larger G₁ hNm_pos hNm_le
  refine ⟨G, ?_, hGmis_tr 2 (fun S hS => hm_lam2.trans (hG₁mis S hS)), ?_⟩
  · have hn_le : (n : ℝ) ≤ 2 * (N : ℝ) * (m : ℝ) := by
      have hlt : n < N * (m + 1) := Nat.lt_mul_div_succ n hN
      have hle_nat : n ≤ 2 * N * m := by nlinarith
      exact_mod_cast hle_nat
    have heps : lam / (2 * (N : ℝ)) * (n : ℝ) ≤ lam * (m : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
      nlinarith
    exact fun S hS => heps.trans (hGmis_tr _ hG₁mis S hS)
  · have hstrict_tau := (hGtau_tr _).mp hG₁tau
    have hn_big : 2 * (N : ℝ) / c < (n : ℝ) := by
      have h1 : ⌈2 * (N : ℝ) / c⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
      have h2 : 2 * (N : ℝ) / c ≤ (⌈2 * (N : ℝ) / c⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈2 * (N : ℝ) / c⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have hcn : 2 * (N : ℝ) < (n : ℝ) * c := (div_lt_iff₀ hc).mp hn_big
    have hNm_gt : (n : ℝ) - (N : ℝ) < ((N * m : ℕ) : ℝ) := by
      have hlt : n < N * m + N := by
        simpa [mul_add, mul_one] using Nat.lt_mul_div_succ n hN
      have hlt_r : (n : ℝ) < ((N * m : ℕ) : ℝ) + (N : ℝ) := by exact_mod_cast hlt
      linarith
    have htau_le : (1 - c) * (n : ℝ) ≤ (1 - ρ) * ((N * m : ℕ) : ℝ) := by
      have h1ρ : 0 ≤ 1 - ρ := by dsimp only [ρ]; linarith
      have hρeq : ρ = c / 2 := rfl
      nlinarith
    exact fun T hT => htau_le.trans_lt (hstrict_tau T hT)

/-- Full Part II of Erdős #611, proved completely conditional only on `O04`. -/
theorem R02_partII_of_O04
    (hO04 : ∀ c : ℝ, 0 < c → c < 1 →
      ∃ (δ : ℝ) (s : ℕ), 0 < δ ∧ 0 < s ∧
        ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
          Multipartite G s ∧ MISLower G (c * (n : ℝ)) ∧ TauLower G (δ * (n : ℝ))) :
    PartIITarget :=
  R02_theta_of_T07 (T07_threshold_witness hO04)

end

end JSP496
