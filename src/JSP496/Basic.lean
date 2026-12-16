module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Abel

@[expose] public section

/- Independent, placeholder-free core definitions and lemmas for JSP-000496 (Erdős 611). -/
namespace JSP496

open scoped BigOperators
open Filter

def Indep {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

def MIS {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  Indep G S ∧ ∀ v : V, v ∉ S → ∃ u ∈ S, G.Adj u v

def Hits {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ S : Finset V, MIS G S → ∃ v, v ∈ S ∧ v ∈ T

def MISLower {V : Type*} (G : SimpleGraph V) (r : ℝ) : Prop :=
  ∀ S : Finset V, MIS G S → r ≤ (S.card : ℝ)

def TauLower {V : Type*} (G : SimpleGraph V) (r : ℝ) : Prop :=
  ∀ T : Finset V, Hits G T → r ≤ (T.card : ℝ)

def TauStrict {V : Type*} (G : SimpleGraph V) (r : ℝ) : Prop :=
  ∀ T : Finset V, Hits G T → r < (T.card : ℝ)

def Multipartite {V : Type*} (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∃ col : V → Fin s, ∀ u v, G.Adj u v → col u ≠ col v

noncomputable def hitWeight {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ) : ℝ := by
  classical
  exact ∑ T : Finset (Fin n),
    if Hits G T then p ^ T.card * (1 - p) ^ (n - T.card) else 0

structure LeafGuard (b n : ℕ) where
  graph : SimpleGraph (Fin n)
  leaves : Finset (Fin n)
  color : Fin n → Fin b

def LeafGuard.leafColor {b n : ℕ} (F : LeafGuard b n) (j : Fin b) : Finset (Fin n) :=
  F.leaves.filter fun v => F.color v = j

def LeafGuard.guardColor {b n : ℕ} (F : LeafGuard b n) (j : Fin b) : Finset (Fin n) :=
  Finset.univ.filter fun v => v ∉ F.leaves ∧ F.color v = j

def LeafGuard.Valid {b n : ℕ} (F : LeafGuard b n) : Prop :=
  Indep F.graph F.leaves ∧
  (∀ j, Indep F.graph (F.guardColor j)) ∧
  (∀ u v, u ∉ F.leaves → v ∈ F.leaves → F.graph.Adj u v → F.color u = F.color v)

noncomputable def LeafGuard.dominated {b n : ℕ} (F : LeafGuard b n)
    (I : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact F.leaves.filter fun v => ∃ u ∈ I, F.graph.Adj u v

def LeafGuard.CoverBound {b n : ℕ} (F : LeafGuard b n) (r : ℝ) : Prop :=
  ∀ I : Finset (Fin n), Indep F.graph I →
    (∀ u ∈ I, u ∉ F.leaves) → ((F.dominated I).card : ℝ) ≤ r

theorem indep_mono {V : Type*} {G : SimpleGraph V} {S T : Finset V}
    (hT : Indep G T) (hST : S ⊆ T) : Indep G S :=
  fun u hu v hv => hT u (hST hu) v (hST hv)

theorem indep_empty {V : Type*} (G : SimpleGraph V) : Indep G ∅ := by
  simp [Indep]

theorem indep_singleton {V : Type*} (G : SimpleGraph V) (v : V) : Indep G {v} := by
  intro a ha b hb
  simp only [Finset.mem_singleton] at ha hb
  subst ha; subst hb
  exact G.loopless.irrefl _

theorem hits_mono {V : Type*} {G : SimpleGraph V} {T T' : Finset V}
    (hT : Hits G T) (hsub : T ⊆ T') : Hits G T' := by
  intro S hS
  obtain ⟨v, hvS, hvT⟩ := hT S hS
  exact ⟨v, hvS, hsub hvT⟩

theorem not_hits_of_disjoint_mis {V : Type*} {G : SimpleGraph V} {S T : Finset V}
    (hS : MIS G S) (hdisj : Disjoint S T) : ¬ Hits G T := by
  intro hT
  obtain ⟨v, hvS, hvT⟩ := hT S hS
  exact Finset.disjoint_left.mp hdisj hvS hvT

theorem B01_mis_iff_maximal {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    MIS G S ↔ Indep G S ∧ ∀ T : Finset V, Indep G T → S ⊆ T → T = S := by
  classical
  constructor
  · rintro ⟨hI, hD⟩
    refine ⟨hI, ?_⟩
    intro T hT hST
    apply Finset.Subset.antisymm ?_ hST
    intro v hv
    by_contra hvS
    obtain ⟨u, hu, huv⟩ := hD v hvS
    exact hT u (hST hu) v hv huv
  · rintro ⟨hI, hM⟩
    refine ⟨hI, ?_⟩
    intro v hv
    by_contra h
    have hnot : ∀ u ∈ S, ¬ G.Adj u v := fun u hu huv => h ⟨u, hu, huv⟩
    have hi : Indep G (insert v S) := by
      intro u hu w hw
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact G.loopless.irrefl _
        · exact fun hadj => hnot w hw' hadj.symm
      · rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hnot u hu'
        · exact hI u hu' w hw'
    have he := hM (insert v S) hi (Finset.subset_insert v S)
    exact hv (he ▸ Finset.mem_insert_self v S)

theorem exists_mis_superset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) (hS : Indep G S) :
    ∃ M : Finset V, S ⊆ M ∧ MIS G M := by
  classical
  let F : Finset (Finset V) := Finset.univ.filter fun T => Indep G T ∧ S ⊆ T
  have hF : F.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, subset_rfl⟩⟩
  obtain ⟨M, hMF, hMmax⟩ := Finset.exists_maximal hF
  have hM := (Finset.mem_filter.mp hMF).2
  refine ⟨M, hM.2, (B01_mis_iff_maximal G M).mpr ⟨hM.1, ?_⟩⟩
  intro T hT hMT
  have hTF : T ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, hM.2.trans hMT⟩
  exact Finset.Subset.antisymm (hMmax hTF hMT) hMT

/-- If `U` is independent and has a vertex of `V` outside `U` with no neighbor in `U`,
    the undominated vertices of any `MIS` outside `U` must belong to it; in particular,
    in a `LeafGuard`, every leaf undominated by `I ⊆ guards` lies in any `MIS` extending `I`. -/
theorem mem_mis_of_no_adj {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hS : MIS G S) {v : V} (h : ∀ u ∈ S, ¬ G.Adj u v) : v ∈ S := by
  by_contra hv
  obtain ⟨u, hu, huv⟩ := hS.2 v hv
  exact h u hu huv

/-- Transporting `MIS`, `MISLower`, `TauLower`, `TauStrict`, `Multipartite` along a graph equiv. -/
theorem mis_map_equiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W)
    (G' : SimpleGraph W) (he : ∀ u v, G'.Adj (e u) (e v) ↔ G.Adj u v)
    (S : Finset V) :
    MIS G S ↔ MIS G' (S.map e.toEmbedding) := by
  constructor
  · rintro ⟨hI, hD⟩
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
      exact hI u hu v hv ((he u v).mp hxy)
    · intro w hw
      have hv : e.symm w ∉ S := fun h => hw (Finset.mem_map.mpr ⟨e.symm w, h, by simp⟩)
      obtain ⟨u, hu, huv⟩ := hD (e.symm w) hv
      refine ⟨e u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, ?_⟩
      simpa using (he u (e.symm w)).mpr huv
  · rintro ⟨hI, hD⟩
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      exact hI (e u) (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
        (e v) (Finset.mem_map.mpr ⟨v, hv, rfl⟩) ((he u v).mpr huv)
    · intro v hv
      have hw : e v ∉ S.map e.toEmbedding := by
        intro h
        obtain ⟨u, hu, huv⟩ := Finset.mem_map.mp h
        exact hv (e.injective huv ▸ hu)
      obtain ⟨x, hx, hxv⟩ := hD (e v) hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      exact ⟨u, hu, (he u v).mp hxv⟩

theorem G04_color_lock {J C A : Type*} (place : A → J) (color : A → C)
    (active : A → Prop)
    (h : ∀ x y, active x → active y → color x ≠ color y → place x = place y)
    (hm : ∃ x y, active x ∧ active y ∧ color x ≠ color y) :
    ∃ j : J, ∀ x, active x → place x = j := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hm
  refine ⟨place x, ?_⟩
  intro z hz
  by_cases hzx : color z = color x
  · have hzy : color z ≠ color y := by simpa [hzx] using hxy
    exact (h z y hz hy hzy).trans (h x y hx hy hxy).symm
  · exact h z x hz hx hzx

theorem P01_finite_union {Ω J : Type*} [Fintype Ω] [Fintype J]
    [DecidableEq Ω] (E : J → Finset Ω) :
    (Finset.univ.biUnion E).card ≤ ∑ j : J, (E j).card :=
  Finset.card_biUnion_le

noncomputable def shiftWord {r ℓ : ℕ} (B : Finset (Fin r))
    (y : Fin r → ZMod ℓ) (j : ZMod ℓ) : Fin r → ZMod ℓ :=
  fun i => if i ∈ B then y i + j else y i

theorem O03_shift_support {r ℓ : ℕ} [NeZero ℓ] (B : Finset (Fin r))
    (y : Fin r → ZMod ℓ) (j j' : ZMod ℓ) :
    (Finset.univ.filter fun i : Fin r => shiftWord B y j i ≠ shiftWord B y j' i) ⊆ B := by
  intro i hi
  by_contra hn
  exact (Finset.mem_filter.mp hi).2 (by simp [shiftWord, hn])

theorem O03_every_label_on_mask {r ℓ : ℕ} [NeZero ℓ] (B : Finset (Fin r))
    (y : Fin r → ZMod ℓ) (i : Fin r) (hi : i ∈ B) :
    Function.Bijective (fun j : ZMod ℓ => shiftWord B y j i) := by
  constructor
  · intro a b hab
    simpa [shiftWord, hi] using hab
  · intro a
    refine ⟨a - y i, ?_⟩
    simp only [shiftWord, hi, ite_true]
    abel

theorem O03_disjoint_tuples {r ℓ : ℕ} [NeZero ℓ] (B : Finset (Fin r))
    (j : ZMod ℓ) :
    Function.Bijective (fun y : Fin r → ZMod ℓ => shiftWord B y j) := by
  constructor
  · intro a b hab
    funext i
    have h := congrFun hab i
    by_cases hi : i ∈ B
    · simpa [shiftWord, hi] using h
    · simpa [shiftWord, hi] using h
  · intro y
    refine ⟨fun i => if i ∈ B then y i - j else y i, ?_⟩
    funext i
    by_cases hi : i ∈ B <;> simp [shiftWord, hi]

theorem T01_fixed_input
    (h : ∀ c : ℝ, 0 < c → c < 1 →
      ∃ (δ : ℝ) (s : ℕ), 0 < δ ∧ 0 < s ∧
        ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
          Multipartite G s ∧ MISLower G (c * (n : ℝ)) ∧ TauLower G (δ * (n : ℝ))) :
    ∃ (lam : ℝ) (s : ℕ), 0 < lam ∧ lam < 1 ∧ 0 < s ∧
      ∀ᶠ m : ℕ in atTop, ∃ H : SimpleGraph (Fin m),
        Multipartite H s ∧ MISLower H (lam * (m : ℝ)) ∧ TauLower H (lam * (m : ℝ)) := by
  obtain ⟨δ, s, hδ, hs, hEv⟩ := h (1 / 2) (by norm_num) (by norm_num)
  refine ⟨min (1 / 2) δ, s, lt_min (by norm_num) hδ,
    (min_le_left (1 / 2) δ).trans_lt (by norm_num), hs, ?_⟩
  filter_upwards [hEv] with m hm
  obtain ⟨H, hp, hi, ht⟩ := hm
  refine ⟨H, hp, ?_, ?_⟩
  · intro S hS
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hi S hS)
  · intro T hT
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (ht T hT)

end JSP496
