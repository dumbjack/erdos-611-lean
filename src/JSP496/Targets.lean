/- JSP-000496 / Erdős 611: proposition-only target contract.
   Definitions match FormalConjectures/ErdosProblems/611.lean verbatim
   at locked commit 2c4d229408b25c2df6e2ac43e42d3b95bfbf8d8a
   (SHA256 2145e07edc51ae0ef7466b0e5635620240f11d51bd47af7f10a2beb56f6fe566).
   Copyright 2026 The Formal Conjectures Authors; Apache-2.0.
   No theorem from the upstream question file is imported. -/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

open Filter
open scoped Asymptotics

namespace JSP496

def AllMaximalCliquesAtLeast {V : Type} (G : SimpleGraph V) (k : ℝ) : Prop :=
  ∀ s ∈ G.cliqueSizes, k ≤ (s : ℝ)

noncomputable def cliqueThreshold (c : ℝ) (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ G : SimpleGraph (Fin n), AllMaximalCliquesAtLeast G (k : ℝ) →
    (G.cliqueTransversalNumber : ℝ) < (1 - c) * (n : ℝ)}

def OriginalPartI : Prop :=
  ∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
      (G.cliqueTransversalNumber : ℝ) ≤ ε * (n : ℝ)

def PartIAnswer : Prop := ¬ OriginalPartI

def PartIIAnswer (_ : ℝ) (n : ℕ) : ℝ := (n : ℝ)

def PartIITarget : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 →
    (fun n ↦ (cliqueThreshold c n : ℝ)) =Θ[atTop] PartIIAnswer c

def StrongPartITarget : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) ∧
      δ * (n : ℝ) ≤ (G.cliqueTransversalNumber : ℝ)

end JSP496
