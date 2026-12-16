module

public import JSP496.O04_LinearAllC
public import JSP496.Bridge
public import JSP496.T06_Threshold

@[expose] public section

/-!
# R03: Unconditional Closure of JSP-000496 (Erdős Problem #611)

Closes all root targets unconditionally against the locked target propositions
in `JSP496.Targets` (matching `FormalConjectures/ErdosProblems/611.lean` at
commit `2c4d229408b25c2df6e2ac43e42d3b95bfbf8d8a`, SHA-256
`2145e07edc51ae0ef7466b0e5635620240f11d51bd47af7f10a2beb56f6fe566`):

- `R01_strong : StrongPartITarget` (for every `0 < c < 1`, there exists `δ > 0`
  such that every sufficiently large `n` admits an `n`-vertex graph whose
  maximal cliques all have size `≥ c * n` and whose clique transversal number
  is `≥ δ * n`).
- `R01_neg : PartIAnswer` (logical negation of `erdos_611.parts.i`).
- `R02_theta : PartIITarget` (for every `0 < c < 1`,
  `cliqueThreshold c n =Θ[atTop] n`).

Additionally provides definitional-equality checks (`rfl`) against the verbatim
upstream statements of `erdos_611.parts.i` and `erdos_611.parts.ii`.
-/

namespace JSP496

open Filter
open scoped Asymptotics

/-- Strong Part I counterexample family for every fixed `0 < c < 1`. -/
theorem R01_strong : StrongPartITarget :=
  R01_strong_of_O04 O04_linear_all_c

/-- Disproof of the original Part I universal statement `erdos_611.parts.i`. -/
theorem R01_neg : PartIAnswer :=
  R01_neg_of_strong R01_strong

/-- Full Part II asymptotic threshold `cliqueThreshold c n =Θ[atTop] n`. -/
theorem R02_theta : PartIITarget :=
  R02_partII_of_O04 O04_linear_all_c

/-- Bundled unconditional closure of all three JSP-000496 root targets. -/
theorem erdos_611_all_targets :
    PartIAnswer ∧ StrongPartITarget ∧ PartIITarget :=
  ⟨R01_neg, R01_strong, R02_theta⟩

/-- Exact definitional match with the negated `erdos_611.parts.i` statement
    from `FormalConjectures/ErdosProblems/611.lean`. -/
theorem partI_matches_upstream :
    OriginalPartI =
      (∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
        AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
          (G.cliqueTransversalNumber : ℝ) ≤ ε * (n : ℝ)) := rfl

/-- Exact definitional match with `erdos_611.parts.ii` at answer `fun _ n => (n : ℝ)`. -/
theorem partII_matches_upstream :
    PartIITarget =
      (∀ c : ℝ, 0 < c → c < 1 →
        (fun n ↦ (cliqueThreshold c n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ))) := rfl

end JSP496
