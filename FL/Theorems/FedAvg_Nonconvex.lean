import Mathlib.Algebra.BigOperators.Basic

namespace FL

open scoped BigOperators

/-- Scenario for bounding averaged gradient norms in non-convex analysis. -/
structure NonconvexCesaroScenario where
  Φ : ℕ → ℝ
  gradSq : ℕ → ℝ
  η : ℕ → ℝ
  C : ℝ
  Φinf : ℝ
  hη_nonneg : ∀ t, 0 ≤ η t
  hΦ_lower : ∀ t, Φinf ≤ Φ t
  telescoping : ∀ T,
    ∑ t in Finset.range T, η t * gradSq t ≤
      Φ 0 - Φ T + C * ∑ t in Finset.range T, (η t) ^ 2

namespace NonconvexCesaroScenario

variable (scenario : NonconvexCesaroScenario)

/-- Simplified consequence that replaces `Φ T` by the global infimum surrogate. -/
lemma bounded_sum {T : ℕ} :
    ∑ t in Finset.range T, scenario.η t * scenario.gradSq t ≤
      scenario.Φ 0 - scenario.Φinf +
        scenario.C * ∑ t in Finset.range T, (scenario.η t) ^ 2 := by
  have := scenario.telescoping T
  have hineq : scenario.Φ 0 - scenario.Φ T ≤
      scenario.Φ 0 - scenario.Φinf :=
    sub_le_sub_left (scenario.hΦ_lower T) _
  exact this.trans <| add_le_add_right hineq _

end NonconvexCesaroScenario

end FL
