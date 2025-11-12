import FL/Core/Types
import Mathlib.MeasureTheory.Integral.Lebesgue

namespace FL

open MeasureTheory

variable {State E Sample : Type _}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace Sample]

/-- Unified wrapper for ``gradient + noise`` style estimators. -/
structure StochasticOracle where
  law : ProbabilityMeasure Sample
  estimate : State → Sample → E
  reference : State → E

namespace StochasticOracle

variable (𝒢 : StochasticOracle)

/-- Unbiasedness plus bounded variance. -/
structure UnbiasedVarianceBounded where
  σ2 : ℝ
  nonneg : 0 ≤ σ2
  unbiased : ∀ s, ∫ ω, 𝒢.estimate s ω ∂𝒢.law = 𝒢.reference s
  variance : ∀ s,
    ∫ ω, ‖𝒢.estimate s ω - 𝒢.reference s‖ ^ 2 ∂𝒢.law ≤ σ2

end StochasticOracle

/-- Captures data heterogeneity through a decomposition ``g_i = g + δ_i``. -/
structure Heterogeneity (ι : Type _) [DecidableEq ι]
    [Fintype ι] where
  deviations : ι → E → E
  avg_zero : ∀ x, (∑ i, deviations i x) = 0
  bounded : ∀ x, (∑ i, ‖deviations i x‖ ^ 2) ≤ (Fintype.card ι : ℝ) * ‖x‖ ^ 2

end FL
