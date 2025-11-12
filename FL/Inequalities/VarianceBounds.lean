import FL/Assumptions/Noise
import FL/Sampling/Model

namespace FL

open scoped BigOperators

/-- Variance certificate used to plug into multi-step bounds. -/
structure VarianceBound {State E Sample : Type _}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Sample]
    (oracle : StochasticOracle (State := State) (E := E) (Sample := Sample)) where
  C : ℝ
  nonneg : 0 ≤ C
  bound : ∀ s,
    ∫ ω, ‖oracle.estimate s ω - oracle.reference s‖ ^ 2 ∂oracle.law ≤ C

/-- Combine variance bounds with sampling inclusion probabilities. -/
def aggregatedBound {ι State E Sample : Type _}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Sample]
    [DecidableEq ι]
    (weights : ClientWeights ι)
    (models : ι → StochasticOracle (State := State) (E := E) (Sample := Sample)) :=
  ∀ s, ∀ i ∈ weights.support,
    ∫ ω, ‖models i .estimate s ω - models i .reference s‖ ^ 2 ∂(models i).law <
      weights.weight i ^ 2

end FL
