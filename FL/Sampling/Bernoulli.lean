import FL/Sampling/Model

namespace FL

open MeasureTheory

variable {ι Sample : Type _} [MeasurableSpace Sample]
variable [DecidableEq ι]

/-- Independent Bernoulli sampling described via inclusion probabilities. -/
structure BernoulliSampling extends SamplingModel ι Sample where
  inclusion : ι → ℝ
  bounded : ∀ i, 0 ≤ inclusion i ∧ inclusion i ≤ 1
  unbiased : ∀ i, SamplingModel.inclusionProb (model := toSamplingModel) i = inclusion i

end FL
