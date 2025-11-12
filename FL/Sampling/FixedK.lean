import FL/Sampling/Model

namespace FL

variable {ι Sample : Type _} [MeasurableSpace Sample]
variable [DecidableEq ι]

/-- Sampling without replacement with a fixed cohort size. -/
structure FixedKSampling extends SamplingModel ι Sample where
  K : ℕ
  nontrivial : 0 < K
  card_eq : ∀ ω, (toSamplingModel.select ω).card = K

end FL
