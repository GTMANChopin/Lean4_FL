import FL/Algorithms/LocalSGD
import FL/Theorems/FedAvg_StronglyConvex

namespace FL

variable {ι State : Type _} [DecidableEq ι]
variable [NormedAddCommGroup State] [NormedSpace ℝ State]

/-- Packaging of local-SGD specific parameters together with the linear-rate scenario. -/
structure LocalSGDScenario where
  params : LocalSGDParams (ι := ι) (State := State)
  stepsize : Round → ℝ
  rate : LinearRateScenario

end FL
