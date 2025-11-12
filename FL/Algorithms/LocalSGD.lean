import FL/Core/Iterate
import FL/Algorithms/FedAvg

namespace FL

variable {ι State : Type _} [DecidableEq ι]
variable [NormedAddCommGroup State] [NormedSpace ℝ State]

/-- Parameters for local SGD with `K` inner steps. -/
structure LocalSGDParams where
  innerSteps : ℕ
  singleStep : Round → State → ι → State

/-- Expand local SGD parameters into FedAvg compatible ones. -/
def LocalSGDParams.toFedAvg (params : LocalSGDParams (ι := ι) (State := State))
    (stepsize : Round → ℝ) : FedAvgParams (ι := ι) (State := State) :=
{ localSteps := params.innerSteps
  stepSize := stepsize
  localUpdate := fun t model client =>
    iterateStep (fun s => params.singleStep t s client) params.innerSteps model }

end FL
