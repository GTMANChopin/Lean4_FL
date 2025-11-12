import FL/Core/Iterate
import FL/Sampling/Model

namespace FL

open scoped BigOperators

variable {ι State : Type _} [DecidableEq ι]
variable [NormedAddCommGroup State] [NormedSpace ℝ State]

/-- Parameters needed for a single FedAvg step. -/
structure FedAvgParams where
  localSteps : ℕ := 1
  stepSize : Round → ℝ
  localUpdate : Round → State → ι → State

/-- Execute one stochastic FedAvg communication round. -/
noncomputable def fedAvgStep (params : FedAvgParams (ι := ι) (State := State)) :
    ProgramStep (TimedState State) (ClientWeights ι) where
  run := fun st weights =>
    let updated := fun i => params.localUpdate st.round st.value i
    { round := st.round + 1
      value := weights.weightedSum updated }

@[simp] lemma fedAvgStep_round
    (params : FedAvgParams (ι := ι) (State := State))
    (st : TimedState State) (weights : ClientWeights ι) :
    (fedAvgStep (State := State) params st weights).round = st.round + 1 := rfl

end FL
