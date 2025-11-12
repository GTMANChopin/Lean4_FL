import FL/Core/Iterate

namespace FL

variable {ι State : Type _}
variable [NormedAddCommGroup State] [NormedSpace ℝ State]

/-- Sequential/online FL variant that updates one client per round. -/
structure SequentialParams where
  schedule : Round → ι
  localUpdate : Round → State → ι → State

noncomputable def sequentialStep (params : SequentialParams (State := State) (ι := ι)) :
    ProgramStep (TimedState State) Unit where
  run := fun st _ =>
    let cid := params.schedule st.round
    { round := st.round + 1
      value := params.localUpdate st.round st.value cid }

end FL
