import FL/Core/Potential
import Mathlib.Tactic.Linarith

namespace FL

open scoped BigOperators

/-- Abstract wrapper for ``Φ_{t+1} ≤ (1 - α) Φ_t + β`` style statements. -/
structure OneStepIneq {State Sample : Type _}
    [MeasurableSpace Sample]
    (prog : StochasticProgram State Sample) where
  potential : Potential State
  α β : ℝ
  stability : 0 ≤ α ∧ 0 ≤ β ∧ α ≤ 1
  bound : ∀ s,
    StochasticProgram.expected prog potential s ≤ (1 - α) * potential s + β

namespace OneStepIneq

variable {State Sample : Type _} [MeasurableSpace Sample]
variable {prog : StochasticProgram State Sample}

/-- Simple helper that rewrites the inequality for `t` in terms of `Φ`. -/
lemma rearrange (ineq : OneStepIneq (prog := prog)) (s : State) :
    StochasticProgram.expected prog ineq.potential s - ineq.β
      ≤ (1 - ineq.α) * ineq.potential s := by
  have := ineq.bound s
  have := sub_le_iff_le_add'.mpr this
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

end OneStepIneq

end FL
