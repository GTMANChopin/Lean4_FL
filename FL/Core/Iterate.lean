import FL/Core/Types
import FL/Core/Potential
import Mathlib.Data.List.Basic

namespace FL

open scoped BigOperators

section Deterministic

variable {State : Type _}

/-- Explicit `Nat`-iterates of a deterministic function. -/
@[simp] def iterateStep (f : State → State) : ℕ → State → State
  | 0, s => s
  | n+1, s => iterateStep f n (f s)

lemma iterateStep_succ (f : State → State) (n : ℕ) (s : State) :
    iterateStep f (n + 1) s = iterateStep f n (f s) := rfl

lemma iterateStep_const (f : State → State) (s : State) :
    iterateStep f 0 s = s := rfl

end Deterministic

section Stochastic

variable {State Sample : Type _}

/-- Iterate a program over a concrete list of samples. -/
def iterateSamples (step : ProgramStep State Sample) :
    List Sample → State → State
  | [], s => s
  | ω :: tl, s => iterateSamples step tl (step s ω)

lemma iterateSamples_append (step : ProgramStep State Sample)
    (xs ys : List Sample) (s : State) :
    iterateSamples step (xs ++ ys) s =
      iterateSamples step ys (iterateSamples step xs s) := by
  induction xs generalizing s with
  | nil => simp [iterateSamples]
  | cons ω tl ih =>
      simp [iterateSamples, ih, List.cons_append]

end Stochastic

end FL
