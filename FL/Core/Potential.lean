import FL/Core/Types
import Mathlib.Analysis.MeanInequalities

namespace FL

/-- Potential functions take states to a nonnegative real number. -/
structure Potential (State : Type _) where
  toFun : State → ℝ
  nonneg : ∀ s, 0 ≤ toFun s

namespace Potential

variable {State : Type _}

instance instFunLike : CoeFun (Potential State) (fun _ => State → ℝ) :=
  ⟨Potential.toFun⟩

@[simp] lemma coe_mk (Φ : State → ℝ) (h) (s : State) :
    (Potential.mk Φ h) s = Φ s := rfl

@[simp] lemma nonneg_eval (Φ : Potential State) (s : State) : 0 ≤ Φ s :=
  Φ.nonneg s

/-- Gap between two states measured by a potential. -/
def gap (Φ : Potential State) (s t : State) : ℝ := Φ s - Φ t

@[simp] lemma gap_self (Φ : Potential State) (s : State) : Φ.gap s s = 0 := by
  simp [gap]

/-- The one-step decrease inequality for a deterministic step. -/
def Decreases (Φ : Potential State) (step : State → State)
    (α β : ℝ) : Prop :=
  ∀ s, Φ (step s) ≤ (1 - α) * Φ s + β

/-- Stochastic counterpart stated with expectation. -/
def ExpectedDecreases (Φ : Potential State)
    {Sample : Type _} [MeasurableSpace Sample]
    (prog : StochasticProgram State Sample) (α β : ℝ) : Prop :=
  ∀ s, StochasticProgram.expected prog Φ s ≤ (1 - α) * Φ s + β

end Potential

end FL
