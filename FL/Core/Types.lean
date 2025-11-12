import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Finset.Basic

namespace FL

open scoped BigOperators
open MeasureTheory

/-- Alias for the global communication round. -/
abbrev Round := ℕ

/-- Alias for client identifiers. We only assume decidability of equality. -/
abbrev ClientId := ℕ

/-- Basic timed state that records the current round along with the payload. -/
structure TimedState (State : Type _) where
  round : Round
  value : State
  deriving Repr

@[simp] lemma TimedState.eta {State} (s : TimedState State) :
    TimedState.mk s.round s.value = s := by cases s <;> simp

/-- Wrapper for the single-step transition of an iterative program. -/
structure ProgramStep (State Sample : Type _) where
  run : State → Sample → State

namespace ProgramStep

instance instFunLike (State Sample) : CoeFun (ProgramStep State Sample)
    (fun _ => State → Sample → State) := ⟨ProgramStep.run⟩

/-- Deterministic step with a trivial sample. -/
noncomputable def deterministic (f : State → State) : ProgramStep State Unit where
  run := fun s _ => f s

@[simp] lemma run_deterministic (f : State → State) (s : State) :
    (ProgramStep.deterministic f) s () = f s := rfl

end ProgramStep

/-- Stochastic program given by a probability law on samples. -/
structure StochasticProgram (State Sample : Type _) [MeasurableSpace Sample] where
  step : ProgramStep State Sample
  law : ProbabilityMeasure Sample

namespace StochasticProgram

variable {State Sample : Type _} [MeasurableSpace Sample]
variable (prog : StochasticProgram State Sample)

/-- One-step expectation of a scalar observable. -/
noncomputable def expected (Φ : State → ℝ) (s : State) : ℝ :=
  ∫ ω, Φ (prog.step s ω) ∂prog.law

end StochasticProgram

/-- Abstract description of a client weighting rule. -/
structure ClientWeights (ι : Type _) [DecidableEq ι] where
  support : Finset ι
  weight : ι → ℝ
  nonneg : ∀ ⦃i⦄, i ∈ support → 0 ≤ weight i
  normalize : support.sum weight = 1

namespace ClientWeights

variable {ι : Type _} [DecidableEq ι]

/-- Weighted sum of vectors indexed by clients. -/
noncomputable def weightedSum {E : Type _} [AddCommMonoid E] [Module ℝ E]
    (w : ClientWeights ι) (f : ι → E) : E :=
  w.support.sum fun i => w.weight i • f i

/-- Scalar average is a specialization of `weightedSum`. -/
noncomputable def average (w : ClientWeights ι) (f : ι → ℝ) : ℝ :=
  w.weightedSum f

@[simp] lemma weightedSum_const {E : Type _} [AddCommMonoid E] [Module ℝ E]
    (w : ClientWeights ι) (x : E) :
    w.weightedSum (fun _ => x) = x := by
  classical
  have hsum :
      ∀ s : Finset ι,
        s.sum (fun i => w.weight i • x) =
          (s.sum fun i => w.weight i) • x := by
    intro s
    refine Finset.induction_on s ?base ?step
    · simp
    · intro i s hi ih
      simp [hi, ih, add_comm, add_left_comm, add_assoc, add_smul]
  have hw : (w.support.sum fun i => w.weight i) = 1 := by
    simpa using w.normalize
  have hsupport := hsum w.support
  calc
    w.weightedSum (fun _ => x)
        = (w.support.sum fun i => w.weight i) • x := by
          simpa [weightedSum] using hsupport
    _ = x := by simpa [hw]

@[simp] lemma average_const (w : ClientWeights ι) (c : ℝ) :
    w.average (fun _ => c) = c := by
  simpa [ClientWeights.average, ClientWeights.weightedSum] using
    w.weightedSum_const c

end ClientWeights

/-- A generic FL configuration that records the ambient model space and step-size schedule. -/
structure FLConfig (State : Type _) where
  stepSize : Round → ℝ
  init : State

end FL
