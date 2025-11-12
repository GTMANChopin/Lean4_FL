import FL/Core/Types
import Mathlib.MeasureTheory.ProbabilityMeasure

namespace FL

open MeasureTheory

variable {ι Sample : Type _} [MeasurableSpace Sample]

/-- Abstract sampling model that returns a finite set of participating clients. -/
structure SamplingModel (ι Sample : Type _) [MeasurableSpace Sample] where
  law : ProbabilityMeasure Sample
  select : Sample → Finset ι

namespace SamplingModel

variable (model : SamplingModel ι Sample)
variable [DecidableEq ι]

/-- Inclusion probability of a client. -/
noncomputable def inclusionProb (i : ι) : ℝ :=
  (model.law {ω | i ∈ model.select ω}).toReal

end SamplingModel

end FL
