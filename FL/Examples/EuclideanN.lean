import FL/Algorithms/FedAvg
import Mathlib.Data.Finset.Basic

namespace FL
namespace Examples

open scoped BigOperators

noncomputable def twoClientWeights : ClientWeights (Fin 2) where
  support := Finset.univ
  weight := fun _ => 1 / 2
  nonneg := by
    classical
    intro i _
    norm_num
  normalize := by
    classical
    simp [Finset.sum_const, Finset.card_fin, two_mul]

noncomputable def trivialFedAvg : FedAvgParams (ι := Fin 2) (State := Fin 2 → ℝ) :=
{ localSteps := 1
  stepSize := fun _ => 1
  localUpdate := fun _ model _ => model }

end Examples
end FL
