import FL/Theorems/FedAvg_StronglyConvex
import Mathlib.Data.Real.Pow

namespace FL
namespace Examples

/-- Potential gap for a normalized 1D quadratic. -/
def simpleGap (t : ℕ) : ℝ := (1 / 2 : ℝ) ^ t

lemma simpleGap_nonneg (t : ℕ) : 0 ≤ simpleGap t := by
  simpa [simpleGap] using pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t

lemma simpleGap_recurrence (t : ℕ) :
    simpleGap (t + 1) ≤ (1 - (1 / 2 : ℝ)) * simpleGap t + 0 := by
  simp [simpleGap, pow_succ, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

/-- Instance of the general linear-rate scenario. -/
def quadraticScenario : LinearRateScenario where
  seq := simpleGap
  α := 1 / 2
  β := 0
  hα_nonneg := by norm_num
  hα_le_one := by norm_num
  hβ_nonneg := by norm_num
  hinit := by simpa using simpleGap_nonneg 0
  recurrence := by
    intro t
    simpa using simpleGap_recurrence t

end Examples
end FL
