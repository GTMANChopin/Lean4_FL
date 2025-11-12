import FL/Inequalities/OneStep
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Basic

namespace FL

open scoped BigOperators

private lemma geom_sum_mul_add_one (a : ℝ) :
    ∀ t, a * ∑ i in Finset.range t, a ^ i + 1
        = ∑ i in Finset.range t, a ^ i + a ^ t := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
      simp [Finset.sum_range_succ, ih, pow_succ, mul_add, add_mul, add_comm,
        add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc]

/-- Convert a one-step affine recursion to a geometric-series envelope. -/
lemma geomDecay_bound {seq : ℕ → ℝ} {α β : ℝ}
    (hα : 0 ≤ α) (hα_le : α ≤ 1) (hβ : 0 ≤ β)
    (hrec : ∀ t, seq (t + 1) ≤ (1 - α) * seq t + β)
    (h0 : 0 ≤ seq 0) :
    ∀ t,
      seq t ≤ (1 - α) ^ t * seq 0 +
        β * ∑ i in Finset.range t, (1 - α) ^ i := by
  classical
  have hfactor : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  refine Nat.rec ?base ?step
  · simpa using (show seq 0 ≤ seq 0 by exact le_rfl)
  · intro t ih
    have bound := mul_le_mul_of_nonneg_left ih hfactor
    have hstep := calc
        seq (t + 1) ≤ (1 - α) * seq t + β := hrec t
        _ ≤ (1 - α) * ((1 - α) ^ t * seq 0 + β * ∑ i in Finset.range t, (1 - α) ^ i) + β :=
          add_le_add_right bound β
        _ = (1 - α) ^ (t + 1) * seq 0 +
              β * ((1 - α) * ∑ i in Finset.range t, (1 - α) ^ i + 1) := by
          have h₁ :
              (1 - α) * ((1 - α) ^ t * seq 0) =
                (1 - α) ^ (t + 1) * seq 0 := by
            simp [pow_succ, mul_comm, mul_left_comm, mul_assoc]
          have h₂ :
              (1 - α) * (β * ∑ i in Finset.range t, (1 - α) ^ i) =
                β * ((1 - α) * ∑ i in Finset.range t, (1 - α) ^ i) := by
            simp [mul_comm, mul_left_comm, mul_assoc]
          simp [h₁, h₂, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm,
            mul_assoc, right_distrib, left_distrib]
        _ = (1 - α) ^ (t + 1) * seq 0 +
              β * (∑ i in Finset.range (t + 1), (1 - α) ^ i) := by
          simpa [geom_sum_mul_add_one, add_comm, add_left_comm, add_assoc,
            mul_comm, mul_left_comm, mul_assoc]
    simpa [Nat.succ_eq_add_one] using hstep

end FL
