import FL/Inequalities/GeomDecay

namespace FL

/-- Data needed to derive a linear convergence envelope from a one-step inequality. -/
structure LinearRateScenario where
  seq : ℕ → ℝ
  α β : ℝ
  hα_nonneg : 0 ≤ α
  hα_le_one : α ≤ 1
  hβ_nonneg : 0 ≤ β
  hinit : 0 ≤ seq 0
  recurrence : ∀ t, seq (t + 1) ≤ (1 - α) * seq t + β

namespace LinearRateScenario

variable (scenario : LinearRateScenario)

lemma geom_bound :
    ∀ t,
      scenario.seq t ≤ (1 - scenario.α) ^ t * scenario.seq 0 +
        scenario.β * ∑ i in Finset.range t, (1 - scenario.α) ^ i :=
  geomDecay_bound scenario.hα_nonneg scenario.hα_le_one scenario.hβ_nonneg
    scenario.recurrence scenario.hinit

end LinearRateScenario

end FL
