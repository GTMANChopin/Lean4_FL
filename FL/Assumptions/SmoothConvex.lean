import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.NormedSpace.OperatorNorm

namespace FL

open scoped RealInnerProductSpace

variable {E : Type _}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Abstract gradient oracle that we can attach smoothness/convexity hypotheses to. -/
structure GradientOracle where
  grad : E → E

namespace GradientOracle

/-- Lipschitz gradient (a.k.a. L-smoothness). -/
structure LSmooth (𝒪 : GradientOracle) where
  L : ℝ
  nonneg : 0 ≤ L
  lipschitz : ∀ x y, ‖𝒪.grad x - 𝒪.grad y‖ ≤ L * ‖x - y‖

/-- Strong convexity inequality stated via the oracle. -/
structure StrongConvex (𝒪 : GradientOracle) (f : E → ℝ) where
  μ : ℝ
  positive : 0 < μ
  inequality : ∀ x y,
    f y ≥ f x + ⟪𝒪.grad x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2

/-- Polyak-Łojasiewicz condition used for non-convex analysis. -/
structure PL (𝒪 : GradientOracle) (f : E → ℝ) where
  μ : ℝ
  positive : 0 < μ
  ref : ℝ
  inequality : ∀ x, (μ / 2) * ‖𝒪.grad x‖ ^ 2 ≤ f x - ref

end GradientOracle

/-- Bundle of assumptions frequently used for FedAvg-style proofs. -/
structure SmoothStrongConvex (f : E → ℝ) (
    𝒪 : GradientOracle) where
  smooth : 𝒪.LSmooth
  strong : 𝒪.StrongConvex f

end FL
