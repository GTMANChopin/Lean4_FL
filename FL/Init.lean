import FL.Core.Types
import FL.Core.Potential
import FL.Core.Iterate
import FL.Assumptions.SmoothConvex
import FL.Assumptions.Noise
import FL.Sampling.Model
import FL.Sampling.Bernoulli
import FL.Sampling.FixedK
import FL.Inequalities.OneStep
import FL.Inequalities.GeomDecay
import FL.Inequalities.VarianceBounds
import FL.Algorithms.FedAvg
import FL.Algorithms.LocalSGD
import FL.Algorithms.SequentialFL
import FL.Theorems.FedAvg_StronglyConvex
import FL.Theorems.FedAvg_Nonconvex
import FL.Theorems.LocalSGD_Rates
import FL.Examples.Quadratic1D
import FL.Examples.EuclideanN

namespace FL

open scoped BigOperators

scoped notation "𝔼[" prog " ▷ " Φ " | " s "]" =>
  StochasticProgram.expected prog Φ s

end FL
