/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.MarkovChain.BatchMeans
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.CentralLimitTheorem.ConfidenceInterval
import TauCeti.Probability.CentralLimitTheorem.Gordin.Basic

/-!
# The batch-means confidence interval

Let `X` be a finite irreducible Markov chain with stationary law `π`, started from any law, and let
`A n = n⁻¹ ∑_{j < n} f (X j)` be the average of an observable `f` along the chain. The batch-means
estimator `σ̂² = batchMeansVariance f a b` of the asymptotic variance, from `a` batches of length
`b`, gives the error bar `√(σ̂² / n)` of `A n`, with `n = a b`. This file proves that the interval
`A n ± z √(σ̂² / n)` covers the mean `∫ f dπ` with asymptotic probability `N(0, 1) ([-z, z])`, when
`a → ∞` and `b → ∞`. For `z = 1.96` this is about `0.95`.

The asymptotic variance must be positive. For the chain that exchanges two states and the indicator
of one of them it is `0`; batches of even length have equal means, so that the interval is the point
`1 / 2`, which is the mean, and the probability is `1` for every `z ≥ 0`.

## Main results

* `TauCeti.Probability.tendsto_measureReal_abs_sub_le_mul_sqrt`: the asymptotic coverage of the
  batch-means confidence interval.

## References

* J. M. Flegal, G. L. Jones, *Batch means and spectral variance estimators in Markov chain Monte
  Carlo*, Annals of Statistics 38 (2010), 1034–1070, arXiv:0811.1729, equation (11), for the
  interval, with a quantile of Student's law in place of `z`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology

namespace TauCeti.Probability

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] [Kernel.IsIrreducible Measure.count κ] {π : Measure S}
  [IsProbabilityMeasure π] {a b : ℕ → ℕ}

/-- **The batch-means confidence interval.** For a finite irreducible Markov chain with stationary
law `π`, started from any law `ν`, and a function `f` with positive asymptotic variance, let `A` be
the average of `f` over the first `n = a i * b i` states and `σ̂²` the batch-means estimator from
`a i` batches of length `b i`. If `a i → ∞` and `b i → ∞`, the probability that
`|A - ∫ f dπ| ≤ z √(σ̂² / n)` converges to the mass of `[-z, z]` under `N(0, 1)`, for every real
`z`. -/
theorem tendsto_measureReal_abs_sub_le_mul_sqrt (hπ : κ.Invariant π) (ν : Measure S)
    [IsProbabilityMeasure ν] (f : S → ℝ) (hσ : 0 < κ.asymptoticVariance π f)
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) (z : ℝ) :
    Tendsto (fun i ↦ (markovChainLaw ν κ).real
      {ω | |((a i * b i : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (a i * b i), f (ω j) - ∫ x, f x ∂π| ≤
        z * √(batchMeansVariance f (a i) (b i) ω / (a i * b i : ℕ))}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-z) z))) := by
  have hT := (hπ.tendstoInDistribution_markovChainLaw ν f
    (Z := id) (μ' := gaussianReal 0 _) HasLaw.id).comp_tendsto (ha.atTop_mul_atTop₀ hb)
  have hV := tendstoInMeasure_batchMeansVariance hπ ν f ha hb
  rw [← Real.coe_toNNReal _ hσ.le] at hV
  refine (hT.tendsto_measureReal_abs_le_mul_sqrt HasLaw.id (Real.toNNReal_pos.2 hσ).ne' hV
    (fun i ↦ (measurable_batchMeansVariance (.of_discrete) _ _).aemeasurable) z).congr' ?_
  filter_upwards [ha.eventually_ge_atTop 1, hb.eventually_ge_atTop 1] with i hai hbi
  -- Multiply both sides of the inequality by `√n`.
  congr 1
  ext ω
  have hn : (0 : ℝ) < (a i * b i : ℕ) := by exact_mod_cast Nat.mul_pos hai hbi
  have hs := Real.sqrt_pos.2 hn
  have hsum : (√(a i * b i : ℕ))⁻¹ * ∑ j ∈ range (a i * b i), (f (ω j) - ∫ y, f y ∂π) =
      √(a i * b i : ℕ) *
        (((a i * b i : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (a i * b i), f (ω j) - ∫ x, f x ∂π) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
    rw [Real.sq_sqrt hn.le]
  simp only [Set.mem_ofPred_eq]
  rw [hsum, abs_mul, abs_of_pos hs, Real.sqrt_div (batchMeansVariance_nonneg _ _ _ _),
    ← mul_div_assoc, le_div_iff₀ hs, mul_comm]

end TauCeti.Probability
