/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.MarkovChain.BatchMeans
import TauCeti.Probability.MarkovChain.BatchMeans.ConfidenceInterval
import TauCeti.Probability.MarkovChain.Examples.TwoState.AsymptoticVariance

/-!
# Examples: the batch-means estimator

* On the path `0, 1, 1, 1, …` with values `f 0 = 0`, `f 1 = 1`, two batches of length two have
  means `1/2` and `1`, and the estimator is `1/4`.
* Along a path on which `f` alternates between two values, as for the chain that exchanges two
  states, all batches of even length have the same mean and the estimator is `0`. This is the
  asymptotic variance of that chain, which is irreducible but periodic.
* For the two-state chain that leaves `false` with probability `p ∈ (0, 1]` and `true` with
  probability `q ∈ (0, 1]`, the estimator converges in probability to
  `p q (2 - p - q) / (p + q) ^ 3` for the indicator of `false`. If `p` and `q` are not both `1`, the
  batch-means interval for the stationary probability `q / (p + q)` of `false` has asymptotically
  the coverage of the Gaussian law.
* For a constant function the asymptotic variance is `0` and the interval of every half-width
  contains the mean. For `z = 0` its coverage is `1`, and the Gaussian mass of `{0}` is `0`. So a
  positive asymptotic variance is needed in
  `TauCeti.Probability.tendsto_measureReal_abs_sub_le_mul_sqrt`.
-/

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Topology

namespace TauCeti.Examples.BatchMeans

example : batchMeansVariance (fun x : ℝ ↦ x) 2 2 (fun j ↦ if j = 0 then 0 else 1) = 1 / 4 := by
  rw [batchMeansVariance_eq_div_mul_sum]
  norm_num [sum_range_succ]

-- Batches of even length of an alternating sequence have equal means.
example (u v : ℝ) (a b : ℕ) :
    batchMeansVariance (fun x : ℝ ↦ x) a (2 * b) (fun j ↦ if Even j then u else v) = 0 := by
  have h (k : ℕ) :
      ∑ i ∈ range (2 * b), (if Even (k * (2 * b) + i) then u else v) = b * (u + v) := by
    simp only [Nat.even_add, (even_two_mul b).mul_left k, true_iff]
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih]
      simp
      ring
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact batchMeansVariance_of_le_one _ zero_le_one _ _
  rw [batchMeansVariance_eq_div_mul_sum]
  simp only [h, sum_const, card_range, nsmul_eq_mul]
  have ha' : (a : ℝ) ≠ 0 := by positivity
  simp [mul_div_cancel_left₀ _ ha']

-- The two-state chain, for the indicator of `false` and any growth of the two sequences.
example {p q : unitInterval} (hp : p ≠ 0) (hq : q ≠ 0) (ν : Measure Bool) [IsProbabilityMeasure ν]
    {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    TendstoInMeasure (markovChainLaw ν (twoStateChain p q))
      (fun i ω ↦ batchMeansVariance (fun x ↦ bif x then 0 else 1) (a i) (b i) ω) atTop
      fun _ ↦ p * q * (2 - p - q) / (p + q) ^ 3 := by
  have := (twoStateChain_isIrreducible_iff p q).2 ⟨hp, hq⟩
  simpa using tendstoInMeasure_batchMeansVariance (twoStateChain_invariant_twoStateEquilibrium p q)
    ν (fun x ↦ bif x then 0 else 1) ha hb

-- The confidence interval for the stationary probability of `false`.
example {p q : unitInterval} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : (p : ℝ) + q < 2) (ν : Measure Bool)
    [IsProbabilityMeasure ν] {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop atTop) (z : ℝ) :
    Tendsto (fun i ↦ (markovChainLaw ν (twoStateChain p q)).real
      {ω | |((a i * b i : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (a i * b i), (bif ω j then 0 else 1) -
          ∫ x, (bif x then 0 else 1) ∂twoStateEquilibrium p q| ≤
        z * √(batchMeansVariance (fun x ↦ bif x then 0 else 1) (a i) (b i) ω / (a i * b i : ℕ))})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Icc (-z) z))) := by
  have := (twoStateChain_isIrreducible_iff p q).2 ⟨hp, hq⟩
  have hp' := unitInterval.pos_iff_ne_zero.2 hp
  have hq' := unitInterval.pos_iff_ne_zero.2 hq
  refine tendsto_measureReal_abs_sub_le_mul_sqrt (twoStateChain_invariant_twoStateEquilibrium p q)
    ν (fun x ↦ bif x then 0 else 1) ?_ ha hb z
  rw [twoStateChain_asymptoticVariance]
  have : (0 : ℝ) < 2 - p - q := by linarith
  have hp0 : (0 : ℝ) < p := hp'
  have hq0 : (0 : ℝ) < q := hq'
  simp only [Bool.cond_false, Bool.cond_true]
  positivity

-- Without a positive asymptotic variance the coverage is not the Gaussian one.
example (ν : Measure Bool) [IsProbabilityMeasure ν] (c : ℝ) (p q : unitInterval) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (markovChainLaw ν (twoStateChain p q)).real
        {ω | |((a * b : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (a * b), (fun _ : Bool ↦ c) (ω j) -
            ∫ _, c ∂twoStateEquilibrium p q| ≤
          0 * √(batchMeansVariance (fun _ : Bool ↦ c) a b ω / (a * b : ℕ))} = 1 ∧
      (gaussianReal 0 1).real (Set.Icc (-0) 0) = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have h : ((a : ℝ) * b) ≠ 0 := by positivity
  constructor
  · rw [integral_const, probReal_univ, one_smul]
    simp [-mul_inv_rev, ← mul_assoc, inv_mul_cancel₀ h]
  · simp [measureReal_def]

end TauCeti.Examples.BatchMeans
