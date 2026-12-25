/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ExponentialIntegrators.ExponentialRK2
public import TauCeti.Examples.Analysis.ODE.ExponentialIntegrators.EvolutionFamily

/-!
# The global error of the second-order exponential Runge–Kutta method

Checks for `TauCeti.ExponentialIntegrators.IsMildSolutionOn.norm_sub_oneStepSeq_expRK2Increment_le`.

* **Heun's method.** For `U t s = 1` and `b = 1` the bound is one for Heun's method, with the factor
  `exp (L (1 + hmax L / 2) (t_n - a))` and the constant `M₃ / 12 + L M₂ / 4`
  (`TauCeti.Examples.ExponentialIntegrators.norm_sub_oneStepSeq_heun_le`). These are the constants
  of `TauCeti.ButcherTableau.heun_error_le`, whose bound with `gronwallBound` is smaller, since
  `(e^(K τ) - 1) / K ≤ τ e^(K τ)`.
* **A stiff linear part.** For `x' = -K x + t²` with `K ≥ 0`, the error of the method started on the
  solution is at most `hmax² t_n / 6`, for every `K`
  (`TauCeti.Examples.ExponentialIntegrators.norm_sub_oneStepSeq_expRK2Increment_sq_le`).
* **The constant is attained.** For `K = 0` and constant steps `h`, the solution `t³ / 3` and the
  method differ by exactly `h² t_n / 6` after every number of steps
  (`TauCeti.Examples.ExponentialIntegrators.norm_sub_oneStepSeq_expRK2Increment_sq_eq`).
-/

public section

open Set MeasureTheory
open scoped NNReal

noncomputable section

namespace TauCeti.Examples.ExponentialIntegrators

open TauCeti.ExponentialIntegrators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The global error bound for Heun's method: the case `U t s = 1`, `b = 1`, with `M = B = 1` and
`ω = 0`. `TauCeti.ButcherTableau.heun_error_le` has the same constants and a smaller bound. -/
theorem norm_sub_oneStepSeq_heun_le {F : ℝ → E → E} {x : ℝ → E} {a c hmax : ℝ}
    {L M₂ M₃ : ℝ≥0} {g' : ℝ → E}
    (hx : IsMildSolutionOn (fun _ _ ↦ (1 : E →L[ℝ] E)) (fun _ ↦ 1) F x a c)
    (hF : ∀ r ∈ Icc a c, LipschitzWith L (F r))
    (hg : LipschitzOnWith M₂ (fun r ↦ F r (x r)) (Icc a c))
    (hg' : ∀ r ∈ Icc a c, HasDerivWithinAt (fun r ↦ F r (x r)) (g' r) (Icc a c) r)
    (hM₃ : LipschitzOnWith M₃ g' (Icc a c))
    {h : ℕ → ℝ} {N : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax) (hN : meshNode a h N ≤ c)
    (y₀ : E) {n : ℕ} (hn : n ≤ N) :
    ‖x (meshNode a h n) - oneStepSeq (ButcherTableau.heun.increment F) a h y₀ n‖ ≤
      Real.exp (L * (1 + hmax * L / 2) * (meshNode a h n - a)) *
        (‖x a - y₀‖ + (M₃ / 12 + L * M₂ / 4) * hmax ^ 2 * (meshNode a h n - a)) := by
  have := hx.completeSpace
  rw [← oneStepSeq_expRK2Increment_one]
  refine (hx.norm_sub_oneStepSeq_expRK2Increment_le isEvolutionFamily_one hasGrowthBound_one le_rfl
    intervalIntegrable_const (B := 1) (by simp) hF hg hg' hM₃ hh hN y₀ hn).trans_eq ?_
  simp only [zero_mul, Real.exp_zero, one_mul, mul_one, zero_add]
  ring_nf

/-- For the stiff equation `x' = -K x + t²`, `K ≥ 0`, and the method started on the solution, the
error is at most `hmax² t_n / 6`. The bound is the same for every `K`. -/
theorem norm_sub_oneStepSeq_expRK2Increment_sq_le {K c hmax : ℝ} (hK : 0 ≤ K) {x : ℝ → ℝ}
    (hx : IsMildSolutionOn (fun t s ↦ NormedSpace.exp ((t - s) • (-K) • (1 : ℝ →L[ℝ] ℝ)))
      (fun _ ↦ 1) (fun t _ ↦ t ^ 2) x 0 c)
    {h : ℕ → ℝ} {N : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax) (hN : meshNode 0 h N ≤ c)
    {n : ℕ} (hn : n ≤ N) :
    ‖x (meshNode 0 h n) - oneStepSeq (expRK2Increment
      (fun t s ↦ NormedSpace.exp ((t - s) • (-K) • (1 : ℝ →L[ℝ] ℝ))) (fun _ ↦ 1) fun t _ ↦ t ^ 2)
        0 h (x 0) n‖ ≤ hmax ^ 2 * meshNode 0 h n / 6 := by
  have hg' : ∀ r ∈ Icc 0 c, HasDerivWithinAt (fun r : ℝ ↦ r ^ 2) (2 * r) (Icc 0 c) r :=
    fun r _ ↦ by simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt
  have hg : LipschitzOnWith (2 * c.toNNReal) (fun r : ℝ ↦ r ^ 2) (Icc 0 c) :=
    (convex_Icc 0 c).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hg' fun r hr ↦ by
      rw [← NNReal.coe_le_coe]
      simpa [abs_of_nonneg hr.1] using Or.inl hr.2
  have hM₃ : LipschitzOnWith 2 (fun r : ℝ ↦ 2 * r) (Icc 0 c) :=
    LipschitzOnWith.of_dist_le_mul fun r _ s _ ↦ by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      simp
  refine (hx.norm_sub_oneStepSeq_expRK2Increment_le
    (ContinuousLinearMap.isEvolutionFamily_exp_smul _)
    (hasGrowthBound_exp_smul_neg_smul_one hK) le_rfl intervalIntegrable_const (B := 1) (by simp)
    (L := 0) (fun r _ ↦ LipschitzWith.const _) hg hg' hM₃ hh hN (x 0) hn).trans_eq ?_
  simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, zero_div, Real.exp_zero,
    sub_self, sub_zero, norm_zero, NNReal.coe_zero, NNReal.coe_ofNat]
  ring

/-- For `x' = t²` with solution `t³ / 3` and constant steps `h ≥ 0`, the error after `n` steps is
exactly `h² t_n / 6`: the constant `M₃ / 12` of the global error bound cannot be improved. -/
theorem norm_sub_oneStepSeq_expRK2Increment_sq_eq {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    ‖meshNode 0 (fun _ ↦ h) n ^ 3 / 3 - oneStepSeq (expRK2Increment
      (fun _ _ ↦ (1 : ℝ →L[ℝ] ℝ)) (fun _ ↦ 1) fun t _ ↦ t ^ 2) 0 (fun _ ↦ h) 0 n‖ =
        h ^ 2 * meshNode 0 (fun _ ↦ h) n / 6 := by
  have hnode : meshNode 0 (fun _ ↦ h) n = n * h := by simp
  have hY : oneStepSeq (expRK2Increment (fun _ _ ↦ (1 : ℝ →L[ℝ] ℝ)) (fun _ ↦ 1) fun t _ ↦ t ^ 2) 0
      (fun _ ↦ h) 0 n = (n * h) ^ 3 / 3 + n * h ^ 3 / 6 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [isEvolutionFamily_one.oneStepSeq_expRK2Increment_succ, ih (by simp),
        expRK2Step_one]
      simp only [meshNode_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul]
      push_cast
      ring
  rw [hnode, hY, sub_add_cancel_left, norm_neg, Real.norm_of_nonneg (by positivity)]
  ring

end TauCeti.Examples.ExponentialIntegrators
