/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Limits of finite products of factors near one

For finite families of complex numbers `b a i`, `i ∈ s a`, whose sums tend to `L` and whose sums
of squared norms tend to `0`, the products `∏ i ∈ s a, (1 + b a i)` tend to `exp L`. The number of
factors is free. This is the limit behind the approximation of an exponential of an integral by a
product over the cells of a partition.

## Main statements

* `Complex.tendsto_prod_one_add_exp`: the complex form.
* `Real.tendsto_prod_one_add_exp`: the real form.
-/

public section

open Filter Topology

variable {α ι : Type*} {l : Filter α} {s : α → Finset ι}

namespace Complex

/-- If `∑ i ∈ s a, b a i → L` and `∑ i ∈ s a, ‖b a i‖ ^ 2 → 0`, then
`∏ i ∈ s a, (1 + b a i) → exp L`. -/
theorem tendsto_prod_one_add_exp {b : α → ι → ℂ} {L : ℂ}
    (hb : Tendsto (fun a ↦ ∑ i ∈ s a, b a i) l (𝓝 L))
    (hb2 : Tendsto (fun a ↦ ∑ i ∈ s a, ‖b a i‖ ^ 2) l (𝓝 0)) :
    Tendsto (fun a ↦ ∏ i ∈ s a, (1 + b a i)) l (𝓝 (exp L)) := by
  -- Eventually every term has norm at most `1 / 2`.
  have hsmall : ∀ᶠ a in l, ∀ i ∈ s a, ‖b a i‖ ≤ 1 / 2 := by
    filter_upwards [hb2.eventually_le_const (show (0 : ℝ) < (1 / 2) ^ 2 by norm_num)] with a ha i hi
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1
      ((Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖b a j‖) hi).trans ha)
  have hlog : Tendsto (fun a ↦ ∑ i ∈ s a, log (1 + b a i) - ∑ i ∈ s a, b a i) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb2
    filter_upwards [hsmall] with a ha
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have h := ha i hi
    refine (norm_log_one_add_sub_self_le (h.trans_lt (by norm_num))).trans ?_
    have hinv : (1 - ‖b a i‖)⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by linarith)
    nlinarith [sq_nonneg ‖b a i‖]
  have hsum := hlog.add hb
  simp only [sub_add_cancel, zero_add] at hsum
  refine ((continuous_exp.tendsto L).comp hsum).congr' ?_
  filter_upwards [hsmall] with a ha
  rw [Function.comp_apply, exp_sum]
  refine Finset.prod_congr rfl fun i hi ↦ exp_log fun h0 ↦ ?_
  have h := ha i hi
  rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at h
  norm_num at h

end Complex

namespace Real

/-- If `∑ i ∈ s a, b a i → L` and `∑ i ∈ s a, b a i ^ 2 → 0`, then
`∏ i ∈ s a, (1 + b a i) → exp L`. -/
theorem tendsto_prod_one_add_exp {b : α → ι → ℝ} {L : ℝ}
    (hb : Tendsto (fun a ↦ ∑ i ∈ s a, b a i) l (𝓝 L))
    (hb2 : Tendsto (fun a ↦ ∑ i ∈ s a, b a i ^ 2) l (𝓝 0)) :
    Tendsto (fun a ↦ ∏ i ∈ s a, (1 + b a i)) l (𝓝 (exp L)) := by
  have h := Complex.tendsto_prod_one_add_exp (b := fun a i ↦ (b a i : ℂ)) (s := s)
    (by exact_mod_cast (Complex.continuous_ofReal.tendsto L).comp hb)
    (by simpa only [Complex.norm_real, norm_eq_abs, sq_abs] using hb2)
  exact_mod_cast (Complex.continuous_re.tendsto _).comp h

end Real
