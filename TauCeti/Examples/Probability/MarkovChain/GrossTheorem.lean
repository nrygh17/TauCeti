/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.LogSobolev.Gross
public import TauCeti.Probability.MarkovChain.LogSobolev.TwoPoint
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Gross's theorem: checks

* The uniform redrawing chain on two points has `α = 1 / 2`. For the exponent `4` Gross's theorem is
  there the two-point inequality `((1 + ρ b) ^ 4 + (1 - ρ b) ^ 4) / 2 ≤ (1 + b ^ 2) ^ 2` for
  `ρ = e ^ (-t)` with `ρ ^ 2 ≤ 1 / 3`.
* For a point mass at a state that the chain does not leave, `α = 0`, while the hypercontractive
  bound holds for every `c`: a state of mass `1` has to be excluded.
* The identity kernel on two states is reducible and has `α = 0`
  (`ProbabilityTheory.Kernel.logSobolevConstant_id`). The indicator of a state is fixed,
  and its norm for `q = 4` is larger than its norm for `q = 2`, so the bound fails for `c > 0`.
* Exponents below `1` are not allowed: for `p = q = 1 / 2` and `c = 0` the uniform redrawing chain
  increases the norm of the function `(2, 0)`, which is `1 / 2`, towards `1`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace TauCeti.Examples.GrossTheorem

variable {π : Measure Bool} [IsProbabilityMeasure π]

/-! ### The uniform redrawing chain on two points -/

/-- The uniform redrawing chain on two points has logarithmic Sobolev constant `1 / 2`. -/
theorem logSobolevConstant_const_bool (hf : π.real {false} = 1 / 2) (ht : π.real {true} = 1 / 2) :
    (Kernel.const Bool π).logSobolevConstant π = 1 / 2 := by
  rw [Kernel.logSobolevConstant_bool]
  simp only [Kernel.const_apply, hf, ht, Real.twoPointConstant_half]
  norm_num

/-- The norm for the exponent `4` under the uniform measure. -/
theorem lpNorm_four_pow (hf : π.real {false} = 1 / 2) (ht : π.real {true} = 1 / 2)
    (f : Bool → ℝ) : lpNorm f (ENNReal.ofReal 4) π ^ 4 = (f true ^ 4 + f false ^ 4) / 2 := by
  have h := lpNorm_natCast_pow_eq_integral_norm_pow (f := f) (μ := π) .of_discrete four_ne_zero
  rw [ENNReal.ofReal_ofNat]
  refine h.trans ?_
  rw [integral_fintype .of_finite]
  norm_num [hf, ht, Even.pow_abs (by decide : Even 4)]
  ring

/-- The norm for the exponent `2` under the uniform measure. -/
theorem lpNorm_two_sq (hf : π.real {false} = 1 / 2) (ht : π.real {true} = 1 / 2)
    (f : Bool → ℝ) : lpNorm f 2 π ^ 2 = (f true ^ 2 + f false ^ 2) / 2 := by
  refine (lpNorm_natCast_pow_eq_integral_norm_pow (f := f) (μ := π) .of_discrete
    two_ne_zero).trans ?_
  rw [integral_fintype .of_finite]
  norm_num [hf, ht]
  ring

/-- The two-point inequality from Gross's theorem, at the exponent `4`. -/
theorem two_point_inequality (hf : π.real {false} = 1 / 2) (ht : π.real {true} = 1 / 2) {t : ℝ}
    (h0 : 0 ≤ t) (h3 : 3 ≤ Real.exp (2 * t)) (b : ℝ) :
    ((1 + Real.exp (-t) * b) ^ 4 + (1 - Real.exp (-t) * b) ^ 4) / 2 ≤ (1 + b ^ 2) ^ 2 := by
  set f : Bool → ℝ := fun x ↦ bif x then 1 + b else 1 - b with hfdef
  have hπ (x : Bool) : π.real {x} < 1 := by cases x <;> norm_num [hf, ht]
  have hrev : (Kernel.const Bool π).IsReversible π :=
    Kernel.isReversible_iff_singleton.2 fun x y ↦ by simp [mul_comm]
  have key := hrev.forall_lpNorm_heatSemigroup_mulVec_le_iff hπ
    |>.2 (logSobolevConstant_const_bool hf ht).ge t h0 4 (by norm_num)
      (by rw [show 4 * (1 / 2) * t = 2 * t by ring]; linarith) f
  have h4 := pow_le_pow_left₀ lpNorm_nonneg key 4
  rw [lpNorm_four_pow hf ht, pow_mul (lpNorm _ 2 π) 2 2, lpNorm_two_sq hf ht] at h4
  convert h4 using 1
  · simp only [Kernel.heatSemigroup_const, Matrix.mulVec, dotProduct, Fintype.sum_bool,
      Matrix.add_apply, Matrix.smul_apply, Measure.stationaryMatrix_apply, hf, ht, hfdef]
    norm_num
    ring
  · simp only [hfdef]
    norm_num
    ring

/-- For the exponent `1 / 2` the uniform redrawing chain increases a norm at every time `t > 0`, so
`p ≥ 1` is needed in `ProbabilityTheory.Kernel.IsReversible.lpNorm_heatSemigroup_mulVec_le`, here
for `c = 0` and `p = q = 1 / 2`. -/
theorem lpNorm_half_lt (hf : π.real {false} = 1 / 2) (ht : π.real {true} = 1 / 2) {t : ℝ}
    (h0 : 0 < t) :
    lpNorm (fun x : Bool ↦ bif x then (2 : ℝ) else 0) (ENNReal.ofReal (1 / 2)) π <
      lpNorm ((Kernel.const Bool π).heatSemigroup t *ᵥ fun x : Bool ↦ bif x then (2 : ℝ) else 0)
        (ENNReal.ofReal (1 / 2)) π := by
  have hnorm (g : Bool → ℝ) (hg : ∀ x, 0 ≤ g x) :
      lpNorm g (ENNReal.ofReal (1 / 2)) π = ((√(g true) + √(g false)) / 2) ^ 2 := by
    rw [lpNorm_eq_sum_norm_rpow_toReal (by simp) (by simp), ENNReal.toReal_ofReal (by norm_num),
      Fintype.sum_bool, hf, ht, Real.norm_of_nonneg (hg _), Real.norm_of_nonneg (hg _),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, one_div, inv_inv, Real.rpow_two]
    ring
  have hr0 := Real.exp_pos (-t)
  have hr1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos h0)
  have hH : (Kernel.const Bool π).heatSemigroup t *ᵥ (fun x : Bool ↦ bif x then (2 : ℝ) else 0) =
      fun x ↦ bif x then 1 + Real.exp (-t) else 1 - Real.exp (-t) := by
    funext x
    cases x <;> simp only [Kernel.heatSemigroup_const, Matrix.mulVec, dotProduct, Fintype.sum_bool,
      Matrix.add_apply, Matrix.smul_apply, Measure.stationaryMatrix_apply, hf, ht] <;>
      norm_num <;> ring
  have hnn (x : Bool) : 0 ≤ bif x then 1 + Real.exp (-t) else 1 - Real.exp (-t) := by
    cases x <;> simp only [Bool.cond_true, Bool.cond_false] <;> linarith
  rw [hH, hnorm _ (by simp), hnorm _ hnn]
  have h1 := Real.sq_sqrt (show 0 ≤ 1 + Real.exp (-t) by linarith)
  have h2 := Real.sq_sqrt (show 0 ≤ 1 - Real.exp (-t) by linarith)
  have h3 := mul_pos (Real.sqrt_pos.2 (show 0 < 1 + Real.exp (-t) by linarith))
    (Real.sqrt_pos.2 (show 0 < 1 - Real.exp (-t) by linarith))
  have h4 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  simp only [Bool.cond_true, Bool.cond_false, Real.sqrt_zero]
  nlinarith

/-! ### A point mass -/

/-- For an invariant point mass the logarithmic Sobolev constant is `0`, but the hypercontractive
bound holds for all times, all exponents and all functions, so for every `c`. -/
theorem point_mass {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) {a : S}
    (h : κ.Invariant (Measure.dirac a)) :
    κ.logSobolevConstant (Measure.dirac a) = 0 ∧ ∀ (t q : ℝ), 2 ≤ q → ∀ f : S → ℝ,
      lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal q) (Measure.dirac a) ≤
        lpNorm f 2 (Measure.dirac a) := by
  refine ⟨κ.logSobolevConstant_dirac a, fun t q hq f ↦ ?_⟩
  have hnorm (g : S → ℝ) {p : ℝ≥0∞} (hp : p ≠ 0) : lpNorm g p (Measure.dirac a) = |g a| := by
    simp [← toReal_eLpNorm, eLpNorm_dirac, hp]
  have hrow : (κ.heatSemigroup t *ᵥ f) a = f a := by
    have hv := congrArg (· ⬝ᵥ f) (h.vecMul_heatSemigroup t)
    have hsum (g : S → ℝ) : (fun x ↦ (Measure.dirac a).real {x}) ⬝ᵥ g = g a := by
      simp [dotProduct, measureReal_def, Set.indicator, apply_ite ENNReal.toReal]
    simpa only [← Matrix.dotProduct_mulVec, hsum] using hv
  rw [hnorm _ (by simpa using by linarith), hnorm _ two_ne_zero, hrow]

/-! ### A reducible chain -/

/-- For the identity kernel on two states and the uniform measure, the bound for the exponent `4`
fails at every time for the indicator of a state. -/
theorem identity_kernel (hf : π.real {false} = 1 / 2) (ht : π.real {true} = 1 / 2) (t : ℝ) :
    lpNorm (fun x : Bool ↦ bif x then (1 : ℝ) else 0) 2 π <
      lpNorm ((Kernel.id : Kernel Bool Bool).heatSemigroup t *ᵥ
        fun x : Bool ↦ bif x then (1 : ℝ) else 0) (ENNReal.ofReal 4) π := by
  rw [Kernel.heatSemigroup_def, Kernel.transitionMatrix_id, sub_self, smul_zero,
    NormedSpace.exp_zero, Matrix.one_mulVec]
  refine lt_of_pow_lt_pow_left₀ 4 lpNorm_nonneg ?_
  rw [lpNorm_four_pow hf ht, pow_mul (lpNorm _ 2 π) 2 2, lpNorm_two_sq hf ht]
  norm_num

end TauCeti.Examples.GrossTheorem
