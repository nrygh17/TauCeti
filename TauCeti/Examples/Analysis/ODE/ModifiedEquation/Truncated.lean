/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ModifiedEquation.Energy
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Examples for the truncated modified equation

* For `κ = μ = 1` the constant `γ` of the local error is at most `31.4`, the value given by Hairer,
  Lubich and Wanner.
* The explicit Euler method for `y' = a y` has the modified equation
  `z' = a z - h a² / 2 z + ⋯`, the beginning of `z' = log (1 + h a) / h z`, and satisfies the
  hypotheses of the estimate of the local error.
* The explicit Euler method for the harmonic oscillator multiplies `q² + p²` by `1 + h²` in every
  step. This is a first integral of the differential equation, but not of its truncated modified
  equations, so the hypothesis on the first integral in the estimate over long times is needed.

## References

* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer, 2006,
  § IX.1 and § IX.7.
-/

public section

open Metric Set TauCeti

/-- The constant `γ` for `κ = μ = 1`. -/
example : bwdGamma 1 1 ≤ 31.4 := by
  have h₁ := Real.log_two_gt_d9
  have h₂ := Real.exp_one_lt_d9
  have hη : bwdEta 1 1 ≤ 5.1775 := by
    rw [bwdEta_def, ← le_div_iff₀' two_pos]
    refine max_le (by norm_num) ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hη₀ : 0 < bwdEta 1 1 := bwdEta_pos one_pos
  rw [bwdGamma_def]
  calc _ ≤ 2.7182818286 * (2 + 1.65 * 5.1775 + 1 : ℝ) := by gcongr
    _ ≤ _ := by norm_num

namespace ExplicitEuler

/-- The Taylor coefficients `d_1 y = a y`, `d_j = 0` for `j ≠ 1` of the step `y + h a y`. -/
def coeff (a : ℂ) (j : ℕ) (y : ℂ) : ℂ := if j = 1 then a * y else 0

/-- The second coefficient of the modified equation is `-a² / 2 y`. -/
theorem modifiedCoeff_two (a y : ℂ) : modifiedCoeff ℂ (coeff a) 2 y = -(a ^ 2 / 2) * y := by
  have h₁ : coeff a 1 = fun y ↦ a * y := by ext; simp [coeff]
  have h₂ : coeff a 2 = 0 := by ext; simp [coeff]
  rw [modifiedCoeff_eq_sub_flowCoeff ℂ _ le_rfl fun k hk hk' ↦ absurd hk hk'.not_ge, h₁, h₂,
    flowCoeff_def]
  have hd : HasFDerivAt (fun y : ℂ ↦ a * y) (a • ContinuousLinearMap.id ℂ ℂ) y :=
    (hasFDerivAt_id y).const_mul a
  simp [lieDeriv_apply, hd.fderiv]
  ring

/-- The modified equation truncated after two terms is `z' = (a - h a² / 2) z`. -/
example (a h y : ℂ) :
    truncatedModifiedField ℂ (coeff a) h 2 y = (a - h * (a ^ 2 / 2)) * y := by
  rw [truncatedModifiedField_def, Finset.sum_range_succ, Finset.sum_range_one, modifiedCoeff_two,
    modifiedCoeff_one]
  simp [coeff]
  ring

/-- The estimate of the local error applies to `y' = -y`, `y 0 = 1`, with `R = 1`, `M = 2`, `κ = 0`
and `μ = 1`. -/
example {h : ℝ} (hh : 0 < h) (hh₀ : h ≤ bwdH0 1 2 0 1 / 4) :
    ∃ z : ℝ → ℂ, z 0 = 1 ∧
      (∀ t ∈ Icc 0 h, z t ∈ ball 1 (1 / 2) ∧ HasDerivWithinAt z
        (truncatedModifiedField ℂ (coeff (-1)) h ⌊bwdH0 1 2 0 1 / h⌋₊ (z t)) (Icc 0 h) t) ∧
      ‖z h - (1 - h)‖ ≤ h * bwdGamma 0 1 * 2 * Real.exp (-bwdH0 1 2 0 1 / h) := by
  have hM (y : ℂ) (hy : y ∈ ball (1 : ℂ) 1) : ‖coeff (-1) 1 y‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' y 1
    rw [mem_ball_iff_norm] at hy
    simp only [coeff, ite_true, neg_mul, one_mul, norm_neg]
    norm_num at this
    linarith
  refine exists_truncatedFlow_norm_sub_le one_pos le_rfl (fun j _ ↦ ?_) (fun j hj y hy ↦ ?_) hM hh
    hh₀ ?_
  · unfold coeff
    split_ifs <;> fun_prop
  · rcases hj.eq_or_lt with rfl | hj
    · simpa using hM y hy
    · simp [coeff, hj.ne', show j - 1 ≠ 0 by lia]
  · have h₁ := hasSum_single (f := fun j ↦ (h : ℂ) ^ (j + 1) • coeff (-1) (j + 1) 1) 0
      fun j hj ↦ by simp [coeff, hj]
    simpa [coeff] using h₁

end ExplicitEuler

namespace HarmonicOscillator

/-- The field of the harmonic oscillator `q' = p`, `p' = -q`. -/
def field (x : ℂ × ℂ) : ℂ × ℂ := (x.2, -x.1)

/-- The energy `q² + p²`, up to the factor `1 / 2`. -/
def energy (x : ℂ × ℂ) : ℂ := x.1 ^ 2 + x.2 ^ 2

/-- The energy is a first integral of the differential equation. -/
example (x : ℂ × ℂ) : fderiv ℂ energy x (field x) = 0 := by
  have h : HasFDerivAt (fun x : ℂ × ℂ ↦ x.1 ^ 2 + x.2 ^ 2)
      ((2 * x.1) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (2 * x.2) • ContinuousLinearMap.snd ℂ ℂ ℂ) x := by
    simpa using ((hasFDerivAt_fst (𝕜 := ℂ) (p := x)).pow 2).fun_add
      ((hasFDerivAt_snd (𝕜 := ℂ) (p := x)).pow 2)
  unfold energy
  rw [h.fderiv]
  simp [field]
  ring

/-- The explicit Euler method multiplies the energy by `(1 + h²) ^ n` in `n` steps. -/
example (h : ℂ) (x : ℂ × ℂ) (n : ℕ) :
    energy ((fun x ↦ x + h • field x)^[n] x) = (1 + h ^ 2) ^ n * energy x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, ← ih]
    simp [energy, field]
    ring

end HarmonicOscillator
