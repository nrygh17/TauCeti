/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.ODE.RungeKutta.Basic
public import TauCeti.Analysis.ODE.RungeKutta.Smoothness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.IteratedDeriv.Comm
import TauCeti.Analysis.ODE.RungeKutta.Solvability

/-!
# The Taylor coefficients of a Runge–Kutta method

The step map `Φ_h y = y + h • T.increment f 0 y h` of a Runge–Kutta method for the autonomous
equation `y' = f y` has the expansion `Φ_h y = y + h d_1 y + h² d_2 y + ⋯` in the step `h`. The
coefficient `d_j y = (1 / j!) ∂_h^j Φ_h y |_{h = 0}` is `TauCeti.ButcherTableau.rkTaylorCoeff`. The
coefficients of the modified equation of the method are computed from the maps `d_j`
(`TauCeti.modifiedCoeff`).

## Main definitions

* `TauCeti.ButcherTableau.rkTaylorCoeff`: the Taylor coefficients of the step map.

## Main results

* `TauCeti.ButcherTableau.rkTaylorCoeff_zero`, `TauCeti.ButcherTableau.rkTaylorCoeff_one`:
  `d_0 y = y` and, for a Lipschitz field, `d_1 = (∑ i, b i) f`.
* `TauCeti.ButcherTableau.contDiffAt_step`: the step map is smooth in `(h, y)`.
* `TauCeti.ButcherTableau.contDiff_rkTaylorCoeff`: for a smooth Lipschitz field the coefficients
  are smooth.
* `TauCeti.ButcherTableau.fderiv_rkTaylorCoeff`: the derivative of `d_j` is the Taylor coefficient
  of the derivative of the step map.

## References

* E. Hairer, C. Lubich, G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer 2006,
  Section IX.1, equation (1.3).
-/

public section

noncomputable section

open Function
open scoped ContDiff Nat NNReal Topology

namespace TauCeti.ButcherTableau

variable {s : ℕ} (T : ButcherTableau s) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → E} {L : ℝ≥0}

/-- The `j`-th Taylor coefficient `d_j y = (1 / j!) ∂_h^j Φ_h y |_{h = 0}` in the step `h` of the
step map `Φ_h y = y + h • T.increment f 0 y h` of a Runge–Kutta method for `y' = f y`. -/
def rkTaylorCoeff (f : E → E) (j : ℕ) (y : E) : E :=
  (j ! : ℝ)⁻¹ • iteratedDeriv j (fun h ↦ y + h • T.increment (fun _ ↦ f) 0 y h) 0

/-- The Taylor coefficients of the step map, unfolded. -/
theorem rkTaylorCoeff_def (f : E → E) (j : ℕ) (y : E) : T.rkTaylorCoeff f j y =
    (j ! : ℝ)⁻¹ • iteratedDeriv j (fun h ↦ y + h • T.increment (fun _ ↦ f) 0 y h) 0 := (rfl)

/-- The coefficient of index `0` is the identity. -/
@[simp]
theorem rkTaylorCoeff_zero (f : E → E) : T.rkTaylorCoeff f 0 = id := by
  ext y
  simp [rkTaylorCoeff_def]

variable [CompleteSpace E]

/-- A bound for the absolute row sums of the coefficients of a tableau. -/
private theorem sum_abs_le (i : Fin s) : ∑ j, |T.A i j| ≤ ∑ i, ∑ j, |T.A i j| :=
  Finset.single_le_sum (f := fun i ↦ ∑ j, |T.A i j|)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

/-- The first coefficient is `(∑ i, b i) f`, the field itself for a consistent method. Here `f` is
Lipschitz. -/
theorem rkTaylorCoeff_one (hL : LipschitzWith L f) (y : E) :
    T.rkTaylorCoeff f 1 y = (∑ i, T.b i) • f y := by
  have hc : ContinuousAt (fun h ↦ T.increment (fun _ ↦ f) 0 y h) 0 := by
    have h := (continuousOn_increment (T := T) T.sum_abs_le (fun _ : ℝ ↦ hL)
      (hL.continuous.comp continuous_snd)).continuousAt (x := ((0 : ℝ), y, (0 : ℝ)))
        ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp))
    exact h.comp (f := fun h : ℝ ↦ ((0 : ℝ), y, h)) (by fun_prop)
  have h0 : T.increment (fun _ ↦ f) 0 y 0 = (∑ i, T.b i) • f y := by
    have := isStage_zero_right_iff.1 (isStage_stages (existsUnique_isStage (T := T) (h := 0)
      T.sum_abs_le (fun _ : ℝ ↦ hL) (by simp) 0 y))
    rw [increment_def, this, Finset.sum_smul]
  have hd : HasDerivAt (fun h ↦ y + h • T.increment (fun _ ↦ f) 0 y h)
      (T.increment (fun _ ↦ f) 0 y 0) 0 := by
    refine HasDerivAt.const_add y (hasDerivAt_iff_tendsto_slope.2 ?_)
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp [slope_def_module, smul_smul, inv_mul_cancel₀ (show h ≠ 0 from hh)]
  simp [rkTaylorCoeff_def, hd.deriv, h0]

/-- The step map of a method for a smooth Lipschitz field is smooth in the step and the state, for
every step `h` with `|h| L α < 1`, where `α` bounds the absolute row sums of `A`. -/
theorem contDiffAt_step {n : WithTop ℕ∞} {α : ℝ} (hα : ∀ i, ∑ j, |T.A i j| ≤ α)
    (hL : LipschitzWith L f) (hf : ContDiff ℝ n f) (hn : n ≠ 0) {h : ℝ} (hh : |h| * L * α < 1)
    (y : E) :
    ContDiffAt ℝ n (fun p : ℝ × E ↦ p.2 + p.1 • T.increment (fun _ ↦ f) 0 p.2 p.1) (h, y) := by
  have h1 := (T.contDiffAt_increment hα (fun _ : ℝ ↦ hL) (hf.comp contDiff_snd) hn
    (q := ((0 : ℝ), y, h)) hh).comp (h, y) (f := fun p : ℝ × E ↦ ((0 : ℝ), p.2, p.1)) (by fun_prop)
  exact contDiffAt_snd.add (contDiffAt_fst.smul h1)

/-- The Taylor coefficients of a method for a smooth Lipschitz field are smooth. -/
theorem contDiff_rkTaylorCoeff (hL : LipschitzWith L f) (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    ContDiff ℝ ∞ (T.rkTaylorCoeff f j) := by
  refine contDiff_iff_contDiffAt.2 fun y ↦ contDiffAt_const.smul ?_
  have h := (T.contDiffAt_step T.sum_abs_le hL hf (by simp) (h := 0) (by simp) y)
    |>.contDiffAt_iterate_deriv_fst (m := ∞) (k := j) (by exact_mod_cast le_top)
  simp only [iteratedDeriv_eq_iterate]
  exact h.comp y (f := fun y ↦ ((0 : ℝ), y)) (by fun_prop)

/-- The derivative of a Taylor coefficient of the step map is the Taylor coefficient of the
derivative of the step map. -/
theorem fderiv_rkTaylorCoeff (hL : LipschitzWith L f) (hf : ContDiff ℝ ∞ f) (j : ℕ) (y : E) :
    fderiv ℝ (T.rkTaylorCoeff f j) y = (j ! : ℝ)⁻¹ •
      iteratedDeriv j (fun h ↦ fderiv ℝ (fun x ↦ x + h • T.increment (fun _ ↦ f) 0 x h) y) 0 := by
  have h := T.contDiffAt_step T.sum_abs_le hL hf (by simp) (h := 0) (by simp) y
  rw [iteratedDeriv_fderiv_comm (g := fun p : ℝ × E ↦
      p.2 + p.1 • T.increment (fun _ ↦ f) 0 p.2 p.1) (h.of_le (by exact_mod_cast le_top))]
  exact congrFun (fderiv_const_smul_field _) y

end TauCeti.ButcherTableau
