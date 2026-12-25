/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ExponentialIntegrators.EvolutionFamily
public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
import TauCeti.Analysis.ODE.ExponentialIntegrators.GlobalError
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The exponential Euler method

For the semilinear equation `x' = A(t) x + b(t) F(t, x)` with evolution family `U` and real weight
`b`, the exponential Euler method solves the linear part exactly and freezes the nonlinearity
`F` at the start of each step in the variation-of-constants formula:

`expEulerStep U b F t u h = U (t + h) t u + ∫ r in t..t + h, b r • U (t + h) r (F t u)`.

As a one-step method in the sense of `TauCeti.oneStepSeq` and `TauCeti.oneStepDefect`, its
increment function is `expEulerIncrement U b F t u h = h⁻¹ • (expEulerStep U b F t u h - u)`.

## Main results

* `TauCeti.ExponentialIntegrators.IsEvolutionFamily.add_smul_expEulerIncrement`: for an
  evolution family, `u + h • expEulerIncrement U b F t u h` is the step for every `h`, including
  `h = 0`, so
  `TauCeti.oneStepSeq (expEulerIncrement U b F)` is the sequence of exponential Euler steps
  (`TauCeti.ExponentialIntegrators.IsEvolutionFamily.oneStepSeq_expEulerIncrement_succ`).
* `TauCeti.ExponentialIntegrators.oneStepSeq_expEulerIncrement_one`: for `U t s = 1` and
  `b = 1` the method is the explicit Euler method.
* `TauCeti.ExponentialIntegrators.IsMildSolutionOn.sub_expEulerStep_eq`: along a mild solution
  `x`, the error of one step from an arbitrary state `u` is
  `U (t + h) t (x t - u) + ∫ r in t..t + h, b r • U (t + h) r (F r (x r) - F t u)`.
* `TauCeti.ExponentialIntegrators.IsMildSolutionOn.oneStepDefect_expEulerIncrement_eq_integral`:
  along a mild solution `x`, the defect of one step is
  `∫ r in t..t + h, b r • U (t + h) r (F r (x r) - F t (x t))`; in particular it vanishes for a
  constant nonlinearity
  (`TauCeti.ExponentialIntegrators.IsMildSolutionOn.oneStepDefect_expEulerIncrement_const`).
* `TauCeti.ExponentialIntegrators.IsMildSolutionOn.norm_oneStepDefect_expEulerIncrement_le`:
  under a growth bound `(M, ω)` with `ω ≥ 0`, a weight bounded by `B`, and a nonlinearity that is
  `M₂`-Lipschitz in time along the solution, the defect is at most `B M M₂ e^(ωh) h² / 2`. The
  constant depends on the growth bound of `U` and not on the size of its generator, and no
  Lipschitz condition on `F` in the state is needed.
* `TauCeti.ExponentialIntegrators.IsEvolutionFamily.norm_expEulerStep_sub_le`: under a growth bound
  `(M, ω)` with `ω ≥ 0` and an integrable weight bounded by `B`, if `F t` is `L`-Lipschitz, a step
  of length `h ≥ 0` is Lipschitz in the state with constant `M e^(ωh) (1 + B h L)`. Together with
  the defect it bounds the error of one step from any state
  (`TauCeti.ExponentialIntegrators.IsMildSolutionOn.norm_sub_expEulerStep_le`).
* `TauCeti.ExponentialIntegrators.IsMildSolutionOn.norm_sub_oneStepSeq_expEulerIncrement_le`:
  if moreover `F` is `L`-Lipschitz in the state, then on every mesh from `a` with steps at most
  `hmax` the global error at `t_n` is at most
  `M e^((ω + M B L)(t_n - a)) (‖e₀‖ + B M₂ hmax (t_n - a) / 2)`, where `e₀` is the initial error.
  The constant `M` of the growth bound enters as a single factor, not as a power of the number
  of steps, and the bound does not depend on the size of the generator of `U`.

## References

* M. Hochbruck and A. Ostermann, *Exponential integrators*, Acta Numerica **19** (2010),
  209–286, Example 2.12 and equation (2.29) for the method with a constant generator and
  equations (2.31) and (2.32) for its defect as an integral, and Theorem 2.14 for its global
  error for an analytic semigroup with constant steps.
-/

public section

open Set MeasureTheory intervalIntegral
open scoped NNReal

noncomputable section

namespace TauCeti.ExponentialIntegrators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One step of the exponential Euler method for the evolution family `U`, the weight `b` and the
nonlinearity `F`, from the state `u` at time `t` with step `h`: the variation-of-constants
formula on `[t, t + h]` with the nonlinearity frozen at `F t u`,
`U (t + h) t u + ∫ r in t..t + h, b r • U (t + h) r (F t u)`. -/
def expEulerStep (U : ℝ → ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (F : ℝ → E → E) (t : ℝ) (u : E)
    (h : ℝ) : E :=
  U (t + h) t u + ∫ r in t..t + h, b r • U (t + h) r (F t u)

/-- The increment function `h⁻¹ • (expEulerStep U b F t u h - u)` of the exponential Euler
method, for use with `TauCeti.oneStepSeq` and `TauCeti.oneStepDefect`. -/
def expEulerIncrement (U : ℝ → ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (F : ℝ → E → E) (t : ℝ) (u : E)
    (h : ℝ) : E :=
  h⁻¹ • (expEulerStep U b F t u h - u)

variable {U : ℝ → ℝ → E →L[ℝ] E} {b : ℝ → ℝ} {F : ℝ → E → E}

theorem expEulerStep_def (U : ℝ → ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (F : ℝ → E → E) (t : ℝ) (u : E)
    (h : ℝ) :
    expEulerStep U b F t u h = U (t + h) t u + ∫ r in t..t + h, b r • U (t + h) r (F t u) :=
  (rfl)

theorem expEulerIncrement_def (U : ℝ → ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (F : ℝ → E → E) (t : ℝ)
    (u : E) (h : ℝ) :
    expEulerIncrement U b F t u h = h⁻¹ • (expEulerStep U b F t u h - u) :=
  (rfl)

/-- A step of length zero of the exponential Euler method leaves the state unchanged. -/
theorem IsEvolutionFamily.expEulerStep_zero (hU : IsEvolutionFamily U) (t : ℝ) (u : E) :
    expEulerStep U b F t u 0 = u := by
  simp [expEulerStep_def, hU.apply_self_apply]

/-- For a nonzero step, `h` times the increment is the change of state over the step. -/
theorem smul_expEulerIncrement {h : ℝ} (hh : h ≠ 0) (t : ℝ) (u : E) :
    h • expEulerIncrement U b F t u h = expEulerStep U b F t u h - u := by
  rw [expEulerIncrement_def, smul_inv_smul₀ hh]

/-- For an evolution family, adding `h` times the increment to the state gives the exponential
Euler step, for every step `h`, including `h = 0`. -/
theorem IsEvolutionFamily.add_smul_expEulerIncrement (hU : IsEvolutionFamily U) (t : ℝ) (u : E)
    (h : ℝ) : u + h • expEulerIncrement U b F t u h = expEulerStep U b F t u h := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [zero_smul, add_zero, hU.expEulerStep_zero]
  · rw [smul_expEulerIncrement hh, add_sub_cancel]

/-- The one-step sequence of the exponential Euler increment is the sequence of exponential Euler
steps. -/
theorem IsEvolutionFamily.oneStepSeq_expEulerIncrement_succ (hU : IsEvolutionFamily U)
    (t₀ : ℝ) (h : ℕ → ℝ) (y₀ : E) (n : ℕ) :
    oneStepSeq (expEulerIncrement U b F) t₀ h y₀ (n + 1) =
      expEulerStep U b F (meshNode t₀ h n) (oneStepSeq (expEulerIncrement U b F) t₀ h y₀ n)
        (h n) := by
  rw [oneStepSeq_succ, hU.add_smul_expEulerIncrement]

/-- For an evolution family, the defect of the exponential Euler method along a curve `x` is the
difference between the value of `x` at the end of the step and the exponential Euler step from
`x t`. -/
theorem IsEvolutionFamily.oneStepDefect_expEulerIncrement (hU : IsEvolutionFamily U)
    (x : ℝ → E) (t h : ℝ) :
    oneStepDefect (expEulerIncrement U b F) x t h = x (t + h) - expEulerStep U b F t (x t) h := by
  rw [oneStepDefect_def, sub_sub, hU.add_smul_expEulerIncrement]

/-! ### The trivial family -/

/-- For the family `U t s = 1` and the weight `b = 1`, the exponential Euler step is the explicit
Euler step `u + h • F t u`. -/
@[simp]
theorem expEulerStep_one [CompleteSpace E] (F : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    expEulerStep (fun _ _ ↦ (1 : E →L[ℝ] E)) (fun _ ↦ 1) F t u h = u + h • F t u := by
  simp [expEulerStep_def, intervalIntegral.integral_const]

/-- For the family `U t s = 1` and the weight `b = 1`, the exponential Euler increment of a
nonzero step is the value `F t u` of the nonlinearity at the start of the step. -/
theorem expEulerIncrement_one [CompleteSpace E] (F : ℝ → E → E) (t : ℝ) (u : E) {h : ℝ}
    (hh : h ≠ 0) : expEulerIncrement (fun _ _ ↦ (1 : E →L[ℝ] E)) (fun _ ↦ 1) F t u h = F t u := by
  rw [expEulerIncrement_def, expEulerStep_one, add_sub_cancel_left, inv_smul_smul₀ hh]

/-- For the family `U t s = 1` and the weight `b = 1`, the exponential Euler method is the
explicit Euler method: the two one-step sequences coincide on every mesh. -/
theorem oneStepSeq_expEulerIncrement_one [CompleteSpace E] (F : ℝ → E → E) (t₀ : ℝ)
    (h : ℕ → ℝ) (y₀ : E) :
    oneStepSeq (expEulerIncrement (fun _ _ ↦ (1 : E →L[ℝ] E)) (fun _ ↦ 1) F) t₀ h y₀ =
      oneStepSeq (explicitEuler.increment F) t₀ h y₀ := by
  funext n
  induction n with
  | zero => rw [oneStepSeq_zero, oneStepSeq_zero]
  | succ n ih =>
    rw [isEvolutionFamily_one.oneStepSeq_expEulerIncrement_succ, oneStepSeq_succ, ih,
      expEulerStep_one, explicitEuler_increment]

/-! ### Stability of a step -/

/-- **Stability of one step.** Let `U` be an evolution family with growth bound `(M, ω)`, `ω ≥ 0`,
let the weight `b` be integrable with `|b| ≤ B` on `[t, t + h]`, `h ≥ 0`, and let `F t` be
`L`-Lipschitz. Then the exponential Euler step is Lipschitz in the state with constant
`M e^(ωh) (1 + B h L)`. -/
theorem IsEvolutionFamily.norm_expEulerStep_sub_le {M ω B t h : ℝ} {L : ℝ≥0}
    (hU : IsEvolutionFamily U) (hgb : HasGrowthBound U M ω) (hω : 0 ≤ ω)
    (hb : IntervalIntegrable b volume t (t + h))
    (hB : ∀ r ∈ Icc t (t + h), |b r| ≤ B) (hF : LipschitzWith L (F t)) (hh : 0 ≤ h) (u v : E) :
    ‖expEulerStep U b F t u h - expEulerStep U b F t v h‖ ≤
      M * Real.exp (ω * h) * (1 + B * h * L) * ‖u - v‖ := by
  have hth : t ≤ t + h := le_add_of_nonneg_right hh
  have hi := hU.intervalIntegrable_smul_apply_frozen hb le_rfl hh le_rfl
  have heq : expEulerStep U b F t u h - expEulerStep U b F t v h =
      U (t + h) t (u - v) + ∫ r in t..t + h, b r • U (t + h) r (F t u - F t v) := by
    simp_rw [map_sub, smul_sub]
    rw [integral_sub (hi _) (hi _), expEulerStep_def, expEulerStep_def]
    abel
  have h1 := hgb.norm_apply_le hth (u - v)
  have h2 := hgb.norm_integral_smul_apply_le hω hth le_rfl hB
    (fun r _ ↦ hF.norm_sub_le u v) intervalIntegrable_const
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  rw [add_sub_cancel_left] at h1 h2
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-! ### The defect along a mild solution -/

namespace IsMildSolutionOn

variable {x : ℝ → E} {a c t h : ℝ}

/-- **Exactness for constant forcing.** If the nonlinearity is a constant vector `w`, the
exponential Euler method reproduces every mild solution exactly: its defect vanishes on every
step inside `[a, c]`. -/
theorem oneStepDefect_expEulerIncrement_const {w : E} (hU : IsEvolutionFamily U)
    (hx : IsMildSolutionOn U b (fun _ _ ↦ w) x a c) (hat : a ≤ t) (hh : 0 ≤ h)
    (hc : t + h ≤ c) :
    oneStepDefect (expEulerIncrement U b fun _ _ ↦ w) x t h = 0 := by
  rw [hU.oneStepDefect_expEulerIncrement, expEulerStep_def,
    hx.eq_add_integral hat (le_add_of_nonneg_right hh) hc, sub_self]

/-- Along a mild solution, the variation-of-constants integrand of the change of the
nonlinearity from a frozen value `F t u` is interval integrable on every step `[t, t + h]` inside
`[a, c]`. -/
theorem intervalIntegrable_smul_apply_sub (hU : IsEvolutionFamily U)
    (hx : IsMildSolutionOn U b F x a c) (hb : IntervalIntegrable b volume a c) (hat : a ≤ t)
    (hh : 0 ≤ h) (hc : t + h ≤ c) (u : E) :
    IntervalIntegrable (fun r ↦ b r • U (t + h) r (F r (x r) - F t u)) volume t (t + h) := by
  simpa only [map_sub, smul_sub] using
    (hx.intervalIntegrable hat (le_add_of_nonneg_right hh) hc).sub
      (hU.intervalIntegrable_smul_apply_frozen hb hat hh hc (F t u))

/-- **The error of one step.** Along a mild solution `x` on `[a, c]` with an integrable weight,
the error of the exponential Euler step from an arbitrary state `u` at time `t` with step
`[t, t + h] ⊆ [a, c]` is the propagated initial error plus the variation-of-constants integral of
the change `F r (x r) - F t u` of the nonlinearity:
`x (t + h) - expEulerStep U b F t u h =
U (t + h) t (x t - u) + ∫ r in t..t + h, b r • U (t + h) r (F r (x r) - F t u)`. -/
theorem sub_expEulerStep_eq (hU : IsEvolutionFamily U) (hx : IsMildSolutionOn U b F x a c)
    (hb : IntervalIntegrable b volume a c) (hat : a ≤ t) (hh : 0 ≤ h) (hc : t + h ≤ c) (u : E) :
    x (t + h) - expEulerStep U b F t u h =
      U (t + h) t (x t - u) + ∫ r in t..t + h, b r • U (t + h) r (F r (x r) - F t u) := by
  have hth : t ≤ t + h := le_add_of_nonneg_right hh
  simp_rw [map_sub, smul_sub]
  rw [integral_sub (hx.intervalIntegrable hat hth hc)
      (hU.intervalIntegrable_smul_apply_frozen hb hat hh hc (F t u)), expEulerStep_def,
    hx.eq_add_integral hat hth hc]
  abel

/-- **The defect as an integral.** Along a mild solution `x` on `[a, c]` with an integrable
weight, the defect of the exponential Euler method on a step `[t, t + h] ⊆ [a, c]` is the
variation-of-constants integral of the change `F r (x r) - F t (x t)` of the nonlinearity along
the solution since the start of the step. -/
theorem oneStepDefect_expEulerIncrement_eq_integral (hU : IsEvolutionFamily U)
    (hx : IsMildSolutionOn U b F x a c) (hb : IntervalIntegrable b volume a c) (hat : a ≤ t)
    (hh : 0 ≤ h) (hc : t + h ≤ c) :
    oneStepDefect (expEulerIncrement U b F) x t h =
      ∫ r in t..t + h, b r • U (t + h) r (F r (x r) - F t (x t)) := by
  rw [hU.oneStepDefect_expEulerIncrement, hx.sub_expEulerStep_eq hU hb hat hh hc, sub_self,
    map_zero, zero_add]

/-- **The defect bound of the exponential Euler method.** Let `U` be an evolution family with
growth bound `(M, ω)`, `ω ≥ 0`, let the weight `b` be integrable with `|b| ≤ B` on `[a, c]`, and
let `x` be a mild solution on `[a, c]` along which `r ↦ F r (x r)` is `M₂`-Lipschitz. Then on
every step `[t, t + h] ⊆ [a, c]` the defect is at most `B M M₂ e^(ωh) h² / 2`. -/
theorem norm_oneStepDefect_expEulerIncrement_le {M ω B : ℝ} {M₂ : ℝ≥0}
    (hU : IsEvolutionFamily U) (hgb : HasGrowthBound U M ω) (hω : 0 ≤ ω)
    (hx : IsMildSolutionOn U b F x a c) (hb : IntervalIntegrable b volume a c)
    (hB : ∀ r ∈ Icc a c, |b r| ≤ B) (hg : LipschitzOnWith M₂ (fun r ↦ F r (x r)) (Icc a c))
    (hat : a ≤ t) (hh : 0 ≤ h) (hc : t + h ≤ c) :
    ‖oneStepDefect (expEulerIncrement U b F) x t h‖ ≤
      B * M * M₂ * Real.exp (ω * h) * h ^ 2 / 2 := by
  have hth : t ≤ t + h := le_add_of_nonneg_right hh
  have hIcc : Icc t (t + h) ⊆ Icc a c := Icc_subset_Icc hat hc
  have hlip : ∀ r ∈ Icc t (t + h), ‖F r (x r) - F t (x t)‖ ≤ M₂ * (r - t) := fun r hr ↦
    (hg.norm_sub_le (hIcc hr) (hIcc ⟨le_rfl, hth⟩)).trans_eq
      (by rw [Real.norm_of_nonneg (sub_nonneg.2 hr.1)])
  have hint : ∫ r in t..t + h, M₂ * (r - t) = M₂ * h ^ 2 / 2 := by
    simpa using integral_mul_sub_add M₂ 0 t (t + h)
  rw [hx.oneStepDefect_expEulerIncrement_eq_integral hU hb hat hh hc]
  refine (hgb.norm_integral_smul_apply_le hω hth le_rfl (fun r hr ↦ hB r (hIcc hr)) hlip
    ((by fun_prop : Continuous fun r : ℝ ↦ M₂ * (r - t)).intervalIntegrable _ _)).trans_eq ?_
  rw [hint, add_sub_cancel_left]
  ring

/-- **The size of the error of one step.** Under the assumptions of the defect bound, if moreover
`F t` is `L`-Lipschitz, the error of the exponential Euler step from an arbitrary state `u` at time
`t` is at most the bound of the defect plus `M e^(ωh) (1 + B h L) ‖x t - u‖`. -/
theorem norm_sub_expEulerStep_le {M ω B : ℝ} {L M₂ : ℝ≥0}
    (hU : IsEvolutionFamily U) (hgb : HasGrowthBound U M ω) (hω : 0 ≤ ω)
    (hx : IsMildSolutionOn U b F x a c) (hb : IntervalIntegrable b volume a c)
    (hB : ∀ r ∈ Icc a c, |b r| ≤ B) (hF : LipschitzWith L (F t))
    (hg : LipschitzOnWith M₂ (fun r ↦ F r (x r)) (Icc a c)) (hat : a ≤ t) (hh : 0 ≤ h)
    (hc : t + h ≤ c) (u : E) :
    ‖x (t + h) - expEulerStep U b F t u h‖ ≤ B * M * M₂ * Real.exp (ω * h) * h ^ 2 / 2 +
      M * Real.exp (ω * h) * (1 + B * h * L) * ‖x t - u‖ := by
  have hth : t ≤ t + h := le_add_of_nonneg_right hh
  have hdefect := hx.norm_oneStepDefect_expEulerIncrement_le hU hgb hω hb hB hg hat hh hc
  rw [hU.oneStepDefect_expEulerIncrement] at hdefect
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hdefect
    (hU.norm_expEulerStep_sub_le hgb hω
      (hb.mono_set (by
        rw [uIcc_of_le hth, uIcc_of_le (hat.trans (hth.trans hc))]
        exact Icc_subset_Icc hat hc))
      (fun r hr ↦ hB r (Icc_subset_Icc hat hc hr)) hF hh (x t) u))

/-! ### The global error -/

/-- **The global error of the exponential Euler method.** Let `U` be an evolution family with
growth bound `(M, ω)`, `ω ≥ 0`, let the weight `b` be integrable with `|b| ≤ B` on `[a, c]`, let
`F r` be `L`-Lipschitz for `r ∈ [a, c]`, and let `x` be a mild solution on `[a, c]` along which
`r ↦ F r (x r)` is `M₂`-Lipschitz. On every mesh with first node `a`, steps `0 ≤ h k ≤ hmax` for
`k < N` and last node `t_N ≤ c`, the exponential Euler method started at `y₀` satisfies, for
`n ≤ N`,
`‖x t_n - Y n‖ ≤ M exp ((ω + M B L) (t_n - a)) (‖x a - y₀‖ + B M₂ hmax (t_n - a) / 2)`.
The constants depend on the growth bound of `U` and not on the size of its generator. -/
theorem norm_sub_oneStepSeq_expEulerIncrement_le {M ω B hmax : ℝ} {L M₂ : ℝ≥0}
    (hU : IsEvolutionFamily U) (hgb : HasGrowthBound U M ω) (hω : 0 ≤ ω)
    (hx : IsMildSolutionOn U b F x a c) (hb : IntervalIntegrable b volume a c)
    (hB : ∀ r ∈ Icc a c, |b r| ≤ B) (hF : ∀ r ∈ Icc a c, LipschitzWith L (F r))
    (hg : LipschitzOnWith M₂ (fun r ↦ F r (x r)) (Icc a c))
    {h : ℕ → ℝ} {N : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax) (hN : meshNode a h N ≤ c)
    (y₀ : E) {n : ℕ} (hn : n ≤ N) :
    ‖x (meshNode a h n) - oneStepSeq (expEulerIncrement U b F) a h y₀ n‖ ≤
      M * Real.exp ((ω + M * B * L) * (meshNode a h n - a)) *
        (‖x a - y₀‖ + B * M₂ * hmax * (meshNode a h n - a) / 2) := by
  set Y := oneStepSeq (expEulerIncrement U b F) a h y₀ with hYdef
  have hh0 : ∀ k < N, 0 ≤ h k := fun k hk ↦ (hh k hk).1
  have hmem {k : ℕ} (hk : k ≤ N) : meshNode a h k ∈ Icc a c := meshNode_mem_Icc hh0 hN hk
  rcases N.eq_zero_or_pos with rfl | hNpos
  · obtain rfl := Nat.le_zero.1 hn
    have := hgb.norm_apply_le le_rfl (x a - y₀) (s := a)
    simpa [hYdef, hU.apply_self_apply] using this
  have hmax0 : 0 ≤ hmax := (hh 0 hNpos).1.trans (hh 0 hNpos).2
  have key := hU.norm_le_exp_mul_of_eq_apply_add_integral hgb hω (b := b) (C := L)
    (D := M₂ * hmax / 2) (e := fun k ↦ x (meshNode a h k) - Y k)
    (f := fun k r ↦ F r (x r) - F (meshNode a h k) (Y k))
    (φ := fun k r ↦ M₂ * (r - meshNode a h k) + L * ‖x (meshNode a h k) - Y k‖)
    L.coe_nonneg (by positivity) hh0 (fun r hr ↦ hB r (Icc_subset_Icc_right hN hr))
    (fun k hk ↦ ?_) (fun k hk r hr ↦ ?_)
    (fun k _ ↦ (by fun_prop : Continuous fun r : ℝ ↦
      M₂ * (r - meshNode a h k) + L * ‖x (meshNode a h k) - Y k‖).intervalIntegrable _ _)
    (fun k hk ↦ ?_) hn
  · refine key.trans_eq ?_
    rw [hYdef, oneStepSeq_zero, meshNode_zero]
    ring_nf
  · have hck := (hmem (Nat.succ_le_of_lt hk)).2
    rw [Nat.succ_eq_add_one, meshNode_succ] at hck
    rw [hYdef, hU.oneStepSeq_expEulerIncrement_succ, meshNode_succ]
    exact hx.sub_expEulerStep_eq hU hb (hmem hk.le).1 (hh0 k hk) hck _
  · have hrc : r ∈ Icc a c := Icc_subset_Icc (hmem hk.le).1 (hmem (Nat.succ_le_of_lt hk)).2 hr
    have h₁ : ‖F r (x r) - F (meshNode a h k) (x (meshNode a h k))‖ ≤ M₂ * (r - meshNode a h k) :=
      (hg.norm_sub_le hrc (hmem hk.le)).trans_eq
        (by rw [Real.norm_of_nonneg (sub_nonneg.2 hr.1)])
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add h₁ ((hF _ (hmem hk.le)).norm_sub_le _ _))
  · rw [integral_mul_sub_add, meshNode_succ, add_sub_cancel_left]
    have h2 := mul_le_mul_of_nonneg_left (hh k hk).2 (mul_nonneg M₂.coe_nonneg (hh0 k hk))
    linarith [sq (h k)]

end IsMildSolutionOn

end TauCeti.ExponentialIntegrators
