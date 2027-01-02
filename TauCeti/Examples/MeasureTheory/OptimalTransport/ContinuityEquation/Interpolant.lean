/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Interpolant.Flow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.PlanInterpolation

/-!
# Examples for interpolants and their velocities

For the linear schedule `t • x₁ + (1 - t) • x₀` the interpolant velocity is the barycentric velocity
of the displacement interpolation. If all source points are at the origin, it is `x / t`, whatever
the law of the target points is. Its flow
from a time `a > 0` on is `x ↦ (t / a) • x`. In dimension one the conditional path of the standard
Gaussian law consists of the Gaussian laws of mean `m t * y` and variance `σ t ^ 2`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Examples.Interpolant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The velocity of the linear interpolant is the displacement. -/
theorem interpolantVelocity_linear (t : ℝ) (z : E × E) :
    interpolantVelocity (fun t ↦ t) (fun t ↦ 1 - t) t z = z.2 - z.1 := by
  simp [interpolantVelocity_apply, sub_eq_add_neg]

/-- The velocity of the displacement interpolation of a plan is an interpolant velocity for the
linear schedule. -/
example (π : Measure (E × E)) [IsFiniteMeasure π] (h₀ : Integrable Prod.fst π)
    (h₁ : Integrable Prod.snd π) :
    ∃ v : ℝ → E → E,
      IsInterpolantVelocity π (fun t ↦ t) (fun t ↦ 1 - t) v 0 1 ∧
      ∀ p : ℝ, 1 ≤ p →
        ∫⁻ t in Ioo 0 1, ∫⁻ w, ‖v t w‖ₑ ^ p ∂π.map (fun z ↦ (1 - t) • z.1 + t • z.2) ≤
          ∫⁻ z, ‖z.2 - z.1‖ₑ ^ p ∂π := by
  obtain ⟨v, hce, hv, hact⟩ :=
    exists_isContinuityEquation_map_smul_fst_add_smul_snd π (h₁.sub h₀).2
  refine ⟨v, isInterpolantVelocity_of_condExp (by fun_prop) (by fun_prop)
    (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ t).contDiffOn.absolutelyContinuousOnInterval
    (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ 1 - t).contDiffOn.absolutelyContinuousOnInterval
    h₀ h₁ hce.measurable_velocity (.of_eq ?_), hact⟩
  simpa only [interpolantVelocity_linear, interpolant_apply, add_comm] using hv

/-- If all source points are at the origin, the field `x / t` is an interpolant velocity for the
linear schedule, for every finite law of the target points: the trajectories are the rays. -/
theorem isInterpolantVelocity_dirac_zero (ν : Measure E) [IsFiniteMeasure ν] (a b : ℝ) :
    IsInterpolantVelocity ((Measure.dirac 0).prod ν) (fun t ↦ t) (fun t ↦ 1 - t)
      (fun t x ↦ t⁻¹ • x) a b := by
  refine isInterpolantVelocity_iff.2 ⟨by unfold Function.uncurry; fun_prop, ?_⟩
  filter_upwards [ae_restrict_of_ae ((countable_singleton (0 : ℝ)).ae_notMem volume)] with t ht s hs
  rw [Measure.dirac_prod]
  have hm : Measurable fun x : E ↦ ((0 : E), x) := by fun_prop
  have hs' := measurable_interpolant_right (fun t ↦ t) (fun t ↦ 1 - t) t hs
  have h1 : Measurable fun z : E × E ↦ t⁻¹ • interpolant (fun t ↦ t) (fun t ↦ 1 - t) t z := by
    fun_prop
  have h2 : Measurable (interpolantVelocity (fun t ↦ t) (fun t ↦ 1 - t) t : E × E → E) :=
    (measurable_interpolantVelocity _ _).comp measurable_prodMk_left
  rw [setIntegral_map hs' h1.aestronglyMeasurable hm.aemeasurable,
    setIntegral_map hs' h2.aestronglyMeasurable hm.aemeasurable]
  simp [interpolant_apply, interpolantVelocity_linear, smul_smul, inv_mul_cancel₀ ht]

/-- The flow of the field `x / t` of source points at the origin, from the time `a > 0` on, is
`x ↦ (t / a) • x`. It transports the law of `a • x` to the law of `t • x`, with `x` drawn from `ν`.
On `[0, 1]` the field is not Lipschitz, and no map transports the point mass at the origin to a law
with two atoms. -/
example (ν : Measure E) [IsFiniteMeasure ν] (hν : Integrable id ν) {a t : ℝ} (ha : 0 < a)
    (ht : t ∈ Icc a 1) :
    ((Measure.dirac 0).prod ν).map (interpolant (fun t ↦ t) (fun t ↦ 1 - t) t) =
      (((Measure.dirac 0).prod ν).map (interpolant (fun t ↦ t) (fun t ↦ 1 - t) a)).map
        ((t / a) • ·) := by
  have hpos {s : ℝ} (hs : s ∈ Icc a 1) : 0 < s := ha.trans_le hs.1
  have hφ : IsFlowOn (fun t x ↦ t⁻¹ • x) (fun t (x : E) ↦ (t / a) • x) a 1 := by
    refine ⟨fun x ↦ by simp [ha.ne'], fun x s hs ↦ ?_⟩
    convert (((hasDerivAt_id' s).div_const a).smul_const x).hasDerivWithinAt using 1
    rw [smul_smul, ← mul_div_assoc, inv_mul_cancel₀ (hpos hs).ne']
  refine (isInterpolantVelocity_dirac_zero ν a 1).map_interpolant_eq_map_flow
    (K := (a⁻¹).toNNReal) hφ (by fun_prop) (by fun_prop)
    (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ t).contDiffOn.absolutelyContinuousOnInterval
    (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ 1 - t).contDiffOn.absolutelyContinuousOnInterval
    ?_ ?_ (fun x ↦ ?_) (fun s hs ↦ ?_) ht
  · exact (integrable_dirac (f := id) (by simp)).comp_fst ν
  · exact hν.comp_snd _
  · exact (continuousOn_inv₀.mono fun s hs ↦ (hpos hs).ne').smul continuousOn_const
  · refine (lipschitzWith_smul (s⁻¹)).weaken ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (inv_pos.2 (hpos hs)).le,
      Real.coe_toNNReal _ (inv_pos.2 ha).le]
    exact inv_anti₀ ha hs.1

/-- **The Gaussian conditional path on the line.** Let `m`, `σ` be measurable and absolutely
continuous on `[a, b]`. The Gaussian laws of mean `m t * y` and variance `σ t ^ 2`
solve the continuity equation with the field `(σ' / σ) * (x - m y) + m' y`. -/
theorem isContinuityEquation_gaussianReal {a b : ℝ} {m σ : ℝ → ℝ} (hmm : Measurable m)
    (hσm : Measurable σ) (hm : AbsolutelyContinuousOnInterval m a b)
    (hσ : AbsolutelyContinuousOnInterval σ a b) (y : ℝ) :
    IsContinuityEquation (fun t ↦ gaussianReal (m t * y) (.mk (σ t ^ 2) (sq_nonneg _)))
      (fun t x ↦ deriv σ t / σ t * (x - m t * y) + deriv m t * y) a b := by
  have h := isContinuityEquation_map_smul_add_smul (ν := gaussianReal 0 1)
    (memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)) hmm hσm hm hσ y
  convert h using 2 with t
  simp only [smul_eq_mul]
  have hcomp : (fun x ↦ σ t * x + m t * y) = (· + m t * y) ∘ (σ t * ·) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const]
  simp

/-- The path from the standard Gaussian law to a point mass at `y`, with the linear schedule. The
field is `(y - x) / (1 - t)`, which is singular at the time `1`. -/
example (y : ℝ) :
    IsContinuityEquation (fun t ↦ gaussianReal (t * y) (.mk ((1 - t) ^ 2) (sq_nonneg _)))
      (fun t x ↦ -1 / (1 - t) * (x - t * y) + y) 0 1 := by
  simpa using isContinuityEquation_gaussianReal (m := fun t ↦ t) (σ := fun t ↦ 1 - t) (a := 0)
    (b := 1) (by fun_prop) (by fun_prop)
    (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ t).contDiffOn.absolutelyContinuousOnInterval
    (by fun_prop : ContDiff ℝ 1 fun t : ℝ ↦ 1 - t).contDiffOn.absolutelyContinuousOnInterval y

end TauCeti.Examples.Interpolant
