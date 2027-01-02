/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Mixture
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Deriv.CountableLevels
import TauCeti.Probability.Distributions.Gaussian.Isotropic

/-!
# Interpolants and their velocities

Let `π` be a measure on pairs `z = (x₀, x₁)` of a source point `x₀` and a target point `x₁` of a
finite-dimensional space `E`, and let `α`, `β : ℝ → ℝ` be a *schedule*. The **interpolant**
`TauCeti.interpolant α β t z = α t • x₁ + β t • x₀` moves from the source to the target when
`α 0 = 0`, `β 0 = 1`, `α 1 = 1` and `β 1 = 0`. An **interpolant velocity**
(`TauCeti.IsInterpolantVelocity`) is a velocity field `w` with `w t (interpolant α β t z)` the
conditional mean of `α' t • x₁ + β' t • x₀` given the interpolant, for almost every `t`. It is a
marginal velocity (`TauCeti.IsMarginalVelocity`) of moving point masses, the field which flow
matching and stochastic interpolants learn from samples of `π`.

Since `x = α t • x₁ + β t • x₀` at the interpolant, the conditional mean of one of the two points
determines the velocity. So an interpolant velocity can be computed from a model of the noise `x₀`
or from a denoiser, a model of `x₁`.

## Main definitions

* `TauCeti.interpolant`, `TauCeti.interpolantVelocity`: the interpolant and its velocity.
* `TauCeti.IsInterpolantVelocity`: the conditional means of the velocity given the interpolant.

## Main results

* `TauCeti.IsInterpolantVelocity.isContinuityEquation`: the laws of the interpolant solve the
  continuity equation with every interpolant velocity, for a schedule that is absolutely continuous
  on `[a, b]` and a finite measure `π` with finite first moments.
* `TauCeti.isInterpolantVelocity_of_noise`, `TauCeti.isInterpolantVelocity_of_denoiser`: the
  velocity from the conditional mean of the source point and from that of the target point.
* `TauCeti.isInterpolantVelocity_of_condExp`, `TauCeti.exists_isInterpolantVelocity`: a conditional
  expectation of the velocity given the time and the interpolant is an interpolant velocity, so
  there is one.
* `TauCeti.isContinuityEquation_map_smul_add_smul`: the conditional path `σ t • x + m t • y`, with
  `x` drawn from a fixed law, and `TauCeti.isContinuityEquation_multivariateGaussian` for the
  standard Gaussian law.

## References

* M. S. Albergo and E. Vanden-Eijnden, *Building normalizing flows with stochastic interpolants*,
  ICLR 2023, arXiv:2209.15571.
* Y. Lipman, R. T. Q. Chen, H. Ben-Hamu, M. Nickel and M. Le, *Flow Matching for Generative
  Modeling*, ICLR 2023, arXiv:2210.02747, Theorem 3.
-/

public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TauCeti

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α β : ℝ → ℝ} {t : ℝ}

/-- The interpolant `α t • x₁ + β t • x₀` at time `t` of a pair `z = (x₀, x₁)` of a source point and
a target point. -/
noncomputable def interpolant (α β : ℝ → ℝ) (t : ℝ) (z : E × E) : E := α t • z.2 + β t • z.1

theorem interpolant_apply (α β : ℝ → ℝ) (t : ℝ) (z : E × E) :
    interpolant α β t z = α t • z.2 + β t • z.1 := (rfl)

/-- The velocity `α' t • x₁ + β' t • x₀` of the interpolant of a pair `z = (x₀, x₁)`. -/
noncomputable def interpolantVelocity (α β : ℝ → ℝ) (t : ℝ) (z : E × E) : E :=
  deriv α t • z.2 + deriv β t • z.1

theorem interpolantVelocity_apply (α β : ℝ → ℝ) (t : ℝ) (z : E × E) :
    interpolantVelocity α β t z = deriv α t • z.2 + deriv β t • z.1 := (rfl)

/-- The velocity of the interpolant is its time derivative. -/
theorem hasDerivAt_interpolant (hα : DifferentiableAt ℝ α t) (hβ : DifferentiableAt ℝ β t)
    (z : E × E) : HasDerivAt (interpolant α β · z) (interpolantVelocity α β t z) t :=
  (hα.hasDerivAt.smul_const z.2).add (hβ.hasDerivAt.smul_const z.1)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The interpolant is jointly measurable in the time and the pair. -/
theorem measurable_interpolant (hα : Measurable α) (hβ : Measurable β) :
    Measurable fun q : ℝ × (E × E) ↦ interpolant α β q.1 q.2 := by
  simp only [interpolant_apply]
  fun_prop

/-- At a fixed time the interpolant is measurable, for every schedule. -/
@[fun_prop]
theorem measurable_interpolant_right (α β : ℝ → ℝ) (t : ℝ) :
    Measurable (interpolant α β t : E × E → E) := by
  simp only [funext (interpolant_apply α β t)]
  fun_prop

/-- The velocity of the interpolant is jointly measurable in the time and the pair, for every
schedule. -/
theorem measurable_interpolantVelocity (α β : ℝ → ℝ) :
    Measurable fun q : ℝ × (E × E) ↦ interpolantVelocity α β q.1 q.2 := by
  simp only [interpolantVelocity_apply]
  fun_prop

end Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {π : Measure (E × E)} {α β : ℝ → ℝ} {w : ℝ → E → E} {a b : ℝ}

/-- `w` is an **interpolant velocity** on `(a, b)` for the schedule `α`, `β` and the law `π` of the
pair: a marginal velocity of the point masses at the interpolants, which move with the velocity
`TauCeti.interpolantVelocity`. By `TauCeti.isInterpolantVelocity_iff`, `w t (interpolant α β t z)`
is the conditional mean of `interpolantVelocity α β t z` given the interpolant, for almost every
`t ∈ (a, b)`. -/
def IsInterpolantVelocity (π : Measure (E × E)) (α β : ℝ → ℝ) (w : ℝ → E → E) (a b : ℝ) : Prop :=
  IsMarginalVelocity π (fun z t ↦ Measure.dirac (interpolant α β t z))
    (fun z t _ ↦ interpolantVelocity α β t z) w a b

theorem isInterpolantVelocity_def : IsInterpolantVelocity π α β w a b ↔
    IsMarginalVelocity π (fun z t ↦ Measure.dirac (interpolant α β t z))
      (fun z t _ ↦ interpolantVelocity α β t z) w a b := .rfl

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- A jointly measurable field `w` is an interpolant velocity if and only if, for almost every
`t ∈ (a, b)`, `w t` at the interpolant and the velocity of the interpolant have the same integral
over every event `{z | interpolant α β t z ∈ s}`. -/
theorem isInterpolantVelocity_iff : IsInterpolantVelocity π α β w a b ↔
    Measurable (uncurry w) ∧ ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ s : Set E, MeasurableSet s →
      ∫ z in interpolant α β t ⁻¹' s, w t (interpolant α β t z) ∂π =
        ∫ z in interpolant α β t ⁻¹' s, interpolantVelocity α β t z ∂π :=
  isMarginalVelocity_dirac_comp_iff (X := fun z t ↦ interpolant α β t z)
    (u := fun z t _ ↦ interpolantVelocity α β t z) (measurable_interpolant_right α β)

/-! ### The continuity equation -/

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The interpolant of a fixed pair is an absolutely continuous curve if the schedule is absolutely
continuous. -/
theorem absolutelyContinuousOnInterval_interpolant (hα : AbsolutelyContinuousOnInterval α a b)
    (hβ : AbsolutelyContinuousOnInterval β a b) (z : E × E) :
    AbsolutelyContinuousOnInterval (interpolant α β · z) a b := by
  have h {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b) (x : E) :
      AbsolutelyContinuousOnInterval (fun t ↦ f t • x) a b :=
    hf.fun_smul (LipschitzWith.const' (K := 0) x).lipschitzOnWith.absolutelyContinuousOnInterval
  exact (h hα z.2).fun_add (h hβ z.1)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Moving point masses have a finite mass over the time and the pair. -/
private theorem lintegral_dirac_univ_lt_top {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    [IsFiniteMeasure ρ] {X : Z → ℝ → E} :
    ∫⁻ z, (∫⁻ t in Ioo a b, Measure.dirac (X z t) univ) ∂ρ < ∞ := by
  simpa using ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ univ)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- At almost every time in `(a, b)` the interpolant moves with its velocity, if the schedule is
absolutely continuous on `[a, b]`. -/
theorem ae_hasDerivAt_interpolant (hα : AbsolutelyContinuousOnInterval α a b)
    (hβ : AbsolutelyContinuousOnInterval β a b) :
    ∀ᵐ t, t ∈ Ioo a b → ∀ z : E × E,
      HasDerivAt (interpolant α β · z) (interpolantVelocity α β t z) t := by
  filter_upwards [hα.ae_differentiableAt, hβ.ae_differentiableAt] with t h1 h2 ht
  have ht' : t ∈ uIcc a b := Icc_subset_uIcc (Ioo_subset_Icc_self ht)
  exact hasDerivAt_interpolant (h1 ht') (h2 ht')

/-- The velocity of the interpolant has a finite integral over the time and the pair. -/
private theorem lintegral_interpolantVelocity_lt_top
    (hα : AbsolutelyContinuousOnInterval α a b) (hβ : AbsolutelyContinuousOnInterval β a b)
    (h₀ : Integrable Prod.fst π) (h₁ : Integrable Prod.snd π) :
    ∫⁻ z, (∫⁻ t in Ioo a b, ‖interpolantVelocity α β t z‖ₑ) ∂π < ∞ := by
  have hlt {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
      ∫⁻ t in Ioo a b, ‖deriv f t‖ₑ < ∞ :=
    (hf.intervalIntegrable_deriv.1.mono_set Ioo_subset_Ioc_self).2
  calc ∫⁻ z, (∫⁻ t in Ioo a b, ‖interpolantVelocity α β t z‖ₑ) ∂π
      ≤ ∫⁻ z, (∫⁻ t in Ioo a b, ‖deriv α t‖ₑ * ‖z.2‖ₑ + ‖deriv β t‖ₑ * ‖z.1‖ₑ) ∂π := by
        gcongr with z t
        rw [interpolantVelocity_apply, ← eNorm_smul, ← eNorm_smul]
        exact eNorm_add_le _ _
    _ = (∫⁻ t in Ioo a b, ‖deriv α t‖ₑ) * ∫⁻ z, ‖z.2‖ₑ ∂π +
          (∫⁻ t in Ioo a b, ‖deriv β t‖ₑ) * ∫⁻ z, ‖z.1‖ₑ ∂π := by
        simp (disch := fun_prop) only [lintegral_add_left, lintegral_mul_const, lintegral_const_mul]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (hlt hα) h₁.2,
        ENNReal.mul_lt_top (hlt hβ) h₀.2⟩

/-- **The laws of the interpolant solve the continuity equation** on `(a, b)` with every interpolant
velocity `w`. The schedule `α`, `β` is measurable and absolutely continuous on `[a, b]`, for example
of class `C¹`, and the law `π` of the pair is a finite measure with finite first moments. -/
theorem IsInterpolantVelocity.isContinuityEquation [IsFiniteMeasure π] (hαm : Measurable α)
    (hβm : Measurable β) (hα : AbsolutelyContinuousOnInterval α a b)
    (hβ : AbsolutelyContinuousOnInterval β a b) (h₀ : Integrable Prod.fst π)
    (h₁ : Integrable Prod.snd π) (hw : IsInterpolantVelocity π α β w a b) :
    IsContinuityEquation (fun t ↦ π.map (interpolant α β t)) w a b := by
  have hX : Measurable fun q : (E × E) × ℝ ↦ interpolant α β q.2 q.1 :=
    (measurable_interpolant hαm hβm).comp measurable_swap
  have hV : Measurable fun q : (E × E) × ℝ ↦ interpolantVelocity α β q.2 q.1 :=
    (measurable_interpolantVelocity α β).comp measurable_swap
  have hμ : Measurable (uncurry fun z t ↦ Measure.dirac (interpolant α β t z)) :=
    Measure.measurable_dirac.comp hX
  have h := IsMarginalVelocity.isContinuityEquation_mixture hμ
    (hV.comp (measurable_fst.prodMk measurable_snd.fst)) lintegral_dirac_univ_lt_top
    (by simpa using lintegral_interpolantVelocity_lt_top hα hβ h₀ h₁)
    (.of_forall fun z ↦ isContinuityEquation_dirac (v := fun t _ ↦ interpolantVelocity α β t z)
      (hX.comp measurable_prodMk_left) ?_
      ((hV.comp (measurable_prodMk_left (x := z))).comp measurable_fst) ?_) hw
  · convert h using 2 with t
    exact (mixture_dirac_comp (X := fun z t ↦ interpolant α β t z)
      (measurable_interpolant_right α β t)).symm
  · exact absolutelyContinuousOnInterval_interpolant hα hβ z
  · exact (ae_hasDerivAt_interpolant hα hβ).mono fun t h ht ↦ h ht z

/-! ### The velocity from the noise and from the denoiser -/

/-- If the velocity of the interpolant is a combination of the interpolant and a function `L` of the
pair, with coefficients depending on the time, then the same combination of the position and of the
conditional mean of `L` is an interpolant velocity. -/
private theorem isInterpolantVelocity_of_linear [IsFiniteMeasure π] (hα : Measurable α)
    (hβ : Measurable β) (h₀ : Integrable Prod.fst π) (h₁ : Integrable Prod.snd π) {L : E × E → E}
    (hL : Measurable L) (hLi : Integrable L π) {m : ℝ → E → E}
    (hm : IsMarginalVelocity π (fun z t ↦ Measure.dirac (interpolant α β t z)) (fun z _ _ ↦ L z)
      m a b) {c d : ℝ → ℝ} (hc : Measurable c) (hd : Measurable d)
    (h : ∀ᵐ t, ∀ z,
      interpolantVelocity α β t z = c t • interpolant α β t z + d t • L z) :
    IsInterpolantVelocity π α β (fun t x ↦ c t • x + d t • m t x) a b := by
  have hmm : Measurable fun q : ℝ × E ↦ m q.1 q.2 := hm.measurable
  have hX : Measurable fun q : (E × E) × ℝ ↦ interpolant α β q.2 q.1 :=
    (measurable_interpolant hα hβ).comp measurable_swap
  have hμ : Measurable (uncurry fun z t ↦ Measure.dirac (interpolant α β t z)) :=
    Measure.measurable_dirac.comp hX
  have hint := hm.ae_integrable hμ (hL.comp measurable_fst) lintegral_dirac_univ_lt_top
    (by simpa [lintegral_mul_const _ hL.eNorm] using
      ENNReal.mul_lt_top hLi.2 ENNReal.ofReal_lt_top)
  refine isInterpolantVelocity_iff.2 ⟨by unfold uncurry; fun_prop, ?_⟩
  have hm' := ((isMarginalVelocity_dirac_comp_iff (X := fun z t ↦ interpolant α β t z)
    (measurable_interpolant_right α β)).1 hm).2
  filter_upwards [hm', hint, ae_restrict_of_ae h] with t ht hi htI s hs
  rw [mixture_dirac_comp (X := fun z t ↦ interpolant α β t z)
    (measurable_interpolant_right α β t)] at hi
  have hi1 : Integrable (fun z ↦ d t • m t (interpolant α β t z)) π :=
    (hi.comp_measurable (measurable_interpolant_right α β t)).smul (d t)
  have hi2 : Integrable (fun z ↦ c t • interpolant α β t z) π :=
    ((h₁.smul (α t)).add (h₀.smul (β t))).smul (c t)
  have hi3 : Integrable (fun z ↦ d t • L z) π := hLi.smul (d t)
  simp only [htI]
  rw [integral_add hi2.integrableOn hi1.integrableOn,
    integral_add hi2.integrableOn hi3.integrableOn, integral_smul (d t),
    integral_smul (d t)]
  exact congrArg (_ + d t • ·) (ht s hs)

/-- **The velocity from the noise.** Let `n` be a marginal velocity of the interpolants for the
constant fields `x₀`: `n t x` is the conditional mean of the source point `x₀` given that the
interpolant is `x`. Then `(α' t / α t) • x + (β' t - α' t β t / α t) • n t x` is an interpolant
velocity. The schedule is measurable, and the law `π` of the pair is a finite measure with finite
first moments. The schedule may vanish: `α' t = 0` at almost every `t` with `α t = 0`, and the
quotients are `0` there. -/
theorem isInterpolantVelocity_of_noise [IsFiniteMeasure π] (hα : Measurable α) (hβ : Measurable β)
    (h₀ : Integrable Prod.fst π) (h₁ : Integrable Prod.snd π)
    {n : ℝ → E → E} (hn : IsMarginalVelocity π (fun z t ↦ Measure.dirac (interpolant α β t z))
      (fun z _ _ ↦ z.1) n a b) :
    IsInterpolantVelocity π α β
      (fun t x ↦ (deriv α t / α t) • x + (deriv β t - deriv α t * β t / α t) • n t x) a b := by
  refine isInterpolantVelocity_of_linear hα hβ h₀ h₁ measurable_fst h₀ hn (by fun_prop)
    (by fun_prop) ?_
  filter_upwards [(countable_singleton (0 : ℝ)).ae_deriv_eq_zero_on_preimage α volume] with t ht z
  rw [interpolantVelocity_apply, interpolant_apply]
  by_cases h : α t = 0
  · simp [h, ht h]
  · match_scalars <;> field_simp
    ring

/-- **The velocity from the denoiser.** Let `D` be a marginal velocity of the interpolants for the
constant fields `x₁`: `D t x` is the conditional mean of the target point `x₁` given that the
interpolant is `x`. Then `(β' t / β t) • x + (α' t - α t β' t / β t) • D t x` is an interpolant
velocity. The schedule is measurable, and the law `π` of the pair is a finite measure with finite
first moments. The schedule may vanish: `β' t = 0` at almost every `t` with `β t = 0`, and the
quotients are `0` there. -/
theorem isInterpolantVelocity_of_denoiser [IsFiniteMeasure π] (hα : Measurable α)
    (hβ : Measurable β) (h₀ : Integrable Prod.fst π) (h₁ : Integrable Prod.snd π)
    {D : ℝ → E → E}
    (hD : IsMarginalVelocity π (fun z t ↦ Measure.dirac (interpolant α β t z))
      (fun z _ _ ↦ z.2) D a b) :
    IsInterpolantVelocity π α β
      (fun t x ↦ (deriv β t / β t) • x + (deriv α t - α t * deriv β t / β t) • D t x) a b := by
  refine isInterpolantVelocity_of_linear hα hβ h₀ h₁ measurable_snd h₁ hD (by fun_prop)
    (by fun_prop) ?_
  filter_upwards [(countable_singleton (0 : ℝ)).ae_deriv_eq_zero_on_preimage β volume] with t ht z
  rw [interpolantVelocity_apply, interpolant_apply]
  by_cases h : β t = 0
  · simp [h, ht h]
  · match_scalars <;> field_simp
    ring

/-! ### Conditional expectations given the time and the position -/

/-- A conditional expectation of the velocity of the interpolant given the time and the interpolant,
for the measure `dt ⊗ π` on `(a, b) × (E × E)`, is an interpolant velocity. The schedule is
measurable and absolutely continuous on `[a, b]`, and `π` is a finite measure with finite first
moments. -/
theorem isInterpolantVelocity_of_condExp [IsFiniteMeasure π] (hαm : Measurable α)
    (hβm : Measurable β) (hα : AbsolutelyContinuousOnInterval α a b)
    (hβ : AbsolutelyContinuousOnInterval β a b) (h₀ : Integrable Prod.fst π)
    (h₁ : Integrable Prod.snd π) (hw : Measurable (uncurry w))
    (h : (fun q : ℝ × (E × E) ↦ w q.1 (interpolant α β q.1 q.2))
      =ᵐ[(volume.restrict (Ioo a b)).prod π]
        ((volume.restrict (Ioo a b)).prod π)[fun q ↦ interpolantVelocity α β q.1 q.2 |
          MeasurableSpace.comap (fun q : ℝ × (E × E) ↦ (q.1, interpolant α β q.1 q.2))
            inferInstance]) :
    IsInterpolantVelocity π α β w a b := by
  have hV := measurable_interpolantVelocity (E := E) α β
  refine isMarginalVelocity_dirac_comp_of_condExp
    ((measurable_interpolant hαm hβm).comp measurable_swap) ⟨hV.aestronglyMeasurable, ?_⟩ hw h
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hV.eNorm.aemeasurable]
  exact lintegral_interpolantVelocity_lt_top hα hβ h₀ h₁

/-- **Existence of an interpolant velocity.** The schedule is measurable and absolutely continuous
on `[a, b]`, and `π` is a finite measure with finite first moments. -/
theorem exists_isInterpolantVelocity [IsFiniteMeasure π] (hαm : Measurable α) (hβm : Measurable β)
    (hα : AbsolutelyContinuousOnInterval α a b) (hβ : AbsolutelyContinuousOnInterval β a b)
    (h₀ : Integrable Prod.fst π) (h₁ : Integrable Prod.snd π) :
    ∃ w, IsInterpolantVelocity π α β w a b := by
  obtain ⟨w, hce, hw, -⟩ := exists_isContinuityEquation_map π
    (γ := fun z t ↦ interpolant α β t z) (V := fun z t ↦ interpolantVelocity α β t z)
    ((measurable_interpolant hαm hβm).comp measurable_swap)
    ((measurable_interpolantVelocity α β).comp measurable_swap)
    (.of_forall fun z ↦ absolutelyContinuousOnInterval_interpolant hα hβ z)
    (.of_forall fun z ↦ (ae_hasDerivAt_interpolant hα hβ).mono fun t h ht ↦ h ht z)
    (lintegral_interpolantVelocity_lt_top hα hβ h₀ h₁)
  exact ⟨w, isInterpolantVelocity_of_condExp hαm hβm hα hβ h₀ h₁ hce.measurable_velocity
    (.of_eq hw)⟩

/-! ### Conditional paths -/

/-- **The path `σ t • x + m t • y` of a fixed law.** Let `ν` be a finite measure on `E` with finite
first moment, `y` a point, and `m`, `σ` measurable and absolutely continuous on `[a, b]`. The laws
of `σ t • x + m t • y`, with `x` drawn from `ν`, solve the continuity equation with the
field `(σ' t / σ t) • (x - m t • y) + m' t • y`. The factor `σ` may vanish: `σ' t = 0` at almost
every `t` with `σ t = 0`, and the quotient is `0` there. -/
theorem isContinuityEquation_map_smul_add_smul {ν : Measure E} [IsFiniteMeasure ν]
    (hν : Integrable id ν) {m σ : ℝ → ℝ} (hmm : Measurable m) (hσm : Measurable σ)
    (hm : AbsolutelyContinuousOnInterval m a b) (hσ : AbsolutelyContinuousOnInterval σ a b)
    (y : E) :
    IsContinuityEquation (fun t ↦ ν.map fun x ↦ σ t • x + m t • y)
      (fun t x ↦ (deriv σ t / σ t) • (x - m t • y) + deriv m t • y) a b := by
  have hX : Measurable fun q : E × ℝ ↦ interpolant m σ q.2 (q.1, y) :=
    (measurable_interpolant hmm hσm).comp
      (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))
  -- At almost every time the field at the moving point is the velocity of the interpolant.
  have hv : ∀ᵐ t, ∀ x, (deriv σ t / σ t) • (interpolant m σ t (x, y) - m t • y) + deriv m t • y =
      interpolantVelocity m σ t (x, y) := by
    filter_upwards [(countable_singleton (0 : ℝ)).ae_deriv_eq_zero_on_preimage σ volume] with t ht x
    rw [interpolant_apply, interpolantVelocity_apply, add_sub_cancel_left, smul_smul,
      div_mul_cancel_of_imp ht, add_comm]
  have hmap : Measurable fun x : E ↦ (x, y) := measurable_prodMk_right
  have h := isContinuityEquation_map ν (γ := fun x t ↦ interpolant m σ t (x, y))
    (v := fun t x ↦ (deriv σ t / σ t) • (x - m t • y) + deriv m t • y) hX
    (by unfold uncurry; fun_prop) (.of_forall fun x ↦ absolutelyContinuousOnInterval_interpolant
      hm hσ (x, y)) (.of_forall fun x ↦ ?_) ?_
  · simpa only [interpolant_apply, add_comm] using h
  · filter_upwards [ae_hasDerivAt_interpolant (E := E) hm hσ, hv] with t h hv ht
    rw [hv x]
    exact h ht (x, y)
  · have hlt := lintegral_interpolantVelocity_lt_top (π := ν.map fun x ↦ (x, y)) hm hσ
      ((integrable_map_measure (by fun_prop) hmap.aemeasurable).2 hν)
      ((integrable_map_measure (by fun_prop) hmap.aemeasurable).2 (integrable_const y))
    have hV : Measurable fun z : E × E ↦ ∫⁻ t in Ioo a b, ‖interpolantVelocity m σ t z‖ₑ :=
      (measurable_interpolantVelocity m σ).eNorm.lintegral_prod_left'
    rw [lintegral_map hV hmap] at hlt
    refine (lintegral_congr fun x ↦ lintegral_congr_ae ?_).trans_lt hlt
    exact ae_restrict_of_ae (hv.mono fun t ht ↦ congrArg _ (ht x))

/-- **The Gaussian conditional path.** Let `m`, `σ` be measurable and absolutely continuous on
`[a, b]`. The Gaussian laws of mean `m t • y` and covariance `σ t ^ 2 • 1` solve the continuity
equation with the field `(σ' t / σ t) • (x - m t • y) + m' t • y`. -/
theorem isContinuityEquation_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m σ : ℝ → ℝ} (hmm : Measurable m) (hσm : Measurable σ)
    (hm : AbsolutelyContinuousOnInterval m a b) (hσ : AbsolutelyContinuousOnInterval σ a b)
    (y : EuclideanSpace ℝ ι) :
    IsContinuityEquation (fun t ↦ multivariateGaussian (m t • y) (σ t ^ 2 • 1))
      (fun t x ↦ (deriv σ t / σ t) • (x - m t • y) + deriv m t • y) a b := by
  have h := isContinuityEquation_map_smul_add_smul (ν := stdGaussian (EuclideanSpace ℝ ι))
    IsGaussian.integrable_id hmm hσm hm hσ y
  simpa only [EuclideanSpace.multivariateGaussian_sq_smul_one_eq_map_stdGaussian, add_comm] using h

end TauCeti
