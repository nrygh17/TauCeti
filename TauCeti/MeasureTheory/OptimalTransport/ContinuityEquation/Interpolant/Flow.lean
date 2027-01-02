/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Interpolant
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Uniqueness
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Map

/-!
# The flow of an interpolant velocity

If an interpolant velocity is continuous in time and uniformly Lipschitz in space, its flow moves
the law of the interpolant at the initial time to the law at every later time. On `[0, 1]`, with
`α 0 = 0 = β 1` and `α 1 = 1 = β 0`, the flow at time `1` transports the law of the source points to
the law of the target points.

## Main results

* `TauCeti.IsInterpolantVelocity.map_interpolant_eq_map_flow`: the laws of the interpolant are the
  images of the initial law under the flow.
* `TauCeti.IsInterpolantVelocity.map_snd_eq_map_flow_map_fst`: the flow transports the source law to
  the target law.

## References

* X. Liu, C. Gong and Q. Liu, *Flow Straight and Fast: Learning to Generate and Transfer Data with
  Rectified Flow*, ICLR 2023, arXiv:2209.03003, Theorem 3.3.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {π : Measure (E × E)} [IsFiniteMeasure π] {α β : ℝ → ℝ}
  {w φ : ℝ → E → E} {a b : ℝ} {K : ℝ≥0}

/-- **The flow of an interpolant velocity transports the laws of the interpolant.** Let the schedule
be measurable and absolutely continuous on `[a, b]`, let the law `π` of the pair be a finite measure
with finite first moments, and let `w` be an interpolant velocity which is continuous in time and
`K`-Lipschitz in space on `[a, b]`, with flow `φ`. Then the law of the interpolant at time
`t ∈ [a, b]` is the image of its law at time `a` under `φ t`. -/
theorem IsInterpolantVelocity.map_interpolant_eq_map_flow (hw : IsInterpolantVelocity π α β w a b)
    (hφ : IsFlowOn w φ a b) (hαm : Measurable α) (hβm : Measurable β)
    (hα : AbsolutelyContinuousOnInterval α a b) (hβ : AbsolutelyContinuousOnInterval β a b)
    (h₀ : Integrable Prod.fst π) (h₁ : Integrable Prod.snd π)
    (hcont : ∀ x, ContinuousOn (w · x) (Icc a b)) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (w s))
    {t : ℝ} (ht : t ∈ Icc a b) :
    π.map (interpolant α β t) = (π.map (interpolant α β a)).map (φ t) := by
  let ν : ℝ → FiniteMeasure E := fun t ↦ ⟨π.map (interpolant α β t), inferInstance⟩
  have hν : ContinuousOn ν (Icc a b) := continuousOn_finiteMeasure_of_eq_map (ρ := π)
    (fun t _ ↦ (measurable_interpolant_right α β t).aemeasurable) (fun _ _ ↦ rfl)
    (.of_forall fun z ↦ (absolutelyContinuousOnInterval_interpolant hα hβ z).continuousOn.mono
      Icc_subset_uIcc)
  exact hφ.eq_map_of_isContinuityEquation (ν := ν)
    (hw.isContinuityEquation hαm hβm hα hβ h₀ h₁) hν hcont hLip ht

/-- **The flow of an interpolant velocity transports the source law to the target law.** Let
`α 0 = 0 = β 1` and `α 1 = 1 = β 0`, let the schedule be measurable and absolutely continuous on
`[0, 1]`, let the law `π` of the pair be a finite measure with finite first moments, and let `w` be
an interpolant velocity which is continuous in time and `K`-Lipschitz in space on `[0, 1]`, with
flow `φ`. Then `φ 1` maps the law of the source points to the law of the target points. -/
theorem IsInterpolantVelocity.map_snd_eq_map_flow_map_fst (hw : IsInterpolantVelocity π α β w 0 1)
    (hφ : IsFlowOn w φ 0 1) (hαm : Measurable α) (hβm : Measurable β)
    (hα : AbsolutelyContinuousOnInterval α 0 1) (hβ : AbsolutelyContinuousOnInterval β 0 1)
    (h₀ : Integrable Prod.fst π) (h₁ : Integrable Prod.snd π)
    (hcont : ∀ x, ContinuousOn (w · x) (Icc 0 1)) (hLip : ∀ s ∈ Icc 0 1, LipschitzWith K (w s))
    (hα0 : α 0 = 0) (hβ0 : β 0 = 1) (hα1 : α 1 = 1) (hβ1 : β 1 = 0) :
    π.map Prod.snd = (π.map Prod.fst).map (φ 1) := by
  have h := hw.map_interpolant_eq_map_flow hφ hαm hβm hα hβ h₀ h₁ hcont hLip
    (right_mem_Icc.2 zero_le_one)
  have h0 : interpolant α β 0 = (Prod.fst : E × E → E) := by
    ext z
    simp [interpolant_apply, hα0, hβ0]
  have h1 : interpolant α β 1 = (Prod.snd : E × E → E) := by
    ext z
    simp [interpolant_apply, hα1, hβ1]
  rwa [h0, h1] at h

end TauCeti
