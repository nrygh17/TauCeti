/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Laws of a moving random variable

If every trajectory of a family of points is continuous in the time, the laws of the positions form
a narrowly continuous curve of finite measures.
-/

public section

open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

namespace TauCeti

variable {Z T E : Type*} [MeasurableSpace Z] [TopologicalSpace T] [FirstCountableTopology T]
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {ρ : Measure Z}
  [IsFiniteMeasure ρ] {X : T → Z → E} {s : Set T}

/-- **The laws of a moving random variable form a narrowly continuous curve.** Let `ν t` be the law
of the almost everywhere measurable `X t` under a finite measure `ρ`, for `t ∈ s`. If `t ↦ X t z` is
continuous on `s` for `ρ`-almost every `z`, then `ν` is continuous on `s` in the topology of weak
convergence. -/
theorem continuousOn_finiteMeasure_of_eq_map {ν : T → FiniteMeasure E}
    (hX : ∀ t ∈ s, AEMeasurable (X t) ρ) (hν : ∀ t ∈ s, (ν t : Measure E) = ρ.map (X t))
    (hc : ∀ᵐ z ∂ρ, ContinuousOn (X · z) s) : ContinuousOn ν s := by
  intro t ht
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_
  have heq {r : T} (hr : r ∈ s) : ∫ x, f x ∂(ν r : Measure E) = ∫ z, f (X r z) ∂ρ := by
    rw [hν r hr, integral_map (hX r hr) f.continuous.measurable.aestronglyMeasurable]
  rw [heq ht]
  refine (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖) ?_ ?_
    (integrable_const _) ?_).congr' (eventually_mem_nhdsWithin.mono fun r hr ↦ (heq hr).symm)
  · exact eventually_mem_nhdsWithin.mono fun r hr ↦
      (f.continuous.measurable.comp_aemeasurable (hX r hr)).aestronglyMeasurable
  · exact .of_forall fun r ↦ .of_forall fun z ↦ f.norm_coe_le_norm _
  · exact hc.mono fun z hz ↦ (f.continuous.tendsto _).comp (hz t ht)

end TauCeti
