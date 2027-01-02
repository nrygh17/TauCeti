/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Asymptotic confidence intervals with an estimated variance

If `T i` converges in law to `N(0, v)` with `v > 0` and `V i` converges in probability to `v`, then
for every real `z`

`P (|T i| ≤ z √(V i)) → N(0, 1) ([-z, z])`.

With `T i = √n (A n - m)` for an estimator `A n` of `m`, this is the asymptotic coverage of the
interval `A n ± z √(V i / n)`. The limit law is stated for a variable `Z` with law `N(0, v)`.

The variance `v` must be positive: if `T i = 0` and `V i = 0`, the probability is `1` for every `z`.

## Main results

* `MeasureTheory.TendstoInDistribution.tendsto_measureReal_abs_le_mul_sqrt`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press (1998), Example 2.9.
-/

public section

open Filter Set ProbabilityTheory
open scoped NNReal Topology

namespace MeasureTheory

variable {ι Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {l : Filter ι}

/-- **Coverage of confidence intervals with an estimated variance.** If `T i` converges in law to
`N(0, v)` with `v > 0` and `V i` converges in probability to `v`, then the probability of
`|T i| ≤ z √(V i)` converges to the mass of `[-z, z]` under `N(0, 1)`, for every real `z`. The
`V i` are almost everywhere measurable. -/
theorem TendstoInDistribution.tendsto_measureReal_abs_le_mul_sqrt [l.IsCountablyGenerated]
    {T V : ι → Ω → ℝ} {Z : Ω' → ℝ} {v : ℝ≥0} (hT : TendstoInDistribution T l Z (fun _ ↦ μ) μ')
    (hZ : HasLaw Z (gaussianReal 0 v) μ') (hv : v ≠ 0)
    (hV : TendstoInMeasure μ V l fun _ ↦ (v : ℝ)) (hVm : ∀ i, AEMeasurable (V i) μ) (z : ℝ) :
    Tendsto (fun i ↦ μ.real {ω | |T i ω| ≤ z * √(V i ω)}) l
      (𝓝 ((gaussianReal 0 1).real (Icc (-z) z))) := by
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
  -- `|T i| - z √(V i)` converges in law to `|Z| - z √v`, which has no atom at `0`.
  have h := hT.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : ℝ × ℝ ↦ |x.1| - z * √x.2) (by fun_prop) hV hVm
  have hnull : μ' ((fun ω ↦ |Z ω| - z * √(v : ℝ)) ⁻¹' frontier (Iic 0)) = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) hv
    have hsub : (fun ω ↦ |Z ω| - z * √(v : ℝ)) ⁻¹' frontier (Iic 0) ⊆
        Z ⁻¹' {z * √(v : ℝ), -(z * √(v : ℝ))} := fun ω hω ↦ by
      rw [frontier_Iic, mem_preimage, mem_singleton_iff, sub_eq_zero] at hω
      exact eq_or_eq_neg_of_abs_eq hω
    refine measure_mono_null hsub ?_
    rw [← Measure.map_apply_of_aemeasurable hZ.aemeasurable (by measurability), hZ.map_eq]
    exact (Set.toFinite _).measure_zero _
  have h' := h.tendsto_measure_preimage_of_null_frontier hnull
  have hlim : μ' ((fun ω ↦ |Z ω| - z * √(v : ℝ)) ⁻¹' Iic 0) = gaussianReal 0 1 (Icc (-z) z) := by
    have hpre : (fun ω ↦ |Z ω| - z * √(v : ℝ)) ⁻¹' Iic 0 =
        Z ⁻¹' Icc (-(z * √(v : ℝ))) (z * √(v : ℝ)) := by
      ext ω
      simp [abs_le]
    have hscale : gaussianReal 0 v = (gaussianReal 0 1).map (√(v : ℝ) * ·) := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext
        simp
    rw [hpre, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Icc, hZ.map_eq,
      hscale, Measure.map_apply (by fun_prop) measurableSet_Icc]
    congr 1
    ext x
    rw [mem_preimage, mem_Icc, mem_Icc, mul_comm z, ← mul_neg, mul_le_mul_iff_right₀ hs,
      mul_le_mul_iff_right₀ hs]
  rw [hlim] at h'
  have hset (i : ι) : (fun ω ↦ |T i ω| - z * √(V i ω)) ⁻¹' Iic 0 =
      {ω | |T i ω| ≤ z * √(V i ω)} := by
    ext ω
    simp
  simpa only [hset, Measure.real, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h'

end MeasureTheory
