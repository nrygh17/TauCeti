/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.GrandCanonical.BoltzmannGrad
public import TauCeti.Examples.Dynamics.HardSphere.GrandCanonical
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Dynamics.HardSphere.Configurations.Integral

/-!
# Checks for the correlation functions of hard spheres

* **The ideal gas.** For `ε = 0`, `μ = 2` and `∫ f = 1` the expected number of ordered pairs of
  distinct particles is `4`, the square of the expected number `2` of particles.
* **One site.** If the position space is a point, then the correlation function of order `1` is
  `f / (1 + μ ∫ f)`, and that of order `2` is `0`.
* **No activity.** For `μ = 0` the correlation function of order `1` vanishes, so the lower bound
  needs `μ ≠ 0`.
* **Infinite mass.** For `f = 1 / 10` on the line with `ε = μ = 1` the partition function is
  infinite and the correlation function vanishes, so the lower bound needs a finite partition
  function.
* **The Boltzmann–Grad scaling.** In dimension `3` with `ε = 1 / 100` and `μ = 10000`, a density
  `f` with `∫ f = 1` and a spatial density at most `1` has between `9580` and `10000` particles on
  average. In dimension `0` the lower bound fails.
-/

public section

open HardSphere TauCeti.HardSphere MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Examples.HardSphereCorrelation

section Pseudo

variable {X V : Type*} [PseudoMetricSpace X] [MeasureSpace X] [MeasureSpace V]

/-- **Check: the ideal gas** with `μ = 2`, `f` measurable and `∫ f = 1` has `4` ordered pairs of
distinct particles on average. -/
theorem lintegral_pairs_zero_two [SecondCountableTopology X] [OpensMeasurableSpace X]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure V)] {f : X × V → ℝ≥0∞}
    (hf : Measurable f) (h : ∫⁻ z, f z = 1) :
    ∫⁻ q, (q.1.descFactorial 2 : ℕ) ∂grandCanonical 0 2 f = 4 := by
  rw [lintegral_descFactorial_grandCanonical hf]
  simp only [initialCorrelation_of_nonpos hf (by simp [h]) le_rfl
    (by simp : (2 : ℝ≥0) = 0 → 2 = 0)]
  have h₂ := setLIntegral_hardCoreSet_prod_of_nonpos hf.aemeasurable le_rfl 2
  rw [hardCoreSet_eq_univ_of_nonpos le_rfl, Measure.restrict_univ] at h₂
  rw [h₂, h]
  norm_num

/-- **Check: one site.** The correlation function of order `1` is `f / (1 + μ ∫ f)`. -/
theorem initialCorrelation_one_of_subsingleton [Subsingleton X] {ε : ℝ} (hε : 0 < ε) {μ : ℝ≥0}
    (hμ : μ ≠ 0) (f : X × V → ℝ≥0∞) (Z : Fin 1 → X × V) :
    initialCorrelation ε μ f 1 Z = f (Z 0) / (1 + μ * ∫⁻ z, f z) := by
  have h₀ (p : ℕ) (hp : p ≠ 0) (Y : Fin p → X × V) :
      grandCanonicalDensity ε μ f (1 + p) (Fin.append Z Y) = 0 := by
    refine grandCanonicalDensity_of_notMem ?_
    rw [hardCoreSet_eq_empty_of_subsingleton hε (by omega)]
    exact notMem_empty _
  rw [initialCorrelation_def, finCorrelation_def, tsum_eq_single 0 fun p hp ↦ by simp [h₀ p hp],
    Measure.pi_of_empty _ Fin.elim0, lintegral_dirac, grandCanonicalDensity_def,
    GrandCanonical.partitionFunction_of_subsingleton hε, hardCoreSet_eq_univ_of_le_one le_rfl]
  simp [Fin.append_elim0, div_eq_mul_inv, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hμ) ENNReal.coe_ne_top]

/-- **Check: one site** cannot carry two particles: the correlation function of order `2` is `0`. -/
theorem initialCorrelation_two_of_subsingleton [Subsingleton X] {ε : ℝ} (hε : 0 < ε) (μ : ℝ≥0)
    (f : X × V → ℝ≥0∞) (Z : Fin 2 → X × V) : initialCorrelation ε μ f 2 Z = 0 := by
  refine initialCorrelation_of_notMem ?_
  rw [hardCoreSet_eq_empty_of_subsingleton hε le_rfl]
  exact notMem_empty _

/-- **Check: the lower bound needs `μ ≠ 0`.** For `μ = 0` and `f (z 0) ≠ 0` the inequality
`(1 - μ ∫ f) f ≤ F_1` of
`TauCeti.HardSphere.one_sub_mul_indicator_prod_le_initialCorrelation` fails. -/
theorem not_one_sub_mul_le_zero_activity (ε : ℝ) (f : X × V → ℝ≥0∞) {Z : Fin 1 → X × V}
    (hZ : f (Z 0) ≠ 0) :
    ¬(1 - ((0 : ℝ≥0) : ℝ≥0∞) * ∑ i, ∫⁻ z in Metric.ball (Z i).1 ε ×ˢ univ, f z) *
      (hardCoreSet ε 1).indicator (fun Z ↦ ∏ i, f (Z i)) Z ≤ initialCorrelation ε 0 f 1 Z := by
  simpa [hardCoreSet_eq_univ_of_le_one] using hZ

end Pseudo

/-- **Check: the lower bound needs a finite partition function.** On the line with the constant
density `1 / 10`, `ε = 1` and `μ = 1`, the left side is `(1 - 2 / 10) / 10` and the right side
is `0`. -/
theorem not_one_sub_mul_le_infinite_mass {V : Type*} [MeasureSpace V]
    [IsProbabilityMeasure (volume : Measure V)] (Z : Fin 1 → ℝ × V) :
    ¬(1 - ((1 : ℝ≥0) : ℝ≥0∞) * ∑ i, ∫⁻ _ in Metric.ball (Z i).1 1 ×ˢ (univ : Set V), 10⁻¹) *
      (hardCoreSet 1 1).indicator (fun _ : Fin 1 → ℝ × V ↦ ∏ _ : Fin 1, (10 : ℝ≥0∞)⁻¹) Z ≤
        initialCorrelation 1 1 (fun _ : ℝ × V ↦ (10 : ℝ≥0∞)⁻¹) 1 Z := by
  have h : partitionFunction 1 1 (fun _ : ℝ × V ↦ (10 : ℝ≥0∞)⁻¹) = ∞ := by
    refine top_le_iff.1 (le_trans ?_ (one_add_le_partitionFunction _ _ _))
    rw [lintegral_const, Measure.volume_eq_prod, ← univ_prod_univ, Measure.prod_prod]
    simp [ENNReal.mul_top]
  have h₂ : (10 : ℝ≥0∞)⁻¹ * ENNReal.ofReal 2 < 1 := by
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.div_lt_iff (by simp) (by simp)]
    norm_num
  rw [initialCorrelation_eq_zero h]
  simpa [hardCoreSet_eq_univ_of_le_one, Measure.volume_eq_prod, Measure.prod_prod,
    one_add_one_eq_two, tsub_eq_zero_iff_le] using h₂

/-- **Check: the Boltzmann–Grad scaling** in dimension `3` with `ε = 1 / 100` and `μ = 10000`. For a
density `f` with `∫ f = 1` and a spatial density at most `1` the expected number of particles,
divided by `10000`, is between `0.958` and `1`. -/
theorem boltzmannGrad_three {X V : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
    [BorelSpace X] [FlatPositionSpace 3 X] [MeasureSpace V] [SigmaFinite (volume : Measure V)]
    {f : X × V → ℝ≥0∞} (hf : Measurable f) (h : ∫⁻ z, f z = 1)
    (hR : essSup (fun x ↦ ∫⁻ v, f (x, v)) volume ≤ 1)
    (hρ : ENNReal.ofReal (1 / 100) ≤ FlatPositionSpace.radius 3 X) :
    ENNReal.ofReal 0.958 ≤ ENNReal.ofReal ((1 / 100) ^ 2) *
        ∫⁻ q, (q.1 : ℝ≥0∞) ∂grandCanonical (1 / 100) 10000 f ∧
      ENNReal.ofReal ((1 / 100) ^ 2) *
        ∫⁻ q, (q.1 : ℝ≥0∞) ∂grandCanonical (1 / 100) 10000 f ≤ 1 := by
  have h₁ := boltzmannGrad_scaling (d := 3) (ε := 1 / 100) (μ := 10000) (by norm_num) hf
    (by simp [h]) (by norm_num) hρ (by norm_num)
  rw [h, mul_one] at h₁
  refine ⟨le_trans ?_ h₁.1, h₁.2⟩
  calc ENNReal.ofReal 0.958
      ≤ ENNReal.ofReal (1 - Real.pi * 4 / 3 * (1 / 100)) :=
        ENNReal.ofReal_le_ofReal (by linarith [Real.pi_lt_d2])
    _ = 1 - volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) * ENNReal.ofReal (1 / 100) := by
        rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_sub _ (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        simp
    _ ≤ _ := tsub_le_tsub_left (mul_le_of_le_one_right' hR) _

/-- **Check: the lower bound of the Boltzmann–Grad scaling fails in dimension `0`.** There the
position space is a point and `μ ε ^ (d - 1) = 1` is `μ = 1`. For `∫ f = 1` the expected number of
particles is `1 / 2`, but the bound would be `1 - ε`. Here `ε = 1 / 4` and `f = 1`. -/
theorem not_boltzmannGrad_zero {V : Type*} [MeasureSpace V]
    [IsProbabilityMeasure (volume : Measure V)] :
    ¬(1 - volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1) * ENNReal.ofReal (1 / 4) *
        essSup (fun _ : EuclideanSpace ℝ (Fin 0) ↦ ∫⁻ _ : V, 1) volume) *
          ∫⁻ _ : EuclideanSpace ℝ (Fin 0) × V, 1 ≤
      ENNReal.ofReal ((1 / 4) ^ (0 - 1)) * ∫⁻ q, (q.1 : ℝ≥0∞) ∂grandCanonical (1 / 4) 1
        (fun _ : EuclideanSpace ℝ (Fin 0) × V ↦ 1) := by
  have hv : (volume : Measure (EuclideanSpace ℝ (Fin 0))) univ = 1 := by
    simp [volume_euclideanSpace_eq_dirac]
  have : IsProbabilityMeasure (volume : Measure (EuclideanSpace ℝ (Fin 0))) := ⟨hv⟩
  have hb : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = univ := by
    ext x
    simp [Subsingleton.elim x 0]
  have hN := lintegral_descFactorial_grandCanonical
    (f := fun _ : EuclideanSpace ℝ (Fin 0) × V ↦ 1) measurable_const (1 / 4) 1 1
  simp only [Nat.descFactorial_one, initialCorrelation_one_of_subsingleton (by norm_num : (0 : ℝ) <
    1 / 4) one_ne_zero] at hN
  rw [hN, hb, hv]
  have h : (2 : ℝ≥0∞)⁻¹ + 4⁻¹ < 1 := by
    rw [← ENNReal.inv_two_add_inv_two]
    exact ENNReal.add_lt_add_left (by simp) (ENNReal.inv_lt_inv.2 (by norm_num))
  simpa [one_add_one_eq_two] using h

end TauCeti.Examples.HardSphereCorrelation
