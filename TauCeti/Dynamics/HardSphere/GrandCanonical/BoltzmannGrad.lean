/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.EssSup
public import TauCeti.Dynamics.HardSphere.GrandCanonical.Correlation
public import TauCeti.Dynamics.HardSphere.PositionSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Dynamics.HardSphere.Configurations.CollisionNull
import TauCeti.Dynamics.HardSphere.Configurations.Integral
import TauCeti.Dynamics.HardSphere.PositionSpace.Measure

/-!
# Initial chaos and the Boltzmann–Grad scaling of hard spheres

Consider the grand canonical ensemble of hard spheres of diameter `ε` with the activity `μ` and the
one-particle density `f` on a flat position space of dimension `d`. Let `R` be the essential
supremum of the spatial density `x ↦ ∫ f (x, v) dv`, and `ω` the volume of the unit ball. For `ε` up
to the injectivity radius the correlation function `F_n` of order `n` satisfies, on the closed
hard-core set,

`(1 - n μ ω ε ^ d R) ∏ᵢ f (zᵢ) ≤ F_n(Z) ≤ ∏ᵢ f (zᵢ)`.

In the Boltzmann–Grad scaling `μ ε ^ (d - 1) = 1` the defect is of order `ε`. Hence the expected
number of particles is `μ ∫ f` up to the relative error `ω ε R`. More generally, if `ε → 0` and
`μ ε ^ d → 0`, then the correlation functions converge to the product `∏ᵢ f (zᵢ)`, at every
configuration with distinct positions and in `L¹`: the particles become independent.

The density `f` is measurable with a finite integral, `0 ≤ ε`, and the results on the expected
number of particles and on the convergence in `L¹` need `d ≠ 0`.

## Main results

* `TauCeti.HardSphere.one_sub_mul_indicator_prod_le_of_le_radius`: the lower bound.
* `TauCeti.HardSphere.boltzmannGrad_scaling`: the expected number of particles in the Boltzmann–Grad
  scaling.
* `TauCeti.HardSphere.tendsto_initialCorrelation`,
  `TauCeti.HardSphere.tendsto_lintegral_prod_sub_initialCorrelation`: **initial chaos**.

## References

* T. Bodineau, I. Gallagher, L. Saint-Raymond and S. Simonella, *Statistical dynamics of a hard
  sphere gas: fluctuating Boltzmann equation and large deviations*, Ann. of Math. **198** (2023);
  arXiv:2008.10403v2, (1.1.8).
* Y. Deng, Z. Hani and X. Ma, *Long time derivation of the Boltzmann equation from hard sphere
  dynamics*, arXiv:2408.07818, (1.12).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

variable {X V : Type*} [MeasureSpace V] [SigmaFinite (volume : Measure V)] {f : X × V → ℝ≥0∞}

/-- The integral of `f` over the states with a position in the measurable set `s` is at most the
volume of `s`, multiplied by the essential supremum of the spatial density `x ↦ ∫ f (x, v) dv`. -/
theorem setLIntegral_prod_univ_le_mul_essSup [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    (hf : Measurable f) (s : Set X) :
    ∫⁻ z in s ×ˢ univ, f z ≤ volume s * essSup (fun x ↦ ∫⁻ v, f (x, v)) volume := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hf.aemeasurable, mul_comm, ← setLIntegral_const]
  exact lintegral_mono_ae (ae_restrict_of_ae (ENNReal.ae_le_essSup _))

variable {d : ℕ} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X] [BorelSpace X]
  [FlatPositionSpace d X] {ε : ℝ} {μ : ℝ≥0} {n : ℕ}

variable (d) in
/-- **The defect of the correlation functions on a flat position space.** Let `f` be measurable, let
`0 ≤ ε` be at most the injectivity radius, `∫ f < ∞`, and `μ ≠ 0` or `n = 0`. Then on the closed
hard-core set the correlation function of order `n` is at least `(1 - n μ ω ε ^ d R) ∏ᵢ f (zᵢ)`,
with the volume `ω` of the unit ball and the essential supremum `R` of the spatial density. -/
theorem one_sub_mul_indicator_prod_le_of_le_radius (hf : Measurable f) (hfi : ∫⁻ z, f z ≠ ∞)
    (hε : 0 ≤ ε) (hρ : ENNReal.ofReal ε ≤ radius d X) (hμ : μ = 0 → n = 0) (Z : Fin n → X × V) :
    (1 - n * (ENNReal.ofReal (μ * ε ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        essSup (fun x ↦ ∫⁻ v, f (x, v)) volume)) *
      (hardCoreSet ε n).indicator (fun Z ↦ ∏ i, f (Z i)) Z ≤ initialCorrelation ε μ f n Z := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have := sigmaFinite_volume (d := d) (X := X)
  refine le_trans ?_ (one_sub_mul_indicator_prod_le_initialCorrelation hf
    (partitionFunction_ne_top hf.aemeasurable hfi ε μ) hμ Z)
  refine mul_le_mul_left (tsub_le_tsub_left ?_ _) _
  have hball (x : X) : volume (Metric.ball x ε) ≤ ENNReal.ofReal (ε ^ d) *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rcases hε.eq_or_lt with rfl | hε'
    · simp
    · rw [volume_ball_eq (d := d) x hρ, Measure.addHaar_ball_of_pos _ _ hε',
        finrank_euclideanSpace_fin]
  have h (i : Fin n) : ∫⁻ z in Metric.ball (Z i).1 ε ×ˢ univ, f z ≤ ENNReal.ofReal (ε ^ d) *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        essSup (fun x ↦ ∫⁻ v, f (x, v)) volume :=
    (setLIntegral_prod_univ_le_mul_essSup hf _).trans (mul_le_mul_left (hball _) _)
  refine (mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ h i) _).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul μ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  ring

variable (d) in
/-- The distance of the correlation function of order `n` to `∏ᵢ f (zᵢ)` on the closed hard-core set
is at most the fraction `n μ ω ε ^ d R` of it, with the notation and the hypotheses of
`TauCeti.HardSphere.one_sub_mul_indicator_prod_le_of_le_radius`. -/
theorem indicator_prod_sub_initialCorrelation_le (hf : Measurable f) (hfi : ∫⁻ z, f z ≠ ∞)
    (hε : 0 ≤ ε) (hρ : ENNReal.ofReal ε ≤ radius d X) (hμ : μ = 0 → n = 0) (Z : Fin n → X × V) :
    (hardCoreSet ε n).indicator (fun Z ↦ ∏ i, f (Z i)) Z - initialCorrelation ε μ f n Z ≤
      n * (ENNReal.ofReal (μ * ε ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        essSup (fun x ↦ ∫⁻ v, f (x, v)) volume) *
      (hardCoreSet ε n).indicator (fun Z ↦ ∏ i, f (Z i)) Z := by
  rw [tsub_le_iff_left]
  refine le_trans ?_ (add_le_add_left
    (one_sub_mul_indicator_prod_le_of_le_radius d hf hfi hε hρ hμ Z) _)
  rw [← add_mul]
  exact le_mul_of_one_le_left' le_tsub_add

/-- **The Boltzmann–Grad scaling.** Let `f` be measurable with `∫ f < ∞`, let `d ≠ 0`, let `0 ≤ ε`
be at most the injectivity radius and `μ ε ^ (d - 1) = 1`. Then `ε ^ (d - 1)` times the expected
number of particles is between `(1 - ω ε R) ∫ f` and `∫ f`, with the volume `ω` of the unit ball and
the essential supremum `R` of the spatial density `x ↦ ∫ f (x, v) dv`. -/
theorem boltzmannGrad_scaling (hd : d ≠ 0) (hf : Measurable f) (hfi : ∫⁻ z, f z ≠ ∞) (hε : 0 ≤ ε)
    (hρ : ENNReal.ofReal ε ≤ radius d X) (hμ : μ * ε ^ (d - 1) = 1) :
    (1 - volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * ENNReal.ofReal ε *
        essSup (fun x ↦ ∫⁻ v, f (x, v)) volume) * ∫⁻ z, f z ≤
      ENNReal.ofReal (ε ^ (d - 1)) * ∫⁻ q, (q.1 : ℝ≥0∞) ∂grandCanonical ε μ f ∧
    ENNReal.ofReal (ε ^ (d - 1)) * ∫⁻ q, (q.1 : ℝ≥0∞) ∂grandCanonical ε μ f ≤ ∫⁻ z, f z := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have := sigmaFinite_volume (d := d) (X := X)
  have hμ₀ : μ ≠ 0 := by
    rintro rfl
    simp at hμ
  have h₁ : ENNReal.ofReal (ε ^ (d - 1)) * μ = 1 := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), mul_comm, hμ,
      ENNReal.ofReal_one]
  have hN : ENNReal.ofReal (ε ^ (d - 1)) * ∫⁻ q, (q.1 : ℝ≥0∞) ∂grandCanonical ε μ f =
      ∫⁻ Z, initialCorrelation ε μ f 1 Z := by
    have h := lintegral_descFactorial_grandCanonical hf ε μ 1
    simp only [Nat.descFactorial_one, pow_one] at h
    rw [h, ← mul_assoc, h₁, one_mul]
  have hf₁ : ∫⁻ Z : Fin 1 → X × V, (hardCoreSet ε 1).indicator (fun Z ↦ ∏ i, f (Z i)) Z =
      ∫⁻ z, f z := by
    rw [hardCoreSet_eq_univ_of_le_one le_rfl, indicator_univ, ← setLIntegral_hardCoreSet_one ε f,
      hardCoreSet_eq_univ_of_le_one le_rfl, Measure.restrict_univ]
  have hεd : (μ : ℝ) * ε ^ d = ε := by
    rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hd), pow_succ, ← mul_assoc, hμ, one_mul]
  rw [hN, ← hf₁]
  refine ⟨?_, lintegral_mono fun Z ↦ initialCorrelation_le_indicator hf ε μ Z⟩
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun Z ↦ ?_
  have h := one_sub_mul_indicator_prod_le_of_le_radius d (μ := μ) hf hfi hε hρ (by simp [hμ₀]) Z
  rwa [hεd, Nat.cast_one, one_mul, mul_comm (ENNReal.ofReal ε)] at h

section Limit

variable {ι : Type*} {l : Filter ι} {e : ι → ℝ} {m : ι → ℝ≥0}

variable (d) in
/-- **Initial chaos.** Let `f` be measurable, `∫ f < ∞`, and let the spatial density `x ↦ ∫ f (x, v)
dv` be essentially bounded. If the diameter tends to `0` from above and `μ ε ^ d → 0` with `μ ≠ 0`,
then the correlation function of order `n` converges to `∏ᵢ f (zᵢ)` at every configuration with
distinct positions. In the Boltzmann–Grad scaling `μ ε ^ (d - 1) = 1` one has `μ ε ^ d = ε → 0`. -/
theorem tendsto_initialCorrelation (hf : Measurable f) (hfi : ∫⁻ z, f z ≠ ∞)
    (hR : essSup (fun x ↦ ∫⁻ v, f (x, v)) volume ≠ ∞) (he : Tendsto e l (𝓝[>] 0))
    (hm : ∀ᶠ i in l, m i ≠ 0) (hme : Tendsto (fun i ↦ m i * e i ^ d) l (𝓝 0)) {Z : Fin n → X × V}
    (hZ : Injective fun i ↦ (Z i).1) :
    Tendsto (fun i ↦ initialCorrelation (e i) (m i) f n Z) l (𝓝 (∏ i, f (Z i))) := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have := sigmaFinite_volume (d := d) (X := X)
  have he₀ := tendsto_nhdsWithin_iff.1 he
  have hlow : Tendsto (fun i ↦ (1 - n * (ENNReal.ofReal (m i * e i ^ d) *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        essSup (fun x ↦ ∫⁻ v, f (x, v)) volume)) * ∏ i, f (Z i)) l (𝓝 (∏ i, f (Z i))) := by
    have h₁ := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hme) (b :=
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) (.inr measure_ball_lt_top.ne)
    have h₂ := ENNReal.Tendsto.const_mul (a := (n : ℝ≥0∞))
      (ENNReal.Tendsto.mul_const h₁ (.inr hR)) (.inr (by simp))
    have h₃ := ENNReal.Tendsto.mul_const (b := ∏ i, f (Z i))
      (ENNReal.Tendsto.sub tendsto_const_nhds h₂ (.inl ENNReal.one_ne_top)) (.inl (by simp))
    simpa using h₃
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (.of_forall fun i ↦ initialCorrelation_le hf _ _ Z)
  have hdist : ∀ᶠ r in 𝓝 (0 : ℝ), Z ∈ hardCoreSet r n := by
    simp only [mem_hardCoreSet_iff, Pairwise]
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · filter_upwards [eventually_le_nhds (dist_pos.2 (hZ.ne hij))] with r hr _ using hr
  have hrad : ∀ᶠ r in 𝓝 (0 : ℝ), ENNReal.ofReal r ≤ radius d X :=
    (ENNReal.tendsto_ofReal tendsto_id).eventually_le_const (by simpa using radius_pos)
  filter_upwards [he₀.1.eventually hdist, he₀.1.eventually hrad, he₀.2, hm] with i h₁ h₂ h₃ h₄
  simpa [indicator_of_mem h₁] using
    one_sub_mul_indicator_prod_le_of_le_radius d hf hfi (mem_Ioi.1 h₃).le h₂ (by simp [h₄]) Z

/-- In a flat position space of positive dimension the positions of almost every configuration are
distinct. -/
theorem ae_injective_positions (hd : d ≠ 0) (n : ℕ) :
    ∀ᵐ Z : Fin n → X × V, Injective fun i ↦ (Z i).1 := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have := sigmaFinite_volume (d := d) (X := X)
  have hS (x : X) : volume (Metric.sphere x 0) = 0 := by
    refine measure_mono_null Metric.sphere_subset_closedBall ?_
    rw [volume_closedBall_eq (d := d) x (by simpa using radius_pos),
      Measure.addHaar_closedBall _ _ le_rfl]
    simp [hd]
  simp only [Injective, ae_all_iff]
  intro i j
  by_cases hij : i = j
  · simp [hij]
  · have h := Measure.pi_pairContact_eq_zero volume (volume : Measure V) hS hij
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with Z hZ hZ'
    exact (hZ (by simp [hZ'])).elim

/-- **Initial chaos in `L¹`.** Let `d ≠ 0`. Under the hypotheses of
`TauCeti.HardSphere.tendsto_initialCorrelation` the correlation function of order `n` converges to
`∏ᵢ f (zᵢ)` in `L¹`. The difference is nonnegative by
`TauCeti.HardSphere.initialCorrelation_le`. -/
theorem tendsto_lintegral_prod_sub_initialCorrelation [l.IsCountablyGenerated] (hd : d ≠ 0)
    (hf : Measurable f) (hfi : ∫⁻ z, f z ≠ ∞)
    (hR : essSup (fun x ↦ ∫⁻ v, f (x, v)) volume ≠ ∞) (he : Tendsto e l (𝓝[>] 0))
    (hm : ∀ᶠ i in l, m i ≠ 0) (hme : Tendsto (fun i ↦ m i * e i ^ d) l (𝓝 0)) (n : ℕ) :
    Tendsto (fun i ↦ ∫⁻ Z : Fin n → X × V, ∏ k, f (Z k) - initialCorrelation (e i) (m i) f n Z) l
      (𝓝 0) := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have := sigmaFinite_volume (d := d) (X := X)
  have hint : ∫⁻ Z : Fin n → X × V, ∏ k, f (Z k) ≠ ∞ := by
    rw [← Measure.restrict_univ (μ := volume), ← hardCoreSet_eq_univ_of_nonpos le_rfl,
      setLIntegral_hardCoreSet_prod_of_nonpos hf.aemeasurable le_rfl]
    exact ENNReal.pow_ne_top hfi
  have hmeas : Measurable fun Z : Fin n → X × V ↦ ∏ k, f (Z k) := by fun_prop
  rw [← lintegral_zero (μ := (volume : Measure (Fin n → X × V)))]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun Z ↦ ∏ k, f (Z k))
    (.of_forall fun i ↦ hmeas.sub (measurable_initialCorrelation hf _ _ n))
    (.of_forall fun i ↦ .of_forall fun Z ↦ tsub_le_self) hint ?_
  filter_upwards [ae_injective_positions hd n, ae_lt_top hmeas hint] with Z hZ hZ'
  simpa using ENNReal.Tendsto.sub tendsto_const_nhds
    (tendsto_initialCorrelation d hf hfi hR he hm hme hZ) (.inl hZ'.ne)

end Limit

end TauCeti.HardSphere
