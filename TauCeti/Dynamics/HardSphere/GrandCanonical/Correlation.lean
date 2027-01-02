/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.GrandCanonical.Basic
public import TauCeti.MeasureTheory.Integral.FinMarginal.Correlation
import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.Dynamics.HardSphere.Configurations.Integral
import TauCeti.Dynamics.HardSphere.Configurations.Measure
import TauCeti.MeasureTheory.MeasurableSpace.Sigma

/-!
# Correlation functions of the grand canonical ensemble of hard spheres

Let `W_N` be the density `TauCeti.HardSphere.grandCanonicalDensity ε μ f N` of `N` hard spheres of
diameter `ε` with the activity `μ` and the one-particle density `f`. The correlation function of
order `n` of the grand canonical ensemble is, in the scaling by the activity,

`F_n(Z) = μ ^ (-n) ∑_p (1 / p!) ∫ W_{n + p}(Z, z_1, …, z_p) dz_1 ⋯ dz_p`.

It satisfies `𝔼 ∑ h(z_{i_1}, …, z_{i_n}) = μ ^ n ∫ F_n h`, with the sum over the `n`-tuples of
distinct particles. The particles are independent apart from the exclusion, so the correlation
functions are explicit: `F_n(Z)` is `∏ᵢ f (zᵢ)` on the closed hard-core set, multiplied by the
probability that no particle of the ensemble is at a distance less than `ε` from a position in `Z`.
The defect to `∏ᵢ f (zᵢ)` is therefore at most `μ ∑ᵢ ∫ f` over the balls of radius `ε` around the
positions.

The one-particle density `f` is measurable throughout the results on integrals.

## Main definitions

* `TauCeti.HardSphere.initialCorrelation ε μ f n`: the correlation function of order `n`. It belongs
  to the ensemble at the time `0`; the dynamics is not used.

## Main results

* `TauCeti.HardSphere.lintegral_sum_embedding_grandCanonical`: the expectation of a sum over the
  `n`-tuples of distinct particles.
* `TauCeti.HardSphere.initialCorrelation_eq_indicator_mul`: the explicit formula.
* `TauCeti.HardSphere.initialCorrelation_le_indicator`,
  `TauCeti.HardSphere.one_sub_mul_indicator_prod_le_initialCorrelation`: the bounds.

## References

* T. Bodineau, I. Gallagher, L. Saint-Raymond and S. Simonella, *Statistical dynamics of a hard
  sphere gas: fluctuating Boltzmann equation and large deviations*, Ann. of Math. **198** (2023);
  arXiv:2008.10403v2, (1.1.9), (1.1.10) and (1.1.11).
* Y. Deng, Z. Hani and X. Ma, *Long time derivation of the Boltzmann equation from hard sphere
  dynamics*, arXiv:2408.07818, (1.11).
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal NNReal Nat

namespace TauCeti.HardSphere

open _root_.HardSphere

variable {X V : Type*} [PseudoMetricSpace X] {ε : ℝ} {n : ℕ}

/-- Two configurations together satisfy the exclusion if and only if each of them does and every
particle of one is at a distance at least `ε` from every particle of the other. -/
theorem append_mem_hardCoreSet_iff {p : ℕ} {Z : Fin n → X × V} {Y : Fin p → X × V} :
    Fin.append Z Y ∈ hardCoreSet ε (n + p) ↔
      Z ∈ hardCoreSet ε n ∧ Y ∈ hardCoreSet ε p ∧ ∀ i j, ε ≤ dist (Z i).1 (Y j).1 := by
  simp only [mem_hardCoreSet_iff]
  refine ⟨fun h ↦ ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j ↦ ?_⟩, fun ⟨h₁, h₂, h₃⟩ i j ↦ ?_⟩
  · simpa using h ((Fin.castAdd_injective n p).ne hij)
  · simpa using h ((Fin.natAdd_injective p n).ne hij)
  · have hij : Fin.castAdd p i ≠ Fin.natAdd n j := Fin.ne_of_val_ne (by
      rw [Fin.val_castAdd, Fin.val_natAdd]
      omega)
    simpa using h hij
  · induction i using Fin.addCases <;> induction j using Fin.addCases <;> intro hij
    · simpa using h₁ (ne_of_apply_ne _ hij)
    · simpa using h₃ _ _
    · simpa [dist_comm] using h₃ _ _
    · simpa using h₂ (ne_of_apply_ne _ hij)

variable [MeasureSpace X] [MeasureSpace V] {μ : ℝ≥0} {f : X × V → ℝ≥0∞}

/-- The correlation function `μ ^ (-n) ∑_p (1 / p!) ∫ W_{n + p}(Z, z_1, …, z_p) dz_1 ⋯ dz_p` of
order `n` of the grand canonical ensemble of hard spheres, with the densities
`W_N = grandCanonicalDensity ε μ f N`. For `μ = 0` and `n ≠ 0` it is `0`. -/
def initialCorrelation (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) (n : ℕ) (Z : Fin n → X × V) : ℝ≥0∞ :=
  ((μ : ℝ≥0∞) ^ n)⁻¹ * finCorrelation volume (grandCanonicalDensity ε μ f) n Z

/-- The defining formula of `initialCorrelation`. -/
theorem initialCorrelation_def (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) (n : ℕ) (Z : Fin n → X × V) :
    initialCorrelation ε μ f n Z =
      ((μ : ℝ≥0∞) ^ n)⁻¹ * finCorrelation volume (grandCanonicalDensity ε μ f) n Z := (rfl)

/-- Without activity the correlation functions of positive order vanish. -/
@[simp]
theorem initialCorrelation_zero_activity (hn : n ≠ 0) (ε : ℝ) (f : X × V → ℝ≥0∞)
    (Z : Fin n → X × V) : initialCorrelation ε 0 f n Z = 0 := by
  rw [initialCorrelation_def, finCorrelation_eq_zero, mul_zero]
  simp [grandCanonicalDensity_def, hn]

/-- The correlation function is the unscaled one divided by `μ ^ n`, also for `μ = 0`. -/
theorem pow_mul_initialCorrelation (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) (n : ℕ)
    (Z : Fin n → X × V) : (μ : ℝ≥0∞) ^ n * initialCorrelation ε μ f n Z =
      finCorrelation volume (grandCanonicalDensity ε μ f) n Z := by
  by_cases h : (μ : ℝ≥0∞) ^ n = 0
  · rw [h, zero_mul, finCorrelation_eq_zero]
    simp [grandCanonicalDensity_def, pow_add, h]
  · rw [initialCorrelation_def, ENNReal.mul_inv_cancel_left h (by simp)]

/-- If the partition function is infinite, then the correlation functions vanish. -/
theorem initialCorrelation_eq_zero (h : partitionFunction ε μ f = ∞) (n : ℕ) :
    initialCorrelation ε μ f n = 0 := by
  ext Z
  rw [initialCorrelation_def, finCorrelation_eq_zero, mul_zero, Pi.zero_apply]
  simp [grandCanonicalDensity_def, h]

/-- The correlation functions vanish off the closed hard-core set. -/
@[simp]
theorem initialCorrelation_of_notMem {Z : Fin n → X × V} (hZ : Z ∉ hardCoreSet ε n) :
    initialCorrelation ε μ f n Z = 0 := by
  rw [initialCorrelation_def, finCorrelation_eq_zero, mul_zero]
  exact fun p Y ↦ grandCanonicalDensity_of_notMem fun h ↦ hZ (append_mem_hardCoreSet_iff.1 h).1

/-- The correlation functions do not depend on the labels of the particles. -/
@[simp]
theorem initialCorrelation_comp_perm (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞)
    (σ : Equiv.Perm (Fin n)) (Z : Fin n → X × V) :
    initialCorrelation ε μ f n (Z ∘ σ) = initialCorrelation ε μ f n Z := by
  rw [initialCorrelation_def, initialCorrelation_def,
    finCorrelation_comp_perm fun _ ↦ grandCanonicalDensity_comp_perm ε μ f]

variable [SecondCountableTopology X] [OpensMeasurableSpace X] [SigmaFinite (volume : Measure X)]
  [SigmaFinite (volume : Measure V)]

/-- The correlation functions are measurable. -/
@[fun_prop]
theorem measurable_initialCorrelation (hf : Measurable f) (ε : ℝ) (μ : ℝ≥0) (n : ℕ) :
    Measurable (initialCorrelation ε μ f n) := by
  simp only [funext (initialCorrelation_def ε μ f n)]
  exact (measurable_finCorrelation (measurable_grandCanonicalDensity hf ε μ) n).const_mul _

/-- **Sums over tuples of distinct particles.** Let `f` be measurable. The expectation of the sum of
`h(z_{i_1}, …, z_{i_n})` over the distinct labels `i_1, …, i_n` is `μ ^ n ∫ F_n h`, with the
correlation function `F_n` of order `n`. -/
theorem lintegral_sum_embedding_grandCanonical (hf : Measurable f) (ε : ℝ) (μ : ℝ≥0)
    {h : (Fin n → X × V) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ q, ∑ a : Fin n ↪ Fin q.1, h (q.2 ∘ a) ∂grandCanonical ε μ f =
      (μ : ℝ≥0∞) ^ n * ∫⁻ Z, initialCorrelation ε μ f n Z * h Z := by
  rw [grandCanonical_def, ← lintegral_const_mul' _ _ (by simp)]
  simp only [← mul_assoc, pow_mul_initialCorrelation]
  exact lintegral_sum_embedding_eq_finCorrelation (measurable_grandCanonicalDensity hf ε μ)
    (fun _ ↦ grandCanonicalDensity_comp_perm ε μ f) hh

/-- **Factorial moments.** For a measurable `f` the expected number of `n`-tuples of distinct
particles is the integral of the correlation function of order `n`, multiplied by `μ ^ n`. -/
theorem lintegral_descFactorial_grandCanonical (hf : Measurable f) (ε : ℝ) (μ : ℝ≥0) (n : ℕ) :
    ∫⁻ q, (q.1.descFactorial n : ℕ) ∂grandCanonical ε μ f =
      (μ : ℝ≥0∞) ^ n * ∫⁻ Z, initialCorrelation ε μ f n Z := by
  simpa [Fintype.card_embedding_eq] using
    lintegral_sum_embedding_grandCanonical (n := n) hf ε μ (measurable_const (a := (1 : ℝ≥0∞)))

/-! ### The explicit formula -/

omit [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure V)] in
/-- The event that no particle is at a distance less than `ε` from a position in `Z` is measurable.
-/
theorem measurableSet_forall_le_dist (ε : ℝ) (Z : Fin n → X × V) :
    MeasurableSet {q : Σ N : ℕ, Fin N → X × V | ∀ i j, ε ≤ dist (Z i).1 (q.2 j).1} := by
  refine TauCeti.measurableSet_sigma_iff.2 fun N ↦ ?_
  have h : Sigma.mk N ⁻¹' {q : Σ N : ℕ, Fin N → X × V | ∀ i j, ε ≤ dist (Z i).1 (q.2 j).1} =
      ⋂ i, ⋂ j, {Y : Fin N → X × V | ε ≤ dist (Z i).1 (Y j).1} := by
    ext Y
    simp
  rw [h]
  exact .iInter fun i ↦ .iInter fun j ↦ measurableSet_le measurable_const
    (measurable_const.dist (measurable_fst.comp (measurable_pi_apply j)))

/-- **The correlation functions of hard spheres.** Let `f` be measurable. For `μ ≠ 0`, or `n = 0`,
the correlation function of order `n` is `∏ᵢ f (zᵢ)` on the closed hard-core set, multiplied by the
probability that no particle of the ensemble is at a distance less than `ε` from a position in `Z`.
-/
theorem initialCorrelation_eq_indicator_mul (hf : Measurable f) (hμ : μ = 0 → n = 0) (ε : ℝ)
    (Z : Fin n → X × V) : initialCorrelation ε μ f n Z =
      (hardCoreSet ε n).indicator (fun Z ↦ ∏ i, f (Z i)) Z *
        grandCanonical ε μ f {q | ∀ i j, ε ≤ dist (Z i).1 (q.2 j).1} := by
  by_cases hZ : Z ∈ hardCoreSet ε n
  swap
  · simp [hZ]
  have hA := measurableSet_forall_le_dist ε Z
  rw [indicator_of_mem hZ, ← lintegral_indicator_one hA, lintegral_grandCanonical hf.aemeasurable,
    initialCorrelation_def, finCorrelation_def, div_eq_mul_inv, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  have hm : Measurable fun Y : Fin p → X × V ↦ (hardCoreSet ε p).indicator (fun Y ↦
      (∏ i, f (Y i)) * {q : Σ N : ℕ, Fin N → X × V | ∀ i j, ε ≤ dist (Z i).1 (q.2 j).1}.indicator
        1 ⟨p, Y⟩) Y :=
    ((by fun_prop : Measurable fun Y : Fin p → X × V ↦ ∏ i, f (Y i)).mul
      ((measurable_one.indicator hA).comp (measurable_sigmaMk p))).indicator
        (measurableSet_hardCoreSet ε p)
  have h (Y : Fin p → X × V) : grandCanonicalDensity ε μ f (n + p) (Fin.append Z Y) =
      (μ : ℝ≥0∞) ^ n * μ ^ p * (∏ i, f (Z i)) * (partitionFunction ε μ f)⁻¹ *
        (hardCoreSet ε p).indicator (fun Y ↦ (∏ i, f (Y i)) *
          {q : Σ N : ℕ, Fin N → X × V | ∀ i j, ε ≤ dist (Z i).1 (q.2 j).1}.indicator 1 ⟨p, Y⟩)
            Y := by
    have hi := append_mem_hardCoreSet_iff (ε := ε) (Z := Z) (Y := Y)
    by_cases hY : Y ∈ hardCoreSet ε p
    · by_cases hY' : ∀ i j, ε ≤ dist (Z i).1 (Y j).1
      · rw [grandCanonicalDensity_def, indicator_of_mem (hi.2 ⟨hZ, hY, hY'⟩), indicator_of_mem hY,
          indicator_of_mem (by exact hY'), Fin.prod_univ_add, pow_add, div_eq_mul_inv]
        simp only [Fin.append_left, Fin.append_right, Pi.one_apply]
        ring
      · rw [grandCanonicalDensity_of_notMem fun h ↦ hY' (hi.1 h).2.2, indicator_of_mem hY,
          indicator_of_notMem (by exact hY'), mul_zero, mul_zero]
    · rw [grandCanonicalDensity_of_notMem fun h ↦ hY (hi.1 h).2.1, indicator_of_notMem hY, mul_zero]
  simp only [h]
  rw [lintegral_const_mul _ hm, lintegral_indicator (measurableSet_hardCoreSet ε p), ← volume_pi]
  generalize ∫⁻ Y : Fin p → X × V in hardCoreSet ε p, _ = J
  have hμ' : ((μ : ℝ≥0∞) ^ n)⁻¹ * μ ^ n = 1 := ENNReal.inv_mul_cancel (by simpa using hμ) (by simp)
  calc _ = ((μ : ℝ≥0∞) ^ n)⁻¹ * μ ^ n * ((p ! : ℝ≥0∞)⁻¹ * (μ ^ p * (∏ i, f (Z i)) *
        (partitionFunction ε μ f)⁻¹ * J)) := by ring
    _ = _ := by
        rw [hμ', one_mul, div_eq_mul_inv]
        ring

/-- **The ideal gas.** For `ε ≤ 0`, a measurable density `f` with a finite integral, and `μ ≠ 0` or
`n = 0`, the correlation function of order `n` is `∏ᵢ f (zᵢ)`. -/
theorem initialCorrelation_of_nonpos (hf : Measurable f) (hfi : ∫⁻ z, f z ≠ ∞) (hε : ε ≤ 0)
    (hμ : μ = 0 → n = 0) (Z : Fin n → X × V) : initialCorrelation ε μ f n Z = ∏ i, f (Z i) := by
  have := isProbabilityMeasure_grandCanonical hf.aemeasurable hfi ε μ
  have h (q : Σ N : ℕ, Fin N → X × V) : ∀ i j, ε ≤ dist (Z i).1 (q.2 j).1 :=
    fun i j ↦ hε.trans dist_nonneg
  simp [initialCorrelation_eq_indicator_mul hf hμ, hardCoreSet_eq_univ_of_nonpos hε, h]

/-! ### Bounds -/

/-- For a measurable `f` the correlation function is at most `∏ᵢ f (zᵢ)` on the closed hard-core
set. -/
theorem initialCorrelation_le_indicator (hf : Measurable f) (ε : ℝ) (μ : ℝ≥0)
    (Z : Fin n → X × V) :
    initialCorrelation ε μ f n Z ≤ (hardCoreSet ε n).indicator (fun Z ↦ ∏ i, f (Z i)) Z := by
  by_cases hμ : μ = 0 → n = 0
  · rw [initialCorrelation_eq_indicator_mul hf hμ]
    refine mul_le_of_le_one_right' ?_
    by_cases h : partitionFunction ε μ f = ∞
    · simp [grandCanonical_eq_zero h]
    · have := isProbabilityMeasure_grandCanonical_of_ne_top h
      exact prob_le_one
  · push Not at hμ
    simp [hμ.1, hμ.2]

/-- For a measurable `f` the correlation function is at most `∏ᵢ f (zᵢ)`. -/
theorem initialCorrelation_le (hf : Measurable f) (ε : ℝ) (μ : ℝ≥0) (Z : Fin n → X × V) :
    initialCorrelation ε μ f n Z ≤ ∏ i, f (Z i) :=
  (initialCorrelation_le_indicator hf ε μ Z).trans (indicator_le_self _ _ Z)

/-- For a measurable `f` the expected number of `n`-tuples of distinct particles is at most
`(μ ∫ f) ^ n`, its value for the ideal gas. -/
theorem lintegral_descFactorial_grandCanonical_le (hf : Measurable f) (ε : ℝ) (μ : ℝ≥0) (n : ℕ) :
    ∫⁻ q, (q.1.descFactorial n : ℕ) ∂grandCanonical ε μ f ≤ (μ * ∫⁻ z, f z) ^ n := by
  rw [lintegral_descFactorial_grandCanonical hf, mul_pow,
    ← setLIntegral_hardCoreSet_prod_of_nonpos hf.aemeasurable le_rfl n,
    hardCoreSet_eq_univ_of_nonpos le_rfl, Measure.restrict_univ]
  gcongr with Z
  exact initialCorrelation_le hf ε μ Z

/-- For a measurable `f` the probability that a particle is in the measurable set `B` is at most
`μ ∫ f` over `B`. -/
theorem grandCanonical_exists_mem_le (hf : Measurable f) (ε : ℝ) (μ : ℝ≥0) {B : Set (X × V)}
    (hB : MeasurableSet B) :
    grandCanonical ε μ f {q | ∃ j, q.2 j ∈ B} ≤ μ * ∫⁻ z in B, f z := by
  have hm : MeasurableSet {q : Σ N : ℕ, Fin N → X × V | ∃ j, q.2 j ∈ B} := by
    refine TauCeti.measurableSet_sigma_iff.2 fun N ↦ ?_
    simp only [preimage_ofPred_eq, ofPred_exists]
    exact .iUnion fun j ↦ measurable_pi_apply j hB
  have hh : Measurable fun Z : Fin 1 → X × V ↦ B.indicator (1 : X × V → ℝ≥0∞) (Z 0) :=
    (measurable_one.indicator hB).comp (measurable_pi_apply 0)
  calc _ = ∫⁻ q, {q : Σ N : ℕ, Fin N → X × V | ∃ j, q.2 j ∈ B}.indicator 1 q
        ∂grandCanonical ε μ f := (lintegral_indicator_one hm).symm
    _ ≤ ∫⁻ q, ∑ a : Fin 1 ↪ Fin q.1, B.indicator (1 : X × V → ℝ≥0∞) ((q.2 ∘ a) 0)
        ∂grandCanonical ε μ f := by
      refine lintegral_mono fun q ↦ ?_
      by_cases hq : q ∈ {q : Σ N : ℕ, Fin N → X × V | ∃ j, q.2 j ∈ B}
      swap
      · simp [indicator_of_notMem hq]
      obtain ⟨j, hj⟩ := id hq
      rw [indicator_of_mem hq]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le)
        (Finset.mem_univ (⟨fun _ ↦ j, injective_of_subsingleton _⟩ : Fin 1 ↪ Fin q.1)))
      simp [hj]
    _ = μ * ∫⁻ Z, initialCorrelation ε μ f 1 Z * B.indicator (1 : X × V → ℝ≥0∞) (Z 0) := by
      rw [lintegral_sum_embedding_grandCanonical hf ε μ hh, pow_one]
    _ ≤ μ * ∫⁻ Z in hardCoreSet ε 1, ∏ i, B.indicator f (Z i) := by
      rw [hardCoreSet_eq_univ_of_le_one le_rfl, Measure.restrict_univ]
      gcongr with Z
      refine (mul_le_mul_left (initialCorrelation_le hf ε μ Z) _).trans_eq ?_
      by_cases h : Z 0 ∈ B <;> simp [h]
    _ = _ := by rw [setLIntegral_hardCoreSet_one, lintegral_indicator hB]

/-- **The defect of the correlation functions.** Let `f` be measurable. If the partition function is
finite and `μ ≠ 0`, or
`n = 0`, then the correlation function of order `n` is at least the fraction `1 - μ ∑ᵢ ∫ f` of
`∏ᵢ f (zᵢ)` on the closed hard-core set, with the integrals over the states with a position at a
distance less than `ε` from that of `zᵢ`. -/
theorem one_sub_mul_indicator_prod_le_initialCorrelation (hf : Measurable f)
    (h : partitionFunction ε μ f ≠ ∞) (hμ : μ = 0 → n = 0) (Z : Fin n → X × V) :
    (1 - μ * ∑ i, ∫⁻ z in Metric.ball (Z i).1 ε ×ˢ univ, f z) *
      (hardCoreSet ε n).indicator (fun Z ↦ ∏ i, f (Z i)) Z ≤ initialCorrelation ε μ f n Z := by
  have := isProbabilityMeasure_grandCanonical_of_ne_top h
  have hA := measurableSet_forall_le_dist (V := V) ε Z
  have hc : {q : Σ N : ℕ, Fin N → X × V | ∀ i j, ε ≤ dist (Z i).1 (q.2 j).1}ᶜ =
      ⋃ i, {q | ∃ j, q.2 j ∈ Metric.ball (Z i).1 ε ×ˢ univ} := by
    ext q
    simp [dist_comm]
  rw [initialCorrelation_eq_indicator_mul hf hμ, mul_comm]
  gcongr
  rw [tsub_le_iff_right, ← prob_add_prob_compl (μ := grandCanonical ε μ f) hA, hc, Finset.mul_sum]
  gcongr
  exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    grandCanonical_exists_mem_le hf ε μ (Metric.isOpen_ball.measurableSet.prod .univ))

end TauCeti.HardSphere
