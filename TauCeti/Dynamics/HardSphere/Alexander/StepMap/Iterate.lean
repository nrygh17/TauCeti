/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Alexander.StepMap.Basic
public import TauCeti.Geometry.Euclidean.Volume.UnitBall
import TauCeti.Dynamics.HardSphere.Alexander.StepMap.Measure
import TauCeti.Dynamics.HardSphere.Configurations.Measure

/-!
# Iteration of the step map of hard spheres

Fix a step `δ > 0` and a bound `R` of the velocities. The step map `Φ_δ`
(`TauCeti.HardSphere.stepMap`) moves the configurations of the set `S_{δ,R}`
(`TauCeti.HardSphere.shortTimeSet`) along their hard-sphere trajectories for the time `δ`. To follow
a configuration up to a time `t` one iterates it, and this fails if one of the iterates
`Φ_δ^j Z` with `j δ < t` is not in `S_{δ,R}`. This file bounds the volume of the configurations with
positions in `K` and velocities in the ball of radius `R` that fail in this way, the set
`TauCeti.HardSphere.stepFailureSet`.

As long as no step fails, the iterate `Φ_δ^j` is injective and preserves volume, the kinetic energy
is conserved, and every particle has moved by at most `j R δ ≤ R t`. So the configurations that
fail first at the step `j` have at most the volume of the configurations outside `S_{δ,R}` with
positions in the closed `R t`-neighbourhood of `K`, which is of order `δ²`
(`TauCeti.HardSphere.volume_sdiff_shortTimeSet_le`). There are `⌈t / δ⌉` steps, so that the sum over
the steps is of order `δ`. This is the estimate behind Alexander's theorem, by which almost every
configuration has a trajectory for all times.

## Main definitions

* `TauCeti.HardSphere.stepFailureSet`: the configurations that fail a step before the time `t`.

## Main results

* `TauCeti.HardSphere.volume_image_iterate_stepMap`: the iterates of the step map preserve volume as
  long as no step fails.
* `TauCeti.HardSphere.volume_stepFailureSet_le`: the explicit bound, `⌈t / δ⌉` times the volume
  excluded from one step.
* `TauCeti.HardSphere.exists_forall_volume_stepFailureSet_le`: for a bounded set `K` of positions,
  the volume is at most `C δ` with a constant `C` that does not depend on `δ`.

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  §4.1 (the proof of Proposition 4.1.1).
* R. K. Alexander, *The infinite hard sphere system*, PhD thesis, University of California, Berkeley
  (1975).
-/

public section

noncomputable section

open Bornology Function MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X] {ε δ R t : ℝ} {K : Set X} {j : ℕ}

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The configurations that **fail a step before the time `t`**: the weakly separated configurations
with positions in `K` and velocities in the ball of radius `R` for which some iterate `Φ_δ^j Z` of
the step map, with `j δ < t`, is not in `S_{δ,R}`. -/
def stepFailureSet (d : ℕ) [FlatPositionSpace d X] (ε δ R t : ℝ) (K : Set X) (N : ℕ) :
    Set (Fin N → X × E[d]) :=
  {Z | Z ∈ hardCoreSet ε N ∧ (∀ l, (Z l).1 ∈ K) ∧ ∑ l, ‖(Z l).2‖ ^ 2 ≤ R ^ 2 ∧
    ∃ j : ℕ, j * δ < t ∧ (stepMap d ε (ε + 2 * R * δ) δ)^[j] Z ∉ shortTimeSet d ε δ R N}

@[simp]
theorem mem_stepFailureSet_iff {Z : Fin N → X × E[d]} :
    Z ∈ stepFailureSet d ε δ R t K N ↔
      Z ∈ hardCoreSet ε N ∧ (∀ l, (Z l).1 ∈ K) ∧ ∑ l, ‖(Z l).2‖ ^ 2 ≤ R ^ 2 ∧
        ∃ j : ℕ, j * δ < t ∧ (stepMap d ε (ε + 2 * R * δ) δ)^[j] Z ∉ shortTimeSet d ε δ R N :=
  Iff.rfl

/-- There are fewer failures before an earlier time and for a smaller set of positions. -/
@[gcongr]
theorem stepFailureSet_mono {s : ℝ} {K' : Set X} (hst : s ≤ t) (hK : K ⊆ K') :
    stepFailureSet d ε δ R s K N ⊆ stepFailureSet d ε δ R t K' N :=
  fun _ ⟨hZ, hZK, hR, j, hj, h⟩ ↦ ⟨hZ, fun l ↦ hK (hZK l), hR, j, hj.trans_le hst, h⟩

/-- No step of length `δ ≥ 0` is made before the time `0`. -/
@[simp]
theorem stepFailureSet_zero (hδ : 0 ≤ δ) :
    (stepFailureSet d ε δ R 0 K N : Set (Fin N → X × E[d])) = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, _, _, j, hj, _⟩ ↦ by
    have := mul_nonneg j.cast_nonneg hδ
    linarith

/-! ### The iterates before a failure -/

/-- As long as no step fails, the iterates of the step map stay weakly separated, keep the kinetic
energy, and have moved every particle by at most `R δ` in each step. -/
private theorem iterate_stepMap_mem (hε : 0 ≤ ε) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hρ : ENNReal.ofReal (ε + 4 * R * δ) < radius d X) {Z : Fin N → X × E[d]}
    (hZ : Z ∈ hardCoreSet ε N)
    (hj : ∀ i < j, (stepMap d ε (ε + 2 * R * δ) δ)^[i] Z ∈ shortTimeSet d ε δ R N) :
    (stepMap d ε (ε + 2 * R * δ) δ)^[j] Z ∈ hardCoreSet ε N ∧
      ∑ l, ‖((stepMap d ε (ε + 2 * R * δ) δ)^[j] Z l).2‖ ^ 2 = ∑ l, ‖(Z l).2‖ ^ 2 ∧
        ∀ l, dist ((stepMap d ε (ε + 2 * R * δ) δ)^[j] Z l).1 (Z l).1 ≤ R * (j * δ) := by
  induction j with
  | zero => simpa using hZ
  | succ j ih =>
    obtain ⟨-, henergy, hdist⟩ := ih fun i hi ↦ hj i (hi.trans j.lt_succ_self)
    have hjS := hj j j.lt_succ_self
    rw [iterate_succ_apply']
    refine ⟨(isTrajectory_stepMap hε hR hρ hjS).mem_hardCoreSet δ ⟨hδ, le_rfl⟩, ?_, fun l ↦ ?_⟩
    · rw [sum_norm_sq_stepMap (pairwise_nearPairs_of_mem_shortTimeSet hjS), henergy]
    · refine (dist_triangle _ _ _).trans
        ((add_le_add (dist_stepMap_fst_le hε hR hjS hδ l) (hdist l)).trans_eq ?_)
      push_cast
      ring

/-- The image of a Borel subset of `S_{δ,R}` under the step map is Borel. -/
private theorem measurableSet_image_stepMap (hε : 0 ≤ ε) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hρ : ENNReal.ofReal (ε + 4 * R * δ) < radius d X) {A : Set (Fin N → X × E[d])}
    (hAS : A ⊆ shortTimeSet d ε δ R N) (hA : MeasurableSet A) :
    MeasurableSet (stepMap d ε (ε + 2 * R * δ) δ '' A) := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have : BorelSpace (X × E[d]) := Prod.borelSpace
  have : BorelSpace (Fin N → X × E[d]) := Pi.borelSpace
  have : MeasurableSpace.CountablySeparated (Fin N → X × E[d]) :=
    MeasurableSpace.countablySeparated_of_separatesPoints
  exact hA.image_of_measurable_injOn (measurable_stepMap _ _ _)
    ((injOn_stepMap hε hR hρ ⟨hδ, le_rfl⟩).mono hAS)

/-- **The iterates of the step map preserve volume as long as no step fails**: if the iterates
`Φ_δ^i Z`, for `i < j`, of the configurations of a Borel set `A` are in `S_{δ,R}`, then the image of
`A` under `Φ_δ^j` is Borel and has the volume of `A`. -/
theorem volume_image_iterate_stepMap (hε : 0 ≤ ε) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hρ : ENNReal.ofReal (ε + 4 * R * δ) < radius d X) {A : Set (Fin N → X × E[d])}
    (hA : MeasurableSet A)
    (hj : ∀ Z ∈ A, ∀ i < j, (stepMap d ε (ε + 2 * R * δ) δ)^[i] Z ∈ shortTimeSet d ε δ R N) :
    MeasurableSet ((stepMap d ε (ε + 2 * R * δ) δ)^[j] '' A) ∧
      volume ((stepMap d ε (ε + 2 * R * δ) δ)^[j] '' A) = volume A := by
  induction j with
  | zero => simpa using hA
  | succ j ih =>
    obtain ⟨hm, hvol⟩ := ih fun Z hZ i hi ↦ hj Z hZ i (hi.trans j.lt_succ_self)
    have hS : (stepMap d ε (ε + 2 * R * δ) δ)^[j] '' A ⊆ shortTimeSet d ε δ R N :=
      image_subset_iff.2 fun Z hZ ↦ hj Z hZ j j.lt_succ_self
    rw [iterate_succ', image_comp]
    exact ⟨measurableSet_image_stepMap hε hR hδ hρ hS hm,
      (volume_image_stepMap hε hR hρ ⟨hδ, le_rfl⟩ hS hm).trans hvol⟩

/-! ### The volume of the failures -/

/-- The configurations that fail first at the step `j` have at most the volume excluded from one
step, for positions in the closed `R t`-neighbourhood of `K`. -/
private theorem volume_firstFailure_le (hε : 0 < ε) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hρ : ENNReal.ofReal (ε + 4 * R * δ) < radius d X) (hK : IsClosed K) (hjt : j * δ ≤ t) :
    volume {Z : Fin N → X × E[d] | (Z ∈ hardCoreSet ε N ∧ (∀ l, (Z l).1 ∈ K) ∧
        ∑ l, ‖(Z l).2‖ ^ 2 ≤ R ^ 2) ∧
      (∀ i < j, (stepMap d ε (ε + 2 * R * δ) δ)^[i] Z ∈ shortTimeSet d ε δ R N) ∧
        (stepMap d ε (ε + 2 * R * δ) δ)^[j] Z ∉ shortTimeSet d ε δ R N} ≤
      N ^ 3 * volume (cthickening (R * t) K) ^ (N - 2) *
        (unitBallVolume d * ENNReal.ofReal ((ε + 2 * R * δ) ^ d - ε ^ d)) ^ 2 *
          (unitBallVolume (N * d) * ENNReal.ofReal R ^ (N * d)) := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  set F := {Z : Fin N → X × E[d] | (Z ∈ hardCoreSet ε N ∧ (∀ l, (Z l).1 ∈ K) ∧
    ∑ l, ‖(Z l).2‖ ^ 2 ≤ R ^ 2) ∧
      (∀ i < j, (stepMap d ε (ε + 2 * R * δ) δ)^[i] Z ∈ shortTimeSet d ε δ R N) ∧
        (stepMap d ε (ε + 2 * R * δ) δ)^[j] Z ∉ shortTimeSet d ε δ R N}
  have hpre (i : ℕ) : MeasurableSet
      ((stepMap d ε (ε + 2 * R * δ) δ)^[i] ⁻¹' shortTimeSet (X := X) d ε δ R N) :=
    (measurable_stepMap _ _ _).iterate i measurableSet_shortTimeSet
  have hF : MeasurableSet F := by
    have h1 : MeasurableSet {Z : Fin N → X × E[d] | ∀ l, (Z l).1 ∈ K} := by
      simp only [ofPred_forall]
      exact .iInter fun l ↦ (by fun_prop : Measurable fun Z : Fin N → X × E[d] ↦ (Z l).1)
        hK.measurableSet
    have h2 : MeasurableSet {Z : Fin N → X × E[d] | ∀ i < j,
        (stepMap d ε (ε + 2 * R * δ) δ)^[i] Z ∈ shortTimeSet d ε δ R N} := by
      simp only [ofPred_forall]
      exact .iInter fun i ↦ .iInter fun _ ↦ hpre i
    have h3 : Measurable fun Z : Fin N → X × E[d] ↦ ∑ l, ‖(Z l).2‖ ^ 2 := by fun_prop
    exact ((measurableSet_hardCoreSet ε N).inter
      (h1.inter (measurableSet_le h3 measurable_const))).inter (h2.inter (hpre j).compl)
  rw [← (volume_image_iterate_stepMap hε.le hR hδ hρ hF fun Z hZ ↦ hZ.2.1).2]
  refine (measure_mono ?_).trans (volume_sdiff_shortTimeSet_le hε hR hδ
    ((ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hR hδ])).trans_lt hρ) _ N)
  rintro _ ⟨Z, ⟨⟨hZ, hZK, hZR⟩, hS, hnS⟩, rfl⟩
  obtain ⟨hcore, henergy, hdist⟩ := iterate_stepMap_mem hε.le hR hδ hρ hZ hS
  exact ⟨⟨hcore, fun l ↦ mem_cthickening_of_dist_le _ _ _ _ (hZK l)
    ((hdist l).trans (mul_le_mul_of_nonneg_left hjt hR)), henergy.trans_le hZR⟩, hnS⟩

/-- **The volume of the configurations that fail a step before the time `t`** is at most the number
`⌈t / δ⌉` of the steps times the volume excluded from one step, where the positions are taken in the
closed `R t`-neighbourhood of `K`. Here `ε > 0`, `R ≥ 0`, `δ > 0` and `ε + 4 R δ` is below the
injectivity radius. The set `K` is arbitrary. -/
theorem volume_stepFailureSet_le (hε : 0 < ε) (hR : 0 ≤ R) (hδ : 0 < δ)
    (hρ : ENNReal.ofReal (ε + 4 * R * δ) < radius d X) (t : ℝ) (K : Set X) (N : ℕ) :
    volume (stepFailureSet d ε δ R t K N : Set (Fin N → X × E[d])) ≤
      ⌈t / δ⌉₊ * (N ^ 3 * volume (cthickening (R * t) K) ^ (N - 2) *
        (unitBallVolume d * ENNReal.ofReal ((ε + 2 * R * δ) ^ d - ε ^ d)) ^ 2 *
          (unitBallVolume (N * d) * ENNReal.ofReal R ^ (N * d))) := by
  classical
  have hsub : (stepFailureSet d ε δ R t K N : Set (Fin N → X × E[d])) ⊆
      ⋃ j ∈ Finset.range ⌈t / δ⌉₊, {Z | (Z ∈ hardCoreSet ε N ∧ (∀ l, (Z l).1 ∈ closure K) ∧
        ∑ l, ‖(Z l).2‖ ^ 2 ≤ R ^ 2) ∧
        (∀ i < j, (stepMap d ε (ε + 2 * R * δ) δ)^[i] Z ∈ shortTimeSet d ε δ R N) ∧
          (stepMap d ε (ε + 2 * R * δ) δ)^[j] Z ∉ shortTimeSet d ε δ R N} := by
    rintro Z ⟨hZ, hZK, hZR, hex⟩
    -- The first step that fails.
    have hfirst := Nat.find_spec hex
    refine mem_iUnion₂.2 ⟨Nat.find hex, Finset.mem_range.2
      (Nat.lt_ceil.2 ((lt_div_iff₀ hδ).2 hfirst.1)),
      ⟨hZ, fun l ↦ subset_closure (hZK l), hZR⟩, fun i hi ↦ ?_, hfirst.2⟩
    have hi' := Nat.find_min hex hi
    by_contra h
    refine hi' ⟨lt_of_le_of_lt ?_ hfirst.1, h⟩
    gcongr
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun j hj ↦ ?_).trans_eq
    (by rw [Finset.card_range, nsmul_eq_mul])
  have hjt := (lt_div_iff₀ hδ).1 (Nat.lt_ceil.1 (Finset.mem_range.1 hj))
  simpa only [cthickening_closure] using
    volume_firstFailure_le hε hR hδ.le hρ isClosed_closure hjt.le

/-- **The volume of the configurations that fail a step is of order `δ`.** For `ε > 0`, `R ≥ 0` and
a bounded set `K` of positions there is a finite constant `C`, which depends on `ε`, `R`, `t`, `K`
and the number of particles but not on `δ`, such that the configurations that fail a step before the
time `t` have volume at most `C δ`, for every `δ > 0` with `ε + 4 R δ` below the injectivity
radius. -/
theorem exists_forall_volume_stepFailureSet_le (hε : 0 < ε) (hR : 0 ≤ R) (t : ℝ)
    (hK : IsBounded K) (N : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ δ : ℝ, 0 < δ → ENNReal.ofReal (ε + 4 * R * δ) < radius d X →
      volume (stepFailureSet d ε δ R t K N : Set (Fin N → X × E[d])) ≤ C * ENNReal.ofReal δ := by
  rcases le_or_gt t 0 with ht | ht
  · exact ⟨0, ENNReal.zero_ne_top, fun δ hδ _ ↦ by
      rw [eq_empty_of_subset_empty ((stepFailureSet_mono ht subset_rfl).trans_eq
        (stepFailureSet_zero hδ.le))]
      simp⟩
  have hKt : volume (cthickening (R * t) K) ≠ ∞ :=
    (volume_lt_top_of_isBounded (d := d) hK.cthickening).ne
  -- The volume excluded from one step, without the factor `δ²`.
  set B : ℝ≥0∞ := N ^ 3 * volume (cthickening (R * t) K) ^ (N - 2) *
    (unitBallVolume d * ENNReal.ofReal (2 * R * d * (ε + 2 * R) ^ (d - 1))) ^ 2 *
      (unitBallVolume (N * d) * ENNReal.ofReal R ^ (N * d))
  -- The volume of all configurations.
  set D : ℝ≥0∞ := volume {Z : Fin N → X × E[d] | (∀ l, (Z l).1 ∈ K) ∧ ∑ l, ‖(Z l).2‖ ^ 2 ≤ R ^ 2}
  have hB : B ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness)
      (ENNReal.pow_ne_top hKt)) (ENNReal.pow_ne_top ?_)) ?_ <;>
      exact ENNReal.mul_ne_top (unitBallVolume_ne_top _) (by finiteness)
  have hD : D ≠ ∞ := by
    have := sigmaFinite_volume (d := d) (X := X)
    have hsub : {Z : Fin N → X × E[d] | (∀ l, (Z l).1 ∈ K) ∧ ∑ l, ‖(Z l).2‖ ^ 2 ≤ R ^ 2} ⊆
        univ.pi fun _ ↦ K ×ˢ closedBall 0 R := fun Z hZ l _ ↦ ⟨hZ.1 l, by
      rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) hR]
      exact (Finset.single_le_sum (f := fun l ↦ ‖(Z l).2‖ ^ 2) (fun _ _ ↦ by positivity)
        (Finset.mem_univ l)).trans hZ.2⟩
    refine ((measure_mono hsub).trans_lt ?_).ne
    rw [volume_pi, Measure.pi_pi]
    refine ENNReal.prod_lt_top fun _ _ ↦ ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (volume_lt_top_of_isBounded (d := d) hK) measure_closedBall_lt_top
  refine ⟨ENNReal.ofReal (t + 1) * B + D, by finiteness, fun δ hδ hρ ↦ ?_⟩
  rw [add_mul]
  rcases le_or_gt δ 1 with h1 | h1
  · refine (volume_stepFailureSet_le hε hR hδ hρ t K N).trans (le_add_right ?_)
    have hshell : ENNReal.ofReal ((ε + 2 * R * δ) ^ d - ε ^ d) ≤
        ENNReal.ofReal (2 * R * d * (ε + 2 * R) ^ (d - 1)) * ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h0 : 0 ≤ 2 * R * δ := by positivity
      have h := (le_abs_self _).trans (abs_pow_sub_pow_le (ε + 2 * R * δ) ε d)
      rw [add_sub_cancel_left, abs_of_nonneg h0, abs_of_nonneg (by positivity),
        abs_of_nonneg hε.le, max_eq_left (by linarith)] at h
      calc (ε + 2 * R * δ) ^ d - ε ^ d ≤ 2 * R * δ * d * (ε + 2 * R * δ) ^ (d - 1) := h
        _ ≤ 2 * R * δ * d * (ε + 2 * R) ^ (d - 1) := by
          have := mul_le_of_le_one_right (by positivity : 0 ≤ 2 * R) h1
          gcongr
        _ = _ := by ring
    have hceil : (⌈t / δ⌉₊ : ℝ≥0∞) * ENNReal.ofReal δ ≤ ENNReal.ofReal (t + 1) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := Nat.ceil_lt_add_one (div_pos ht hδ).le
      calc (⌈t / δ⌉₊ : ℝ) * δ ≤ (t / δ + 1) * δ := by gcongr
        _ = t + δ := by field_simp
        _ ≤ t + 1 := by gcongr
    calc _ ≤ (⌈t / δ⌉₊ : ℝ≥0∞) * (N ^ 3 * volume (cthickening (R * t) K) ^ (N - 2) *
          (unitBallVolume d * (ENNReal.ofReal (2 * R * d * (ε + 2 * R) ^ (d - 1)) *
            ENNReal.ofReal δ)) ^ 2 * (unitBallVolume (N * d) * ENNReal.ofReal R ^ (N * d))) := by
          gcongr
      _ = (⌈t / δ⌉₊ : ℝ≥0∞) * ENNReal.ofReal δ * B * ENNReal.ofReal δ := by
          simp only [B]
          ring
      _ ≤ ENNReal.ofReal (t + 1) * B * ENNReal.ofReal δ := by gcongr
  · have hsub : (stepFailureSet d ε δ R t K N : Set (Fin N → X × E[d])) ⊆
        {Z | (∀ l, (Z l).1 ∈ K) ∧ ∑ l, ‖(Z l).2‖ ^ 2 ≤ R ^ 2} := fun Z hZ ↦ ⟨hZ.2.1, hZ.2.2.1⟩
    refine (measure_mono hsub).trans (le_add_left ?_)
    exact le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 h1.le)

end TauCeti.HardSphere
