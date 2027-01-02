/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.PathWalk
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.MarkovChain.CouplingFromThePast.FirstStep

/-!
# The coalescence time of the walk on a path: checks

On the path `{0, 1, 2}` the steps up, up bring all walks together at `2`, with partial sums
`0, 1, 2` of range `2`, while after the steps up, down the walks are at `0, 1, 1`, with partial
sums `0, 1, 0` of range `1`. Fair steps need `3` steps on average. For steps which go up with
probability `1/3` the mean coalescence time is `20/7`, so the value `n (n + 1) / 2` uses that the
steps are fair.
-/

public section

open Finset Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.PathWalk

-- Up, up: the walks meet at `2`, and the range is `2`.
example : (∀ x, forwardMap (pathUpdate 2) (fun _ => true) 2 x = 2) ∧
    stepRange (fun _ => true) 2 = 2 := by
  refine ⟨fun x => ?_, ?_⟩
  · fin_cases x <;> simp [Fin.ext_iff]
  · simp [stepRange_def, range_add_one, stepSum_succ]

-- Up, down: the walks from `0`, `1`, `2` are at `0`, `1`, `1`, and the range is `1`.
example : (∀ x, forwardMap (pathUpdate 2) (fun k => k = 0) 2 x = ![0, 1, 1] x) ∧
    stepRange (fun k => k = 0) 2 = 1 := by
  refine ⟨fun x => ?_, ?_⟩
  · fin_cases x <;> simp [Fin.ext_iff]
  · simp [stepRange_def, range_add_one, stepSum_succ]

/-- With fair steps, coupling from the past for the walk on `{0, 1, 2}` looks back `3` steps on
average. -/
theorem lintegral_backwardCoalescenceTime_fair :
    ∫⁻ u, (backwardCoalescenceTime (pathUpdate 2) u : ℝ≥0∞)
      ∂(Measure.infinitePi fun _ : ℕ => Measure.uniformOfFinset (univ : Finset Bool)) = 3 := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (univ : Finset Bool)) :=
    ⟨by simp [Measure.uniformOfFinset_apply, ENNReal.div_self]⟩
  rw [lintegral_backwardCoalescenceTime_pathUpdate 2
    (iIndepFun_eval_infinitePi fun _ : ℕ => Measure.uniformOfFinset (univ : Finset Bool))
    fun i => ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ _⟩]
  have h6 : ((2 : ℕ) * ((2 : ℕ) + 1) : ℝ≥0∞) = 3 * 2 := by norm_num
  rw [h6, mul_div_assoc,
    ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- The law of a step which goes up with probability `1/3`. -/
noncomputable def biasedStep : Measure Bool :=
  ENNReal.ofReal (1 / 3) • Measure.dirac true + ENNReal.ofReal (2 / 3) • Measure.dirac false

instance : IsProbabilityMeasure biasedStep := by
  refine ⟨?_⟩
  simp only [biasedStep, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

-- The mean meeting times of the walks from two states of `{0, 1, 2}` for the biased steps.
private noncomputable def biasedMeetTime (x y : Fin 3) : ℝ≥0∞ :=
  ENNReal.ofReal (![![0, 12 / 7, 20 / 7], ![0, 0, 15 / 7], ![0, 0, 0]] x y)

private theorem one_add_biased {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 + (ENNReal.ofReal (1 / 3) * ENNReal.ofReal a + ENNReal.ofReal (2 / 3) * ENNReal.ofReal b) =
      ENNReal.ofReal (1 + (1 / 3 * a + 2 / 3 * b)) := by
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity)]

private theorem pathUpdate_two (x : Fin 3) :
    pathUpdate 2 x true = ![1, 2, 2] x ∧ pathUpdate 2 x false = ![0, 0, 1] x := by
  fin_cases x <;> simp [Fin.ext_iff]

/-- **Fairness is used.** For steps which go up with probability `1/3`, the mean coalescence time of
the walk on `{0, 1, 2}` is `20/7` and not `3`. -/
theorem lintegral_backwardCoalescenceTime_biased :
    ∫⁻ u, (backwardCoalescenceTime (pathUpdate 2) u : ℝ≥0∞)
      ∂(Measure.infinitePi fun _ : ℕ => biasedStep) = ENNReal.ofReal (20 / 7) := by
  refine (lintegral_backwardCoalescenceTime_eq_of_forall_lt (measurable_of_finite _)
    (monotone_pathUpdate 2) (iIndepFun_eval_infinitePi fun _ : ℕ => biasedStep)
    (fun i => ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ _⟩)
    (h := biasedMeetTime) (C := ENNReal.ofReal (20 / 7)) ENNReal.ofReal_ne_top (fun x y => ?_)
    (fun x => ?_) fun x y h => ?_).trans ?_
  · refine ENNReal.ofReal_le_ofReal ?_
    fin_cases x <;> fin_cases y <;> norm_num
  · fin_cases x <;> simp [biasedMeetTime]
  · simp only [biasedStep, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul]
    have hval : ∀ x y : Fin 3, 0 ≤ (![![0, 12 / 7, 20 / 7], ![0, 0, 15 / 7], ![0, 0, 0]] x y : ℝ) :=
      fun x y => by fin_cases x <;> fin_cases y <;> norm_num
    rw [biasedMeetTime, biasedMeetTime, biasedMeetTime, one_add_biased (hval _ _) (hval _ _)]
    congr 1
    simp only [(pathUpdate_two _).1, (pathUpdate_two _).2]
    fin_cases x <;> fin_cases y <;> first | exact absurd h (by decide) | norm_num
  · rfl

end TauCeti.Examples.PathWalk
