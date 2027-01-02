/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Coalescence
import TauCeti.Probability.MarkovChain.CouplingFromThePast.FirstStep
import TauCeti.Probability.MarkovChain.CouplingFromThePast.Monotone

/-!
# The coalescence time of the walk on a path

The walk on `{0, 1, …, n}` moves up or down by one and stays put when the step would leave the
path. Drive the walks from all starting states by the same steps `±1`. This file computes the time
at which they have all met.

* For every sequence of steps, this is the first time `t` at which the partial sums
  `S_0, S_1, …, S_t` of the steps have range `max_{s ≤ t} S_s - min_{s ≤ t} S_s` at least `n`.
  Before that time the walk from `n` is at `n + S_t - max_{s ≤ t} S_s` and the walk from `0` is at
  `S_t - min_{s ≤ t} S_s`, so their distance is `n` minus the range.
* For independent fair steps its mean is `n (n + 1) / 2`, and so is the mean of the backward
  coalescence time, the running time of coupling from the past for this walk. The proof solves the
  first-step equation for the mean meeting time of the walks from two states `x < y`.

## Main definitions

* `TauCeti.Probability.pathUpdate`: the update of the walk.
* `TauCeti.Probability.stepSum`: the partial sums of the steps.
* `TauCeti.Probability.stepRange`: the range of the partial sums up to a given time.

## Main statements

* `TauCeti.Probability.forwardMap_pathUpdate_bot_eq_top_iff`: the walks from `0` and from `n` have
  met at time `t` exactly when the range is at least `n`.
* `TauCeti.Probability.forwardCoalescenceTime_pathUpdate`: the forward coalescence time is the first
  time at which the range is at least `n`.
* `TauCeti.Probability.lintegral_forwardCoalescenceTime_pathUpdate`,
  `TauCeti.Probability.lintegral_backwardCoalescenceTime_pathUpdate`: for independent fair steps the
  coalescence times have mean `n (n + 1) / 2`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Example 22.8, for the update.
* J. G. Propp and D. B. Wilson, *Exact sampling with coupled Markov chains and applications to
  statistical mechanics*, Random Structures Algorithms 9 (1996), 223–252.
-/

public section

open Finset MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace TauCeti.Probability

/-! ### The walk and the range of its steps -/

/-- The update of the walk on `{0, 1, …, n}`: every state moves up by one for `true` and down by one
for `false`, and stays put at `n`, respectively at `0`. -/
def pathUpdate (n : ℕ) (x : Fin (n + 1)) (b : Bool) : Fin (n + 1) :=
  if b then ⟨min ((x : ℕ) + 1) n, by omega⟩ else ⟨(x : ℕ) - 1, by omega⟩

/-- The step up, in the natural numbers. -/
@[simp]
theorem coe_pathUpdate_true (n : ℕ) (x : Fin (n + 1)) :
    (pathUpdate n x true : ℕ) = min ((x : ℕ) + 1) n := (rfl)

/-- The step down, in the natural numbers. -/
@[simp]
theorem coe_pathUpdate_false (n : ℕ) (x : Fin (n + 1)) :
    (pathUpdate n x false : ℕ) = (x : ℕ) - 1 := (rfl)

/-- The update of the walk on a path is monotone in the state. -/
theorem monotone_pathUpdate (n : ℕ) (b : Bool) : Monotone fun x => pathUpdate n x b := by
  intro x y h
  have _ : (x : ℕ) ≤ y := h
  cases b <;> simp only [Fin.le_def, coe_pathUpdate_true, coe_pathUpdate_false] <;> omega

private theorem coe_bot (n : ℕ) : ((⊥ : Fin (n + 1)) : ℕ) = 0 := rfl

/-- The partial sum `S_s` of the first `s` steps, `1` for `true` and `-1` for `false`. -/
def stepSum (u : ℕ → Bool) (s : ℕ) : ℤ := ∑ k ∈ range s, if u k then 1 else -1

/-- The partial sum of no steps is zero. -/
@[simp]
theorem stepSum_zero (u : ℕ → Bool) : stepSum u 0 = 0 := by simp [stepSum]

/-- The next partial sum adds one step. -/
theorem stepSum_succ (u : ℕ → Bool) (s : ℕ) :
    stepSum u (s + 1) = stepSum u s + if u s then 1 else -1 := sum_range_succ _ _

/-- The range `max_{s ≤ t} S_s - min_{s ≤ t} S_s` of the partial sums of the steps up to time
`t`. -/
def stepRange (u : ℕ → Bool) (t : ℕ) : ℤ :=
  (range (t + 1)).sup' nonempty_range_add_one (stepSum u) -
    (range (t + 1)).inf' nonempty_range_add_one (stepSum u)

/-- Unfolding lemma for `stepRange`. -/
theorem stepRange_def (u : ℕ → Bool) (t : ℕ) :
    stepRange u t = (range (t + 1)).sup' nonempty_range_add_one (stepSum u) -
      (range (t + 1)).inf' nonempty_range_add_one (stepSum u) := (rfl)

/-- The range at time `0` is zero. -/
@[simp]
theorem stepRange_zero (u : ℕ → Bool) : stepRange u 0 = 0 := by simp [stepRange]

private theorem sup'_stepSum_succ (u : ℕ → Bool) (t : ℕ) :
    (range (t + 1 + 1)).sup' nonempty_range_add_one (stepSum u) =
      max (stepSum u (t + 1)) ((range (t + 1)).sup' nonempty_range_add_one (stepSum u)) := by
  rw [← sup'_insert nonempty_range_add_one]
  exact sup'_congr _ range_add_one fun _ _ => rfl

private theorem inf'_stepSum_succ (u : ℕ → Bool) (t : ℕ) :
    (range (t + 1 + 1)).inf' nonempty_range_add_one (stepSum u) =
      min (stepSum u (t + 1)) ((range (t + 1)).inf' nonempty_range_add_one (stepSum u)) := by
  rw [← inf'_insert nonempty_range_add_one]
  exact inf'_congr _ range_add_one fun _ _ => rfl

private theorem inf'_le_stepSum_le_sup' (u : ℕ → Bool) (t : ℕ) :
    (range (t + 1)).inf' nonempty_range_add_one (stepSum u) ≤ stepSum u t ∧
      stepSum u t ≤ (range (t + 1)).sup' nonempty_range_add_one (stepSum u) :=
  ⟨inf'_le _ (self_mem_range_succ t), le_sup' _ (self_mem_range_succ t)⟩

/-- The range of the partial sums is nondecreasing in time and grows by at most one in each
step. -/
theorem stepRange_le_stepRange_succ_le (u : ℕ → Bool) (t : ℕ) :
    stepRange u t ≤ stepRange u (t + 1) ∧ stepRange u (t + 1) ≤ stepRange u t + 1 := by
  have h := inf'_le_stepSum_le_sup' u t
  have h1 := stepSum_succ u t
  rw [stepRange_def, stepRange_def, sup'_stepSum_succ, inf'_stepSum_succ]
  split_ifs at h1 <;> omega

/-- **The extreme walks.** As long as the range of the partial sums is at most `n`, the walk from
`0` is at `S_t - min_{s ≤ t} S_s` and the walk from `n` is at `n + S_t - max_{s ≤ t} S_s`. -/
theorem coe_forwardMap_pathUpdate_of_stepRange_le (n : ℕ) (u : ℕ → Bool) {t : ℕ}
    (ht : stepRange u t ≤ n) :
    ((forwardMap (pathUpdate n) u t ⊥ : Fin (n + 1)) : ℤ) =
        stepSum u t - (range (t + 1)).inf' nonempty_range_add_one (stepSum u) ∧
      ((forwardMap (pathUpdate n) u t ⊤ : Fin (n + 1)) : ℤ) =
        n + stepSum u t - (range (t + 1)).sup' nonempty_range_add_one (stepSum u) := by
  induction t with
  | zero => simp [coe_bot]
  | succ t ih =>
    obtain ⟨h0, h1⟩ := ih ((stepRange_le_stepRange_succ_le u t).1.trans ht)
    have h := inf'_le_stepSum_le_sup' u t
    have hS := stepSum_succ u t
    rw [stepRange_def, sup'_stepSum_succ, inf'_stepSum_succ] at ht
    rw [sup'_stepSum_succ, inf'_stepSum_succ, forwardMap_succ, forwardMap_succ]
    cases hu : u t <;> simp only [hu, coe_pathUpdate_true, coe_pathUpdate_false, ite_true,
      Bool.false_eq_true, ite_false] at hS ⊢ <;> omega

/-- The walks from `0` and from `n` have met at time `t` exactly when the range of the partial sums
of the steps up to time `t` is at least `n`. -/
theorem forwardMap_pathUpdate_bot_eq_top_iff (n : ℕ) (u : ℕ → Bool) (t : ℕ) :
    forwardMap (pathUpdate n) u t ⊥ = forwardMap (pathUpdate n) u t ⊤ ↔
      (n : ℤ) ≤ stepRange u t := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra! hlt
    have hx := coe_forwardMap_pathUpdate_of_stepRange_le n u hlt.le
    rw [stepRange_def] at hlt
    rw [h] at hx
    omega
  · -- At the first time at which the range is at least `n`, it equals `n`.
    have heq {t : ℕ} (ht : stepRange u t = n) :
        forwardMap (pathUpdate n) u t ⊥ = forwardMap (pathUpdate n) u t ⊤ := by
      have hx := coe_forwardMap_pathUpdate_of_stepRange_le n u ht.le
      rw [stepRange_def] at ht
      exact Fin.ext (by omega)
    induction t with
    | zero => exact heq (le_antisymm (by simp) h)
    | succ t ih =>
      by_cases hn : (n : ℤ) ≤ stepRange u t
      · rw [forwardMap_succ, forwardMap_succ, ih hn]
      · exact heq (le_antisymm (by linarith [(stepRange_le_stepRange_succ_le u t).2]) h)

/-- **The forward coalescence time of the walk on a path.** For every sequence of steps, the walks
from all states of `{0, 1, …, n}` have met for the first time when the range of the partial sums of
the steps reaches `n`. -/
theorem forwardCoalescenceTime_pathUpdate (n : ℕ) (u : ℕ → Bool) :
    forwardCoalescenceTime (pathUpdate n) u =
      ⨅ (t : ℕ) (_ : (n : ℤ) ≤ stepRange u t), (t : ℕ∞) := by
  simp only [forwardCoalescenceTime_eq_iInf_bot_eq_top (monotone_pathUpdate n),
    forwardMap_pathUpdate_bot_eq_top_iff]

/-! ### The mean coalescence time for fair steps -/

-- The mean meeting time of the walks from `x < y`, as a polynomial. It vanishes at `x = y = 0` and
-- at `x = y = n`, the two places where two walks can meet.
private noncomputable def meetPoly (n x y : ℕ) : ℝ :=
  (x + 1) * (n - y + 1) + (n * (n + 1) - (n - y + x + 1) * (n - y + x + 2)) / 2

private noncomputable def meetTime (n : ℕ) (x y : Fin (n + 1)) : ℝ≥0∞ :=
  if x < y then ENNReal.ofReal (meetPoly n x y) else 0

private theorem meetPoly_nonneg {n x y : ℕ} (h : x ≤ y) (hy : y ≤ n) : 0 ≤ meetPoly n x y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hy
  rcases d with _ | d <;> (unfold meetPoly; push_cast; ring_nf; positivity)

-- The first-step equation for the polynomial.
private theorem meetPoly_step {n x y : ℕ} (h : x < y) (hy : y ≤ n) :
    meetPoly n x y = 1 + (2⁻¹ * meetPoly n (min (x + 1) n) (min (y + 1) n) +
      2⁻¹ * meetPoly n (x - 1) (y - 1)) := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt h)
  rw [min_eq_left (by omega), Nat.add_sub_cancel]
  rcases hy.eq_or_lt with rfl | hlt
  · rcases x with _ | x <;> simp [meetPoly] <;> ring
  · rw [min_eq_left (by omega)]
    rcases x with _ | x <;> simp [meetPoly] <;> ring

private theorem meetTime_eq {n : ℕ} {x y : Fin (n + 1)} (h : x ≤ y)
    (h0 : x = y → (x : ℕ) = 0 ∨ (x : ℕ) = n) :
    meetTime n x y = ENNReal.ofReal (meetPoly n x y) := by
  rcases h.lt_or_eq with hlt | rfl
  · rw [meetTime, ite_eq_left hlt]
  · rw [meetTime, ite_eq_right (lt_irrefl x), eq_comm, ENNReal.ofReal_eq_zero]
    rcases h0 rfl with hx | hx <;> (rw [hx, meetPoly]; push_cast; ring_nf; norm_num)

private theorem lintegral_uniformOfFinset_bool (g : Bool → ℝ≥0∞) :
    ∫⁻ b, g b ∂(Measure.uniformOfFinset (univ : Finset Bool)) =
      2⁻¹ * g true + 2⁻¹ * g false := by
  simp [lintegral_fintype, Measure.uniformOfFinset_apply_singleton, mul_comm]

private theorem meetTime_step {n : ℕ} {x y : Fin (n + 1)} (h : x < y) :
    meetTime n x y = 1 + ∫⁻ b, meetTime n (pathUpdate n x b) (pathUpdate n y b)
      ∂(Measure.uniformOfFinset (univ : Finset Bool)) := by
  have hxy : (x : ℕ) < y := h
  have hy : (y : ℕ) ≤ n := by omega
  have hup : pathUpdate n x true ≤ pathUpdate n y true := monotone_pathUpdate n true h.le
  have hdn : pathUpdate n x false ≤ pathUpdate n y false := monotone_pathUpdate n false h.le
  rw [lintegral_uniformOfFinset_bool, meetTime_eq h.le fun h' => absurd h' h.ne,
    meetTime_eq hup fun h' => ?_, meetTime_eq hdn fun h' => ?_]
  rotate_left
  · have := congrArg Fin.val h'
    rw [coe_pathUpdate_false, coe_pathUpdate_false] at this
    rw [coe_pathUpdate_false]
    omega
  · have := congrArg Fin.val h'
    rw [coe_pathUpdate_true, coe_pathUpdate_true] at this
    rw [coe_pathUpdate_true]
    omega
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hnup := meetPoly_nonneg hup (Nat.lt_succ_iff.mp (pathUpdate n y true).isLt)
  have hndn := meetPoly_nonneg hdn (Nat.lt_succ_iff.mp (pathUpdate n y false).isLt)
  rw [h2, ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add zero_le_one (by positivity)]
  exact congrArg ENNReal.ofReal (meetPoly_step hxy hy)

variable {Ω : Type*} [MeasurableSpace Ω] {U : ℕ → Ω → Bool} {P : Measure Ω}

/-- **The mean forward coalescence time of the walk on a path.** If the steps are independent fair
signs, the expected time until the walks from all states of `{0, 1, …, n}` have met is
`n (n + 1) / 2`. -/
theorem lintegral_forwardCoalescenceTime_pathUpdate (n : ℕ) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (Measure.uniformOfFinset univ) P) :
    ∫⁻ ω, (forwardCoalescenceTime (pathUpdate n) (fun i => U i ω) : ℝ≥0∞) ∂P =
      n * (n + 1) / 2 := by
  rw [lintegral_forwardCoalescenceTime_eq_of_forall_lt (measurable_of_finite _)
    (monotone_pathUpdate n) hindep hlaw (h := meetTime n) (C := ∑ x, ∑ y, meetTime n x y)
    ?_ (fun x y => ?_) (fun x => ?_) fun x y h => meetTime_step h]
  · rw [meetTime_eq bot_le fun _ => .inl (coe_bot n), meetPoly, coe_bot]
    have h2 : (n * (n + 1) / 2 : ℝ≥0∞) = ENNReal.ofReal (n * (n + 1) / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (by positivity) zero_le_one]
      simp
    rw [h2]
    simp
    ring_nf
  · simp only [meetTime, ENNReal.sum_ne_top]
    exact fun x _ y _ => by split_ifs <;> simp
  · exact (single_le_sum_of_canonicallyOrdered (f := meetTime n x) (mem_univ y)).trans
      (single_le_sum_of_canonicallyOrdered (f := fun x => ∑ y, meetTime n x y) (mem_univ x))
  · simp [meetTime]

/-- **The mean backward coalescence time of the walk on a path.** If the steps are independent fair
signs, the backward coalescence time of the walk on `{0, 1, …, n}`, the number of steps that
coupling from the past has to look back, has mean `n (n + 1) / 2`. -/
theorem lintegral_backwardCoalescenceTime_pathUpdate (n : ℕ) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (Measure.uniformOfFinset univ) P) :
    ∫⁻ ω, (backwardCoalescenceTime (pathUpdate n) (fun i => U i ω) : ℝ≥0∞) ∂P =
      n * (n + 1) / 2 :=
  (lintegral_backwardCoalescenceTime_eq_lintegral_forwardCoalescenceTime (measurable_of_finite _)
    hindep hlaw).trans (lintegral_forwardCoalescenceTime_pathUpdate n hindep hlaw)

end TauCeti.Probability
