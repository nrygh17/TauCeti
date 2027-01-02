/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Coalescence
import Mathlib.Probability.IdentDistrib
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import TauCeti.Probability.Kernel.Composition.PoissonEquation
import TauCeti.Probability.MarkovChain.CouplingFromThePast.Monotone

/-!
# The mean coalescence time of a monotone update from a first-step equation

Let `f` be a jointly measurable update, monotone in the state, on a countable partial order with a
least element `⊥` and a greatest element `⊤`, driven by independent noise with a common law `ρ`. The
trajectories started at two ordered states stay ordered, and all trajectories have met once the
extreme ones have. So the mean coalescence time is the mean meeting time of two ordered
trajectories, which is determined by a first-step equation: if `h` is a bounded function of two
states with `h x x = 0` and

```text
h x y = 1 + ∫⁻ a, h (f x a) (f y a) ∂ρ    for x < y,
```

then the backward and the forward coalescence time have mean `h ⊥ ⊤`.

Boundedness of `h` cannot be dropped: if `f x a = x` for all `a`, the function equal to `∞` off the
diagonal satisfies the equation, and so it does for every update that does not coalesce.

## Main statements

* `TauCeti.Probability.lintegral_backwardCoalescenceTime_eq_lintegral_forwardCoalescenceTime`: the
  backward and the forward coalescence time of a jointly measurable update driven by independent
  noise have the same mean.
* `TauCeti.Probability.lintegral_forwardCoalescenceTime_eq_of_forall_lt`,
  `TauCeti.Probability.lintegral_backwardCoalescenceTime_eq_of_forall_lt`: the mean coalescence
  times from a bounded solution of the first-step equation.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 22.3 (monotone chains) and Chapter 25
  by J. G. Propp and D. B. Wilson (coupling from the past).
-/

public section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace TauCeti.Probability

variable {S ξ Ω : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [MeasurableSpace ξ] [MeasurableSpace Ω] {f : S → ξ → S} {U : ℕ → Ω → ξ} {P : Measure Ω}
  {ρ : Measure ξ}

/-- On a countable state space with measurable singletons, for a jointly measurable update driven
by independent noise with a common law, the backward and the forward coalescence time have the same
mean. -/
theorem lintegral_backwardCoalescenceTime_eq_lintegral_forwardCoalescenceTime
    (hf : Measurable (uncurry f)) (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) :
    ∫⁻ ω, (backwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P =
      ∫⁻ ω, (forwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P := by
  have hU : AEMeasurable (fun ω i => U i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have h : IdentDistrib (fun ω => backwardCoalescenceTime f (fun i => U i ω))
      (fun ω => forwardCoalescenceTime f (fun i => U i ω)) P P :=
    ⟨(measurable_backwardCoalescenceTime hf).comp_aemeasurable hU,
      (measurable_forwardCoalescenceTime hf).comp_aemeasurable hU,
      map_backwardCoalescenceTime_eq_map_forwardCoalescenceTime hf hindep hlaw⟩
  exact (h.comp (u := fun n : ℕ∞ => (n : ℝ≥0∞)) .of_discrete).lintegral_eq

section Pair

variable [PartialOrder S]

/-- The update of ordered pairs of states that applies the same random map to both entries. -/
private def pairUpdate (f : S → ξ → S) (hmono : ∀ a, Monotone fun x => f x a)
    (p : {p : S × S // p.1 ≤ p.2}) (a : ξ) : {p : S × S // p.1 ≤ p.2} :=
  ⟨(f p.val.1 a, f p.val.2 a), hmono a p.property⟩

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [MeasurableSpace ξ] in
private theorem coe_forwardMap_pairUpdate (hmono : ∀ a, Monotone fun x => f x a) (u : ℕ → ξ)
    (t : ℕ) (p : {p : S × S // p.1 ≤ p.2}) :
    (forwardMap (pairUpdate f hmono) u t p).val =
      (forwardMap f u t p.val.1, forwardMap f u t p.val.2) := by
  induction t with
  | zero => simp
  | succ t ih => simp only [forwardMap_succ, pairUpdate, ih]

/-- **The mean meeting time of two ordered trajectories.** The expected numbers of steps before two
ordered trajectories agree sum to a bounded solution `h` of the first-step equation. -/
private theorem tsum_measure_forwardMap_ne_eq (hf : Measurable (uncurry f))
    (hmono : ∀ a, Monotone fun x => f x a) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) {h : S → S → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hle : ∀ x y, h x y ≤ C) (hdiag : ∀ x, h x x = 0)
    (hstep : ∀ x y, x < y → h x y = 1 + ∫⁻ a, h (f x a) (f y a) ∂ρ) {x y : S} (hxy : x ≤ y) :
    ∑' t : ℕ, P {ω | forwardMap f (fun i => U i ω) t x ≠ forwardMap f (fun i => U i ω) t y} =
      h x y := by
  have hU : AEMeasurable (fun ω i => U i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hF : Measurable (uncurry (pairUpdate f hmono)) := by
    refine Measurable.subtype_mk ?_
    exact (hf.comp (by fun_prop : Measurable fun q : {p : S × S // p.1 ≤ p.2} × ξ =>
      (q.1.val.1, q.2))).prodMk (hf.comp (by fun_prop :
        Measurable fun q : {p : S × S // p.1 ≤ p.2} × ξ => (q.1.val.2, q.2)))
  let κ : Kernel {p : S × S // p.1 ≤ p.2} {p : S × S // p.1 ≤ p.2} :=
    ⟨fun p => ρ.map (pairUpdate f hmono p), measurable_of_countable _⟩
  let D : Set {p : S × S // p.1 ≤ p.2} := {p | p.val.1 ≠ p.val.2}
  have hD : MeasurableSet D := .of_discrete
  have key := Kernel.tsum_lintegral_pow_eq (κ := κ) (g := D.indicator 1)
    (h := fun p => h p.val.1 p.val.2) (.of_discrete) (.of_discrete) (fun p => ?_) hC (fun p => ?_)
    (x := ⟨(x, y), hxy⟩) (ne_top_of_le_ne_top hC (hle x y))
  · rw [← key]
    refine tsum_congr fun t => ?_
    have hG : AEMeasurable (fun ω => forwardMap (pairUpdate f hmono) (fun i => U i ω) t
        ⟨(x, y), hxy⟩) P :=
      ((measurable_pi_apply _).comp (measurable_forwardMap hF t)).comp_aemeasurable hU
    rw [lintegral_indicator_one hD, ← map_forwardMap_apply hF hindep hlaw (fun _ => rfl) t,
      Measure.map_apply_of_aemeasurable hG hD, Set.preimage_ofPred_eq]
    simp only [coe_forwardMap_pairUpdate]
  · obtain ⟨⟨a, b⟩, hab⟩ := p
    have hκ : ∫⁻ q, h q.val.1 q.val.2 ∂κ ⟨(a, b), hab⟩ = ∫⁻ c, h (f a c) (f b c) ∂ρ :=
      lintegral_map .of_discrete (hF.comp measurable_prodMk_left)
    have hle' : a ≤ b := hab
    rcases hle'.eq_or_lt with rfl | hlt
    · simp [hκ, hdiag, D]
    · rw [hκ, hstep a b hlt, Set.indicator_of_mem (by exact hlt.ne), Pi.one_apply]
  · obtain ⟨⟨a, b⟩, hab⟩ := p
    rcases eq_or_ne a b with rfl | hne
    · simp [hdiag]
    · simpa [D, hne] using hle a b

end Pair

/-- **The mean forward coalescence time from a first-step equation.** Let `f` be a jointly
measurable update, monotone in the state, on a countable partial order with `⊥` and `⊤`, driven by
independent noise with common law `ρ`. If `h` is bounded by a finite constant, vanishes on the
diagonal and satisfies `h x y = 1 + ∫⁻ a, h (f x a) (f y a) ∂ρ` for `x < y`, then the forward
coalescence time has mean `h ⊥ ⊤`. -/
theorem lintegral_forwardCoalescenceTime_eq_of_forall_lt [PartialOrder S] [OrderBot S] [OrderTop S]
    (hf : Measurable (uncurry f)) (hmono : ∀ a, Monotone fun x => f x a) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) {h : S → S → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hle : ∀ x y, h x y ≤ C) (hdiag : ∀ x, h x x = 0)
    (hstep : ∀ x y, x < y → h x y = 1 + ∫⁻ a, h (f x a) (f y a) ∂ρ) :
    ∫⁻ ω, (forwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P = h ⊥ ⊤ := by
  have hU : AEMeasurable (fun ω i => U i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hT : AEMeasurable (fun ω => forwardCoalescenceTime f (fun i => U i ω)) P :=
    (measurable_forwardCoalescenceTime hf).comp_aemeasurable hU
  rw [lintegral_enat_eq_tsum₀ P fun k => hT.nullMeasurable (MeasurableSet.of_discrete
      (s := Set.Ioi (k : ℕ∞))),
    ← tsum_measure_forwardMap_ne_eq hf hmono hindep hlaw hC hle hdiag hstep bot_le]
  simp only [lt_forwardCoalescenceTime_iff_bot_ne_top hmono]

/-- **The mean backward coalescence time from a first-step equation.** Let `f` be a jointly
measurable update, monotone in the state, on a countable partial order with `⊥` and `⊤`, driven by
independent noise with common law `ρ`. If `h` is bounded by a finite constant, vanishes on the
diagonal and satisfies `h x y = 1 + ∫⁻ a, h (f x a) (f y a) ∂ρ` for `x < y`, then the backward
coalescence time has mean `h ⊥ ⊤`. -/
theorem lintegral_backwardCoalescenceTime_eq_of_forall_lt [PartialOrder S] [OrderBot S] [OrderTop S]
    (hf : Measurable (uncurry f)) (hmono : ∀ a, Monotone fun x => f x a) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) {h : S → S → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hle : ∀ x y, h x y ≤ C) (hdiag : ∀ x, h x x = 0)
    (hstep : ∀ x y, x < y → h x y = 1 + ∫⁻ a, h (f x a) (f y a) ∂ρ) :
    ∫⁻ ω, (backwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P = h ⊥ ⊤ :=
  (lintegral_backwardCoalescenceTime_eq_lintegral_forwardCoalescenceTime hf hindep hlaw).trans
    (lintegral_forwardCoalescenceTime_eq_of_forall_lt hf hmono hindep hlaw hC hle hdiag hstep)

end TauCeti.Probability
