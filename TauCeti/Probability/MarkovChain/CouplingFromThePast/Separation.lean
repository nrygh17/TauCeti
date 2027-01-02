/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Composition
public import TauCeti.Probability.MarkovChain.Separation
import Mathlib.Probability.IdentDistrib
import TauCeti.Probability.MarkovChain.CouplingFromThePast.Monotone

/-!
# The separation distance from an extreme state of a monotone reversible chain

Let `f` be a jointly measurable random mapping representation of a kernel `κ` on a countable partial
order with a least element `⊥` and a greatest element `⊤`, such that every map `f(·, a)` is
monotone, and let `G_t` be the forward composition of `t` maps driven by independent noise with a
common law. If `κ` is reversible with respect to a measure `π` that charges every state, then the
separation distance of the chain started at `⊥` is read off from a single event, the event that
`G_t` sends all states to `⊥`:

```text
s_⊥(t) = 1 - P(G_t ≡ ⊥) / π(⊥).
```

The reason is that `G_t` is monotone, so that `G_t ≡ ⊥` exactly when `G_t ⊤ = ⊥`. So `⊤` is the
state from which `⊥` is least likely to be reached in `t` steps, and by detailed balance it is the
state at which the `t`-step law started at `⊥` has its largest relative deficit. The backward
composition `F_t` has the law of `G_t`, so the formula holds for it as well, and reversing the order
gives the formula for the chain started at `⊤`.

Reversibility is needed: on `{0, 1, 2}` let `f(·, a)` be constant `0` and let `f(·, b)` send
`0, 1, 2` to `1, 2, 2`, with `a` and `b` equally likely. The stationary law is `(1/2, 1/4, 1/4)`
and `s_0(1) = 1`, while `1 - P(G_1 ≡ 0) / π(0) = 0`.

## Main statements

* `TauCeti.Probability.sepDist_bot_eq`, `TauCeti.Probability.sepDist_top_eq`: the separation
  distance from the least and from the greatest state, in terms of the forward composition.
* `TauCeti.Probability.sepDist_bot_eq_backwardMap`,
  `TauCeti.Probability.sepDist_top_eq_backwardMap`: the same for the backward composition.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 6.4 (the separation distance),
  Section 22.3 (monotone chains) and Chapter 25 by J. G. Propp and D. B. Wilson.
* J. G. Propp and D. B. Wilson, *Exact sampling with coupled Markov chains and applications to
  statistical mechanics*, Random Structures Algorithms 9 (1996), 223–252.
-/

public section

open MeasureTheory ProbabilityTheory Function

namespace TauCeti.Probability

variable {S ξ Ω : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [MeasurableSpace ξ] [MeasurableSpace Ω] {f : S → ξ → S} {U : ℕ → Ω → ξ} {P : Measure Ω}
  {ρ : Measure ξ} {κ : Kernel S S} {π : Measure S}

-- The common part of the two extreme cases: `x` is reached from every state as soon as it is
-- reached from `z`.
private theorem sepDist_eq_of_forall_forwardMap_eq (hf : Measurable (uncurry f))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    (hrev : κ.IsReversible π) (hπ : ∀ y, π.real {y} ≠ 0) {t : ℕ} {x z : S}
    (hz : ∀ u y, forwardMap f u t z = x → forwardMap f u t y = x) :
    κ.sepDist π x t =
      1 - P.real {ω | ∀ y, forwardMap f (fun i => U i ω) t y = x} / π.real {x} := by
  have := hindep.isProbabilityMeasure
  have hU : AEMeasurable (fun ω i => U i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hκ (y : S) : ((κ ^ t) y).real {x} =
      P.real {ω | forwardMap f (fun i => U i ω) t y = x} := by
    have hG : AEMeasurable (fun ω => forwardMap f (fun i => U i ω) t y) P :=
      ((measurable_pi_apply y).comp (measurable_forwardMap hf t)).comp_aemeasurable hU
    rw [← map_forwardMap_apply hf hindep hlaw hrep t y,
      map_measureReal_apply_of_aemeasurable hG (measurableSet_singleton x),
      ← Set.ofPred_eq_eq_singleton, Set.preimage_ofPred_eq]
  have hall : {ω | ∀ y, forwardMap f (fun i => U i ω) t y = x} =
      {ω | forwardMap f (fun i => U i ω) t z = x} :=
    Set.ext fun ω => ⟨fun h => h z, fun h y => hz _ y h⟩
  rw [hall, ← hκ]
  refine Kernel.sepDist_eq_one_sub_div_of_isReversible hrev hπ fun y => ?_
  rw [hκ, hκ]
  exact measureReal_mono fun ω => hz _ y

-- The backward and the forward composition are constant `x` with the same probability.
private theorem measureReal_forall_forwardMap_eq (hf : Measurable (uncurry f))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (t : ℕ) (x : S) :
    P.real {ω | ∀ y, forwardMap f (fun i => U i ω) t y = x} =
      P.real {ω | ∀ y, backwardMap f (fun i => U i ω) t y = x} := by
  have hU : AEMeasurable (fun ω i => U i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hA : MeasurableSet {g : S → S | ∀ y, g y = x} := by
    simp only [Set.ofPred_forall]
    exact .iInter fun y => measurableSet_eq_fun (measurable_pi_apply y) measurable_const
  have hident : IdentDistrib (fun ω => forwardMap f (fun i => U i ω) t)
      (fun ω => backwardMap f (fun i => U i ω) t) P P :=
    ⟨(measurable_forwardMap hf t).comp_aemeasurable hU,
      (measurable_backwardMap hf t).comp_aemeasurable hU,
      (map_backwardMap_eq_map_forwardMap hf hindep hlaw t).symm⟩
  exact congrArg ENNReal.toReal (hident.measure_mem_eq hA)

/-- **The separation distance from the least state.** Let `f` be a jointly measurable random
mapping representation of `κ`, monotone in the state, on a countable partial order with `⊥` and
`⊤`, driven by independent noise with a common law. Let `κ` be reversible with respect to a
measure `π` that gives every state a nonzero real mass. Then
`s_⊥(t) = 1 - P(G_t ≡ ⊥) / π {⊥}` for the forward composition `G_t`. -/
theorem sepDist_bot_eq [PartialOrder S] [OrderBot S] [OrderTop S] (hf : Measurable (uncurry f))
    (hmono : ∀ a, Monotone fun x => f x a) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x) (hrev : κ.IsReversible π)
    (hπ : ∀ y, π.real {y} ≠ 0) (t : ℕ) :
    κ.sepDist π ⊥ t =
      1 - P.real {ω | ∀ x, forwardMap f (fun i => U i ω) t x = ⊥} / π.real {⊥} :=
  sepDist_eq_of_forall_forwardMap_eq hf hindep hlaw hrep hrev hπ fun u _ h =>
    le_bot_iff.mp ((monotone_forwardMap hmono u t le_top).trans_eq h)

/-- **The separation distance from the greatest state.** Let `f` be a jointly measurable random
mapping representation of `κ`, monotone in the state, on a countable partial order with `⊥` and
`⊤`, driven by independent noise with a common law. Let `κ` be reversible with respect to a
measure `π` that gives every state a nonzero real mass. Then
`s_⊤(t) = 1 - P(G_t ≡ ⊤) / π {⊤}` for the forward composition `G_t`. -/
theorem sepDist_top_eq [PartialOrder S] [OrderBot S] [OrderTop S] (hf : Measurable (uncurry f))
    (hmono : ∀ a, Monotone fun x => f x a) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x) (hrev : κ.IsReversible π)
    (hπ : ∀ y, π.real {y} ≠ 0) (t : ℕ) :
    κ.sepDist π ⊤ t =
      1 - P.real {ω | ∀ x, forwardMap f (fun i => U i ω) t x = ⊤} / π.real {⊤} :=
  sepDist_eq_of_forall_forwardMap_eq hf hindep hlaw hrep hrev hπ fun u _ h =>
    top_le_iff.mp (h.symm.trans_le (monotone_forwardMap hmono u t bot_le))

/-- The formula of `TauCeti.Probability.sepDist_bot_eq`, under the same hypotheses, for the backward
composition `F_t`: `s_⊥(t) = 1 - P(F_t ≡ ⊥) / π {⊥}`. -/
theorem sepDist_bot_eq_backwardMap [PartialOrder S] [OrderBot S] [OrderTop S]
    (hf : Measurable (uncurry f)) (hmono : ∀ a, Monotone fun x => f x a) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x) (hrev : κ.IsReversible π)
    (hπ : ∀ y, π.real {y} ≠ 0) (t : ℕ) :
    κ.sepDist π ⊥ t =
      1 - P.real {ω | ∀ x, backwardMap f (fun i => U i ω) t x = ⊥} / π.real {⊥} := by
  rw [sepDist_bot_eq hf hmono hindep hlaw hrep hrev hπ,
    measureReal_forall_forwardMap_eq hf hindep hlaw]

/-- The formula of `TauCeti.Probability.sepDist_top_eq`, under the same hypotheses, for the backward
composition `F_t`: `s_⊤(t) = 1 - P(F_t ≡ ⊤) / π {⊤}`. -/
theorem sepDist_top_eq_backwardMap [PartialOrder S] [OrderBot S] [OrderTop S]
    (hf : Measurable (uncurry f)) (hmono : ∀ a, Monotone fun x => f x a) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x) (hrev : κ.IsReversible π)
    (hπ : ∀ y, π.real {y} ≠ 0) (t : ℕ) :
    κ.sepDist π ⊤ t =
      1 - P.real {ω | ∀ x, backwardMap f (fun i => U i ω) t x = ⊤} / π.real {⊤} := by
  rw [sepDist_top_eq hf hmono hindep hlaw hrep hrev hπ,
    measureReal_forall_forwardMap_eq hf hindep hlaw]

end TauCeti.Probability
