/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.ODE.RungeKutta.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ImplicitFunction.FixedPoint
import TauCeti.Analysis.ODE.RungeKutta.Solvability

/-!
# Smoothness of Runge–Kutta methods

One step of an explicit Runge–Kutta method evaluates the field finitely many times, so its stages
and its increment function are as smooth in `(t, y, h)` as the field is in `(t, y)`, for all steps
`h`. For an implicit tableau and a field that is `L`-Lipschitz in the state, the stages are the
fixed point of a contraction as long as `|h| L α < 1`, where `α` bounds the absolute row sums of
`A`, and they are as smooth as the field for these steps. Without a Lipschitz condition there is a
smooth branch of stage vectors near `h = 0`; see `TauCeti.ButcherTableau.exists_stageBranch`.

## Main results

* `TauCeti.ButcherTableau.contDiff_stageMap`: if the field is `C^n` in `(t, y)` and the stage
  vector is a `C^n` function of `(t, y, h)`, then so is the image of that stage vector under the
  stage map.
* `TauCeti.ButcherTableau.contDiff_stages_of_isExplicit`,
  `TauCeti.ButcherTableau.contDiff_increment_of_isExplicit`: for an explicit tableau and a field
  of class `C^n` the stages and the increment function are of class `C^n` in `(t, y, h)`.
* `TauCeti.ButcherTableau.contDiffAt_stages`, `TauCeti.ButcherTableau.contDiffAt_increment`: the
  same for every tableau and a field of class `C^n` that is `L`-Lipschitz in the state, where
  `|h| L α < 1`.
-/

public section

open Function
open scoped NNReal Topology

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {n : WithTop ℕ∞}

/-- If `f` is `C^n` in `(t, y)` and `K` is a `C^n` function of `(t, y, h)`, then so is the image of
`K` under the stage map. -/
theorem contDiff_stageMap (hf : ContDiff ℝ n (uncurry f)) {K : ℝ × E × ℝ → Fin s → E}
    (hK : ContDiff ℝ n K) :
    ContDiff ℝ n fun q : ℝ × E × ℝ ↦ T.stageMap f q.1 q.2.1 q.2.2 (K q) := by
  refine contDiff_pi.2 fun i ↦ ?_
  simp only [stageMap_apply]
  refine hf.comp (f := fun q : ℝ × E × ℝ ↦ (q.1 + T.c i * q.2.2,
    q.2.1 + q.2.2 • ∑ j, T.A i j • K q j)) ?_
  have hK' (j : Fin s) : ContDiff ℝ n fun q ↦ K q j := contDiff_pi.1 hK j
  fun_prop

/-- For an explicit tableau and a field of class `C^n` in `(t, y)` the stage vector is of class
`C^n` in time, point and step. -/
theorem contDiff_stages_of_isExplicit (hT : T.IsExplicit) (hf : ContDiff ℝ n (uncurry f)) :
    ContDiff ℝ n fun q : ℝ × E × ℝ ↦ T.stages f q.1 q.2.1 q.2.2 := by
  have key : ∀ m : ℕ, ContDiff ℝ n fun q : ℝ × E × ℝ ↦
      (T.stageMap f q.1 q.2.1 q.2.2)^[m] 0 := by
    intro m
    induction m with
    | zero => exact contDiff_const
    | succ m ih =>
      simp only [iterate_succ_apply']
      exact T.contDiff_stageMap hf ih
  simpa only [hT.stages_eq_stageMap_iterate 0] using key s

/-- For an explicit tableau and a field of class `C^n` in `(t, y)` the increment function is of
class `C^n` in time, point and step. -/
theorem contDiff_increment_of_isExplicit (hT : T.IsExplicit) (hf : ContDiff ℝ n (uncurry f)) :
    ContDiff ℝ n fun q : ℝ × E × ℝ ↦ T.increment f q.1 q.2.1 q.2.2 := by
  have hk (i : Fin s) := contDiff_pi.1 (T.contDiff_stages_of_isExplicit hT hf) i
  simp only [increment_def]
  fun_prop

/-- **Smoothness of the stages of an implicit method.** On a complete space, let the field be of
class `C^n`, `n ≠ 0`, in `(t, y)` and `L`-Lipschitz in the state, and let the absolute row sums of
`A` be at most `α`. Then the stage vector is of class `C^n` in `(t, y, h)` at every point with
`|h| L α < 1`. -/
theorem contDiffAt_stages [CompleteSpace E] {L : ℝ≥0} {α : ℝ} (hα : ∀ i, ∑ j, |T.A i j| ≤ α)
    (hL : ∀ t, LipschitzWith L (f t)) (hf : ContDiff ℝ n (uncurry f)) (hn : n ≠ 0)
    {q : ℝ × E × ℝ} (hq : |q.2.2| * L * α < 1) :
    ContDiffAt ℝ n (fun q : ℝ × E × ℝ ↦ T.stages f q.1 q.2.1 q.2.2) q := by
  have hΦ : ContDiff ℝ n fun v : (ℝ × E × ℝ) × (Fin s → E) ↦
      T.stageMap f v.1.1 v.1.2.1 v.1.2.2 v.2 := by
    refine contDiff_pi.2 fun i ↦ ?_
    simp only [stageMap_apply]
    refine hf.comp (f := fun v : (ℝ × E × ℝ) × (Fin s → E) ↦ (v.1.1 + T.c i * v.1.2.2,
      v.1.2.1 + v.1.2.2 • ∑ j, T.A i j • v.2 j)) ?_
    fun_prop
  have hc := contractingWith_stageMap hα hL hq q.1 q.2.1
  refine hΦ.contDiffAt.contDiffAt_of_isFixedPt_of_norm_sub_le hn
    (isStage_iff_isFixedPt.1 (isStage_stages (existsUnique_isStage hα hL hq q.1 q.2.1)))
    (NNReal.coe_lt_one.2 hc.1)
    (.of_forall fun k ↦ hc.2.norm_sub_le k _) ?_
  have hev : ∀ᶠ v : (ℝ × E × ℝ) × (Fin s → E) in
      𝓝 (q, T.stages f q.1 q.2.1 q.2.2), |v.1.2.2| * L * α < 1 :=
    (by fun_prop : Continuous fun v : (ℝ × E × ℝ) × (Fin s → E) ↦ |v.1.2.2| * L * α).continuousAt
      |>.eventually_lt continuousAt_const hq
  filter_upwards [hev] with v hv hfix
  have hu := existsUnique_isStage hα hL hv v.1.1 v.1.2.1
  exact hu.unique (isStage_stages hu) (isStage_iff_isFixedPt.2 hfix)

/-- **Smoothness of an implicit method.** Under the hypotheses of
`TauCeti.ButcherTableau.contDiffAt_stages` the increment function is of class `C^n` in `(t, y, h)`
at every point with `|h| L α < 1`. -/
theorem contDiffAt_increment [CompleteSpace E] {L : ℝ≥0} {α : ℝ} (hα : ∀ i, ∑ j, |T.A i j| ≤ α)
    (hL : ∀ t, LipschitzWith L (f t)) (hf : ContDiff ℝ n (uncurry f)) (hn : n ≠ 0)
    {q : ℝ × E × ℝ} (hq : |q.2.2| * L * α < 1) :
    ContDiffAt ℝ n (fun q : ℝ × E × ℝ ↦ T.increment f q.1 q.2.1 q.2.2) q := by
  have hk (i : Fin s) := contDiffAt_pi.1 (T.contDiffAt_stages hα hL hf hn hq) i
  simp only [increment_def]
  fun_prop

end ButcherTableau

end TauCeti
