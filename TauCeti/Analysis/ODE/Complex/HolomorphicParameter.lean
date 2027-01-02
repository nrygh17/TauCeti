/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Holomorphic dependence of solutions of differential equations on parameters

Let `G (p, y)` be holomorphic for `p` in an open subset `U` of a finite-dimensional complex normed
space and `y` in the ball of radius `R` about `y₀` in a complex Banach space, with `‖G‖ ≤ C < R`.
Then `y' = G (p, y)`, `y 0 = y₀` has for every `p ∈ U` a solution on the real interval `[0, 1]` that
stays in the ball, and its value at every time is holomorphic in `p`
(`TauCeti.exists_hasDerivWithinAt_differentiableOn_param`).

The time is real and runs over the whole interval `[0, 1]`, and the state space may have infinite
dimension. For linear equations see `TauCeti.Analysis.ODE.Propagator.Holomorphic`.

## Implementation notes

The Picard iterates `v (n + 1) p t = y₀ + ∫ s in 0..t, G (p, v n p s)` are holomorphic in `p`, and
`‖v n p t - y p t‖ ≤ C t (K t) ^ n / n!` for the solution `y p` and the Lipschitz constant `K` of
`G (p, ·)` on a smaller ball, which Cauchy's estimate provides. So the iterates converge uniformly
in `p`.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I*, 2nd ed.,
  Springer, 1993, § I.8 (the Picard iteration).
-/

public section

open Filter Metric MeasureTheory Set Topology
open scoped Nat

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Picard iterates of `y' = G (p, y)`, `y 0 = y₀`. -/
private noncomputable def paramPicard (G : V × E → E) (y₀ : E) : ℕ → V → ℝ → E
  | 0, _, _ => y₀
  | n + 1, p, t => y₀ + ∫ s in (0 : ℝ)..t, G (p, paramPicard G y₀ n p s)

variable {G : V × E → E} {U : Set V} {y₀ : E} {R C : ℝ}

/-- The Picard iterates are continuous in time and stay within `C t` of `y₀`. -/
private theorem paramPicard_mem (hG : DifferentiableOn ℂ G (U ×ˢ ball y₀ R))
    (hC : ∀ x ∈ U ×ˢ ball y₀ R, ‖G x‖ ≤ C) (hC₀ : 0 ≤ C) (hCR : C < R) {p : V} (hp : p ∈ U)
    (n : ℕ) :
    ContinuousOn (paramPicard G y₀ n p) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖paramPicard G y₀ n p t - y₀‖ ≤ C * t := by
  induction n with
  | zero => exact ⟨continuousOn_const, fun t ht ↦ by simpa [paramPicard] using mul_nonneg hC₀ ht.1⟩
  | succ n ih =>
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (p, paramPicard G y₀ n p s) ∈ U ×ˢ ball y₀ R := fun s hs ↦
      ⟨hp, mem_ball_iff_norm.2 ((ih.2 s hs).trans_lt (by nlinarith [hs.2]))⟩
    have hc : ContinuousOn (fun s ↦ G (p, paramPicard G y₀ n p s)) (Icc 0 1) :=
      hG.continuousOn.comp (continuousOn_const.prodMk ih.1) hmem
    constructor
    · have h := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (a := 0)
        (hc.intervalIntegrable_of_Icc zero_le_one) left_mem_uIcc
      rw [uIcc_of_le zero_le_one] at h
      exact continuousOn_const.add h
    · intro t ht
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := C)
        (f := fun s ↦ G (p, paramPicard G y₀ n p s)) fun s hs ↦ by
          rw [uIoc_of_le ht.1] at hs
          exact hC _ (hmem s ⟨hs.1.le, hs.2.trans ht.2⟩)
      simpa [paramPicard, abs_of_nonneg ht.1] using h

/-- The Picard iterates are holomorphic in the parameter. -/
private theorem differentiableOn_paramPicard [FiniteDimensional ℂ V] (hU : IsOpen U)
    (hG : DifferentiableOn ℂ G (U ×ˢ ball y₀ R)) (hC : ∀ x ∈ U ×ˢ ball y₀ R, ‖G x‖ ≤ C)
    (hC₀ : 0 ≤ C) (hCR : C < R) (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    DifferentiableOn ℂ (fun p ↦ paramPicard G y₀ n p t) U := by
  induction n generalizing t with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    have hmem {p : V} (hp : p ∈ U) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
        (p, paramPicard G y₀ n p s) ∈ U ×ˢ ball y₀ R :=
      ⟨hp, mem_ball_iff_norm.2 (((paramPicard_mem hG hC hC₀ hCR hp n).2 s hs).trans_lt
        (by nlinarith [hs.2]))⟩
    have hs : ∀ᵐ s ∂volume.restrict (Ioc 0 t), s ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact ⟨hs.1.le, hs.2.trans ht.2⟩
    have h := analyticOnNhd_integral_of_dominated (μ := volume.restrict (Ioc 0 t))
      (F := fun p s ↦ G (p, paramPicard G y₀ n p s)) hU (fun p hp ↦ ?_)
      (fun p hp ↦ ⟨U, hU.mem_nhds hp, fun _ ↦ C, integrable_const C, ?_⟩) ?_
    · simp only [paramPicard, intervalIntegral.integral_of_le ht.1]
      exact h.differentiableOn.const_add y₀
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.mono (s := Icc (0 : ℝ) 1) ?_ fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩
      exact hG.continuousOn.comp
        (continuousOn_const.prodMk (paramPicard_mem hG hC hC₀ hCR hp n).1) fun s hs ↦ hmem hp hs
    · filter_upwards [hs] with s hs p hp
      exact hC _ (hmem hp hs)
    · filter_upwards [hs] with s hs
      exact hG.comp (differentiableOn_id.prodMk (ih hs)) fun p hp ↦ hmem hp hs

/-- The distance of the Picard iterates to a solution, for a Lipschitz constant `K` of `G (p, ·)`
on the closed ball of radius `C`. -/
private theorem norm_paramPicard_sub_le [CompleteSpace E]
    (hG : DifferentiableOn ℂ G (U ×ˢ ball y₀ R)) (hC : ∀ x ∈ U ×ˢ ball y₀ R, ‖G x‖ ≤ C)
    (hC₀ : 0 ≤ C) (hCR : C < R) {K : ℝ} (hK₀ : 0 ≤ K) {p : V} (hp : p ∈ U)
    (hK : ∀ x ∈ closedBall y₀ C, ∀ y ∈ closedBall y₀ C, ‖G (p, x) - G (p, y)‖ ≤ K * ‖x - y‖)
    {u : ℝ → E} (hu₀ : u 0 = y₀) (hu : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t - y₀‖ ≤ C * t)
    (hu' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (G (p, u t)) (Icc 0 1) t) (n : ℕ) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖paramPicard G y₀ n p t - u t‖ ≤ C * K ^ n * t ^ (n + 1) / (n + 1)! := by
  have huc : ContinuousOn u (Icc 0 1) := fun t ht ↦ (hu' t ht).continuousWithinAt
  have hball {v : ℝ → E} (hv : ∀ t ∈ Icc (0 : ℝ) 1, ‖v t - y₀‖ ≤ C * t) {s : ℝ}
      (hs : s ∈ Icc (0 : ℝ) 1) : v s ∈ closedBall y₀ C :=
    mem_closedBall_iff_norm.2 ((hv s hs).trans (mul_le_of_le_one_right hC₀ hs.2))
  have hcont {v : ℝ → E} (hvc : ContinuousOn v (Icc 0 1))
      (hv : ∀ t ∈ Icc (0 : ℝ) 1, ‖v t - y₀‖ ≤ C * t) :
      ContinuousOn (fun s ↦ G (p, v s)) (Icc 0 1) :=
    hG.continuousOn.comp (continuousOn_const.prodMk hvc) fun s hs ↦
      ⟨hp, closedBall_subset_ball hCR (hball hv hs)⟩
  induction n with
  | zero =>
    intro t ht
    simpa [paramPicard, norm_sub_rev] using hu t ht
  | succ n ih =>
    intro t ht
    have hv := paramPicard_mem hG hC hC₀ hCR hp n
    have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2
    have hi {w : ℝ → E} (hw : ContinuousOn w (Icc 0 1)) : IntervalIntegrable w volume 0 t :=
      (hw.mono hsub).intervalIntegrable_of_Icc ht.1
    have hFTC : ∫ s in (0 : ℝ)..t, G (p, u s) = u t - y₀ := by
      rw [← hu₀]
      exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 (huc.mono hsub)
        (fun s hs ↦ (hu' s (hsub (Ioo_subset_Icc_self hs))).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGT_of_mem ⟨hs.1.le, hs.2.trans_le ht.2⟩)) (hi (hcont huc hu))
    have hb : ∀ s ∈ Icc 0 t, ‖G (p, paramPicard G y₀ n p s) - G (p, u s)‖ ≤
        C * K ^ (n + 1) / (n + 1)! * s ^ (n + 1) := fun s hs ↦
      calc _ ≤ K * ‖paramPicard G y₀ n p s - u s‖ :=
            hK _ (hball hv.2 (hsub hs)) _ (hball hu (hsub hs))
        _ ≤ K * (C * K ^ n * s ^ (n + 1) / (n + 1)!) := by gcongr; exact ih s (hsub hs)
        _ = _ := by ring
    have hint : ∫ s in (0 : ℝ)..t, C * K ^ (n + 1) / (n + 1)! * s ^ (n + 1) =
        C * K ^ (n + 1) * t ^ (n + 1 + 1) / (n + 1 + 1)! := by
      rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ (n + 1)]
      push_cast
      field_simp
      simp
    have heq : paramPicard G y₀ (n + 1) p t - u t =
        ∫ s in (0 : ℝ)..t, (G (p, paramPicard G y₀ n p s) - G (p, u s)) := by
      rw [intervalIntegral.integral_sub (hi (hcont hv.1 hv.2)) (hi (hcont huc hu)), hFTC,
        paramPicard]
      abel
    rw [heq, ← hint]
    exact intervalIntegral.norm_integral_le_of_norm_le ht.1
      (.of_forall fun s hs ↦ hb s ⟨hs.1.le, hs.2⟩) (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- **Picard–Lindelöf on the unit interval.** If `g` is Lipschitz and bounded by `C` on the closed
ball of radius `C` about `y₀`, then `y' = g y`, `y 0 = y₀` has a solution on `[0, 1]` within `C t`
of `y₀`. -/
private theorem exists_solution_unitInterval [CompleteSpace E] {g : E → E} {K : ℝ}
    (hC₀ : 0 ≤ C) (hC : ∀ x ∈ closedBall y₀ C, ‖g x‖ ≤ C)
    (hK : ∀ x ∈ closedBall y₀ C, ∀ y ∈ closedBall y₀ C, ‖g x - g y‖ ≤ K * ‖x - y‖) :
    ∃ u : ℝ → E, u 0 = y₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖u t - y₀‖ ≤ C * t ∧
      HasDerivWithinAt u (g (u t)) (Icc 0 1) t := by
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  have hL : LipschitzOnWith K.toNNReal g (closedBall y₀ C) :=
    LipschitzOnWith.of_dist_le' fun x hx y hy ↦ by
      simpa only [dist_eq_norm] using hK x hx y hy
  have hf : IsPicardLindelof (fun _ ↦ g) t₀ y₀ C.toNNReal 0 C.toNNReal K.toNNReal :=
    .of_time_independent (by simpa [hC₀] using hC) (by simpa [hC₀] using hL) (by simp [t₀])
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf (mem_closedBall_self le_rfl)
  have hmem (t : ℝ) : α.compProj t ∈ closedBall y₀ C := by
    simpa [hC₀] using α.compProj_mem_closedBall hf.mul_max_le (t := t)
  have hpic : EqOn α.compProj (ODE.picard (fun _ ↦ g) 0 y₀ α.compProj) (Icc 0 1) := fun t ht ↦ by
    have h : ODE.FunSpace.next hf (mem_closedBall_self le_rfl) α ⟨t, ht⟩ = α ⟨t, ht⟩ := by rw [hα]
    rw [ODE.FunSpace.next_apply] at h
    rw [ODE.FunSpace.compProj_of_mem ht, ← h]
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt α.compProj (g (α.compProj t)) (Icc 0 1) t :=
    (ODE.hasDerivWithinAt_picard_Icc (f := fun _ ↦ g) (u := closedBall y₀ C)
      (left_mem_Icc.2 zero_le_one)
      (hL.continuousOn.comp continuousOn_snd fun x hx ↦ hx.2) α.continuous_compProj.continuousOn
      (fun t _ ↦ hmem t) y₀ ht).congr hpic (hpic ht)
  have h₀ : α.compProj 0 = y₀ := by
    rw [hpic (left_mem_Icc.2 zero_le_one), ODE.picard_apply₀]
  refine ⟨α.compProj, h₀, fun t ht ↦ ⟨?_, hder t ht⟩⟩
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder (fun s _ ↦ hC _ (hmem s)) t ht
  rwa [h₀, sub_zero] at h

/-- **Holomorphic dependence of the solutions of a differential equation on parameters.** Let `G (p,
y)` be holomorphic for `p` in an open subset `U` of a finite-dimensional complex normed space and
`y` in the ball of radius `R` about `y₀` in a complex Banach space, with `‖G‖ ≤ C` there and `C <
R`. Then for every `p ∈ U` the equation `y' = G (p, y)` with `y 0 = y₀` has a solution `u p` on the
real interval `[0, 1]` with `‖u p t - y₀‖ ≤ C t`, and `p ↦ u p t` is holomorphic on `U` for every `t
∈ [0, 1]`. -/
theorem exists_hasDerivWithinAt_differentiableOn_param [FiniteDimensional ℂ V] [CompleteSpace E]
    (hU : IsOpen U) (hG : DifferentiableOn ℂ G (U ×ˢ ball y₀ R))
    (hC : ∀ x ∈ U ×ˢ ball y₀ R, ‖G x‖ ≤ C) (hC₀ : 0 ≤ C) (hCR : C < R) :
    ∃ u : V → ℝ → E, (∀ p ∈ U, u p 0 = y₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖u p t - y₀‖ ≤ C * t ∧
        HasDerivWithinAt (u p) (G (p, u p t)) (Icc 0 1) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun p ↦ u p t) U := by
  set K : ℝ := C / (R - C)
  have hK₀ : 0 ≤ K := div_nonneg hC₀ (by linarith)
  have hK {p : V} (hp : p ∈ U) : ∀ x ∈ closedBall y₀ C, ∀ y ∈ closedBall y₀ C,
      ‖G (p, x) - G (p, y)‖ ≤ K * ‖x - y‖ := fun x hx y hy ↦
    norm_image_sub_le_of_forall_mem_ball_norm_le (f := fun y ↦ G (p, y))
      (hG.comp (differentiableOn_const _ |>.prodMk differentiableOn_id) fun y hy ↦ ⟨hp, hy⟩) hCR
      (fun y hy ↦ hC _ ⟨hp, hy⟩) hx hy
  have hex (p : V) (hp : p ∈ U) : ∃ u : ℝ → E, u 0 = y₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u t - y₀‖ ≤ C * t ∧ HasDerivWithinAt u (G (p, u t)) (Icc 0 1) t :=
    exists_solution_unitInterval (g := fun y ↦ G (p, y)) hC₀
      (fun x hx ↦ hC _ ⟨hp, closedBall_subset_ball hCR hx⟩) (hK hp)
  choose! u hu using hex
  refine ⟨u, hu, fun t ht ↦ ?_⟩
  refine TendstoUniformlyOn.differentiableOn (l := atTop) (F := fun n p ↦ paramPicard G y₀ n p t)
    ?_ (.of_forall fun n ↦ differentiableOn_paramPicard hU hG hC hC₀ hCR n ht) hU
  have hlim : Tendsto (fun n : ℕ ↦ C * (K ^ n / n !)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (K := ℝ) K).const_mul C
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [hlim.eventually_lt_const hε] with n hn p hp
  rw [dist_comm, dist_eq_norm]
  refine (norm_paramPicard_sub_le hG hC hC₀ hCR hK₀ hp (hK hp) (hu p hp).1
    (fun t ht ↦ ((hu p hp).2 t ht).1) (fun t ht ↦ ((hu p hp).2 t ht).2) n t ht).trans_lt
    (lt_of_le_of_lt ?_ hn)
  rw [mul_assoc, mul_div_assoc]
  gcongr
  · exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.1 ht.2)
  · exact n.le_succ

end TauCeti
