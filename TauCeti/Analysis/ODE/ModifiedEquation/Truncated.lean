/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.ODE.ModifiedEquation.Basic
import Mathlib.Analysis.Analytic.Composition
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.ODE.ModifiedEquation.Bounds

/-!
# The truncated modified equation

The modified equation `z' = f_1 z + h f_2 z + h² f_3 z + ⋯` of a one-step method
`Φ_h y = y + h d_1 y + h² d_2 y + ⋯` is a formal series. Its truncation after `N` terms,
`z' = f_1 z + h f_2 z + ⋯ + h ^ (N - 1) f_N z`, is a differential equation, and its flow at the time
`h` agrees with the method up to the order `h ^ N`:

`φ_h y₀ = y₀ + h d_1 y₀ + ⋯ + h ^ N d_N y₀ + O(h ^ (N + 1))`.

This is what the recursion for the coefficients `f_j` is made for, and the formal flow of the full
equation is the method. The statement (`TauCeti.isBigO_flow_truncatedModifiedField`) is for
holomorphic coefficients `d_j` in a complex Banach space and a complex step `h → 0`. The time is
rescaled to `[0, 1]`, that is, `u` solves `u' = h (f_1 u + ⋯ + h ^ (N - 1) f_N u)`.

## Main definitions

* `TauCeti.truncatedModifiedField`: the field `f_1 + h f_2 + ⋯ + h ^ (N - 1) f_N`.

## Implementation notes

The iterated Lie derivative `D ^ i G` of the field `G = ∑ j ≤ N, h ^ j f_j` along itself is the sum
of `h ^ (k₁ + ⋯ + k_{i+1}) D_{k₁} ⋯ D_{k_i} f_{k_{i+1}}` over the words with letters in `1, …, N`.
In the Taylor polynomial `∑ i, D ^ i G / (i + 1)!` of the flow, the words with sum `m ≤ N` are all
the compositions of `m`, so the coefficient of `h ^ m` is `d_m` by the recursion.

## References

* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer, 2006,
  § IX.1 (1.3), § IX.7.2 (7.3) and (7.11).
-/

public section

open Filter FormalMultilinearSeries Metric Set Topology
open scoped Nat

namespace TauCeti

noncomputable section

section Field

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- The modified equation of a one-step method with the coefficients `d`, truncated after `N` terms:
the field `f_1 + h f_2 + ⋯ + h ^ (N - 1) f_N` with the coefficients
`f_j = TauCeti.modifiedCoeff 𝕜 d j`. -/
def truncatedModifiedField (d : ℕ → E → E) (h : 𝕜) (N : ℕ) (y : E) : E :=
  ∑ j ∈ Finset.range N, h ^ j • modifiedCoeff 𝕜 d (j + 1) y

/-- The defining formula of `truncatedModifiedField`. -/
theorem truncatedModifiedField_def (d : ℕ → E → E) (h : 𝕜) (N : ℕ) (y : E) :
    truncatedModifiedField 𝕜 d h N y =
      ∑ j ∈ Finset.range N, h ^ j • modifiedCoeff 𝕜 d (j + 1) y := (rfl)

/-- The truncation after no term is zero. -/
@[simp]
theorem truncatedModifiedField_zero_right (d : ℕ → E → E) (h : 𝕜) :
    truncatedModifiedField 𝕜 d h 0 = 0 := by
  ext y
  simp [truncatedModifiedField_def]

/-- The truncation after one term is the field `d_1` of the differential equation. -/
@[simp]
theorem truncatedModifiedField_one_right (d : ℕ → E → E) (h : 𝕜) :
    truncatedModifiedField 𝕜 d h 1 = d 1 := by
  ext y
  simp [truncatedModifiedField_def]

/-- For the step `0` the truncation after at least one term is the field `d_1`. -/
theorem truncatedModifiedField_zero_step (d : ℕ → E → E) {N : ℕ} (hN : N ≠ 0) :
    truncatedModifiedField 𝕜 d 0 N = d 1 := by
  ext y
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hN
  simp [truncatedModifiedField_def, Finset.sum_range_succ']

end Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The sum over the words with the letters `1, …, N` and the length `n`, as a field. -/
private def wordSum (F : ℕ → E → E) (N : ℕ) (w : ℂ) (n : ℕ) (y : E) : E :=
  ∑ f ∈ Fintype.piFinset fun _ : Fin n ↦ Finset.Ico 1 (N + 1),
    w ^ (∑ i, f i) • lieWord ℂ F (List.ofFn f) y

private theorem wordSum_one (F : ℕ → E → E) (N : ℕ) (w : ℂ) (y : E) :
    wordSum F N w 1 y = ∑ k ∈ Finset.Ico 1 (N + 1), w ^ k • F k y := by
  refine Finset.sum_nbij' (fun f ↦ f 0) (fun k _ ↦ k) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    exact Fintype.mem_piFinset.1 hf 0
  · intro k hk
    exact Fintype.mem_piFinset.2 fun _ ↦ hk
  · intro f _
    ext i
    rw [Subsingleton.elim i 0]
  · intro k _
    rfl
  · intro f _
    simp

variable [CompleteSpace E] {U : Set E} {F : ℕ → E → E}

/-- The derivative of the sum over the words, term by term. -/
private theorem hasFDerivAt_wordSum (hU : IsOpen U)
    (hF : ∀ k, 1 ≤ k → DifferentiableOn ℂ (F k) U) (N : ℕ) (w : ℂ) (n : ℕ) {y : E} (hy : y ∈ U) :
    HasFDerivAt (wordSum F N w n) (∑ f ∈ Fintype.piFinset fun _ : Fin n ↦ Finset.Ico 1 (N + 1),
      w ^ (∑ i, f i) • fderiv ℂ (lieWord ℂ F (List.ofFn f)) y) y := by
  refine HasFDerivAt.fun_sum fun f hf ↦ ?_
  refine (((differentiableOn_lieWord hU fun k hk ↦ hF k ?_).differentiableAt
    (hU.mem_nhds hy)).hasFDerivAt).const_smul _
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hk
  exact (Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hf i)).1

/-- The Lie derivative along `∑ k ≤ N, w ^ k F k` prolongs the words by one letter. -/
private theorem lieDeriv_wordSum (hU : IsOpen U) (hF : ∀ k, 1 ≤ k → DifferentiableOn ℂ (F k) U)
    (N : ℕ) (w : ℂ) (n : ℕ) {y : E} (hy : y ∈ U) :
    lieDeriv ℂ (wordSum F N w (n + 1)) (wordSum F N w 1) y = wordSum F N w (n + 2) y := by
  rw [lieDeriv_apply, (hasFDerivAt_wordSum hU hF N w (n + 1) hy).fderiv, wordSum_one]
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, map_smul,
    Finset.smul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p ↦ Fin.cons p.1 p.2) (fun f ↦ (f 0, Fin.tail f)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.1 hp
    refine Fintype.mem_piFinset.2 fun i ↦ ?_
    induction i using Fin.cases with
    | zero => exact hp₁
    | succ i => exact Fintype.mem_piFinset.1 hp₂ i
  · intro f hf
    exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.1 hf 0,
      Fintype.mem_piFinset.2 fun i ↦ Fintype.mem_piFinset.1 hf i.succ⟩
  · intro p _
    rfl
  · intro f _
    exact Fin.cons_self_tail f
  · intro p _
    rw [Fin.sum_cons, List.ofFn_cons, List.ofFn_succ (f := p.2), lieWord_cons_cons, lieDeriv_apply,
      smul_smul, ← pow_add]

omit [CompleteSpace E] in
/-- The Taylor polynomial of the flow is the Taylor polynomial of the method, up to the words of
sum more than `N`. -/
private theorem sum_wordSum_eq (d : ℕ → E → E) (N : ℕ) (w : ℂ) (y : E) :
    ∑ k ∈ Finset.Ico 1 (N + 1), (k ! : ℂ)⁻¹ • wordSum (modifiedCoeff ℂ d) N w k y =
      ∑ j ∈ Finset.Icc 1 N, w ^ j • d j y +
        ∑ p ∈ compPartialSumTarget 1 (N + 1) (N + 1) with ¬ p.1 ≤ N,
          w ^ p.1 • (p.2.length ! : ℂ)⁻¹ • lieWord ℂ (modifiedCoeff ℂ d) p.2.blocks y := by
  have h₁ : ∑ k ∈ Finset.Ico 1 (N + 1), (k ! : ℂ)⁻¹ • wordSum (modifiedCoeff ℂ d) N w k y =
      ∑ p ∈ compPartialSumTarget 1 (N + 1) (N + 1),
        w ^ p.1 • (p.2.length ! : ℂ)⁻¹ • lieWord ℂ (modifiedCoeff ℂ d) p.2.blocks y := by
    simp only [wordSum, Finset.smul_sum]
    rw [Finset.sum_sigma']
    refine compChangeOfVariables_sum 1 (N + 1) (N + 1) (fun e ↦ (e.1 ! : ℂ)⁻¹ •
      w ^ (∑ i, e.2 i) • lieWord ℂ (modifiedCoeff ℂ d) (List.ofFn e.2) y) _ fun e he ↦ ?_
    rw [compChangeOfVariables_length, smul_comm]
    rfl
  rw [h₁, ← Finset.sum_filter_add_sum_filter_not _ (fun p ↦ p.1 ≤ N)]
  congr 1
  have h₂ : (compPartialSumTarget 1 (N + 1) (N + 1)).filter (fun p ↦ p.1 ≤ N) =
      (Finset.Icc 1 N).sigma fun _ ↦ Finset.univ := by
    ext ⟨m, c⟩
    simp only [Finset.mem_filter, mem_compPartialSumTarget_iff, Finset.mem_sigma, Finset.mem_Icc,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨h, -⟩, hm⟩
      exact ⟨h.trans c.length_le, hm⟩
    · rintro ⟨h, hm⟩
      exact ⟨⟨c.length_pos_of_pos h, Nat.lt_succ_of_le (c.length_le.trans hm),
        fun i ↦ Nat.lt_succ_of_le ((c.blocksFun_le i).trans hm)⟩, hm⟩
  rw [h₂, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [← sum_composition_lieWord ℂ d (Nat.ne_of_gt (Finset.mem_Icc.1 hm).1), Finset.smul_sum]

omit [CompleteSpace E] in
private theorem wordSum_one_eq_smul (d : ℕ → E → E) (N : ℕ) (w : ℂ) (y : E) :
    wordSum (modifiedCoeff ℂ d) N w 1 y = w • truncatedModifiedField ℂ d w N y := by
  rw [wordSum_one, truncatedModifiedField_def, Finset.smul_sum, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by simp) fun j _ ↦ ?_
  rw [smul_smul, add_comm 1 j, pow_succ']

/-- Near `y₀` the words of length `n` are bounded by a multiple of `‖w‖ ^ n`. -/
private theorem exists_norm_wordSum_le (hU : IsOpen U)
    (hF : ∀ k, 1 ≤ k → DifferentiableOn ℂ (F k) U) (N n : ℕ) {y₀ : E} (hy₀ : y₀ ∈ U) :
    ∃ B, ∀ᶠ y in 𝓝 y₀, ∀ w : ℂ, ‖w‖ ≤ 1 → ‖wordSum F N w n y‖ ≤ B * ‖w‖ ^ n := by
  refine ⟨∑ f ∈ Fintype.piFinset fun _ : Fin n ↦ Finset.Ico 1 (N + 1),
    (‖lieWord ℂ F (List.ofFn f) y₀‖ + 1), ?_⟩
  have h : ∀ f ∈ Fintype.piFinset fun _ : Fin n ↦ Finset.Ico 1 (N + 1),
      ∀ᶠ y in 𝓝 y₀, ‖lieWord ℂ F (List.ofFn f) y‖ ≤ ‖lieWord ℂ F (List.ofFn f) y₀‖ + 1 := by
    intro f hf
    have hc : ContinuousAt (lieWord ℂ F (List.ofFn f)) y₀ := by
      refine ((differentiableOn_lieWord hU fun k hk ↦ hF k ?_).differentiableAt
        (hU.mem_nhds hy₀)).continuousAt
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hk
      exact (Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hf i)).1
    exact hc.norm.eventually_le_const (lt_add_one _)
  filter_upwards [(Finset.eventually_all _).2 h] with y hy w hw
  rw [wordSum, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun f hf ↦ ?_
  rw [norm_smul, norm_pow, mul_comm]
  refine mul_le_mul (hy f hf) (pow_le_pow_of_le_one (norm_nonneg _) hw ?_) (by positivity)
    (by positivity)
  simpa using Finset.card_nsmul_le_sum Finset.univ f 1 fun i _ ↦
    (Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hf i)).1

/-- **The flow of the truncated modified equation agrees with the method up to the order `N`.** Let
the coefficients `d j`, `j ≥ 1`, be holomorphic on an open set `U` of a complex Banach space, let
`y₀ ∈ U`, and for every `h` near `0` let `u h` solve
`u' = h (f_1 u + h f_2 u + ⋯ + h ^ (N - 1) f_N u)`, `u 0 = y₀` on `[0, 1]`, with `u h t → y₀`
uniformly in `t` as `h → 0`. Then `u h 1 = y₀ + h d_1 y₀ + ⋯ + h ^ N d_N y₀ + O(h ^ (N + 1))`. -/
theorem isBigO_flow_truncatedModifiedField {d : ℕ → E → E} (hU : IsOpen U)
    (hd : ∀ j, 1 ≤ j → DifferentiableOn ℂ (d j) U) {y₀ : E} (hy₀ : y₀ ∈ U) (N : ℕ) {u : ℂ → ℝ → E}
    (hu₀ : ∀ᶠ h in 𝓝 0, u h 0 = y₀)
    (hu : ∀ᶠ h in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (u h)
      (h • truncatedModifiedField ℂ d h N (u h t)) (Icc 0 1) t)
    (hlim : TendstoUniformlyOn u (fun _ ↦ y₀) (𝓝 0) (Icc 0 1)) :
    (fun h ↦ u h 1 - (y₀ + ∑ j ∈ Finset.Icc 1 N, h ^ j • d j y₀)) =O[𝓝 0]
      fun h ↦ h ^ (N + 1) := by
  set F := modifiedCoeff ℂ d
  have hF (k : ℕ) (_ : 1 ≤ k) : DifferentiableOn ℂ (F k) U := differentiableOn_modifiedCoeff hU hd k
  obtain ⟨B, hB⟩ := exists_norm_wordSum_le hU hF N (N + 1) hy₀
  obtain ⟨ε, hε, hεB⟩ := Metric.eventually_nhds_iff.1 (hB.and (hU.mem_nhds hy₀))
  -- the Taylor polynomial of order `N` of `t ↦ u h t`, with remainder
  have h₁ : (fun h ↦ u h 1 - (y₀ + ∑ k ∈ Finset.Ico 1 (N + 1), (k ! : ℂ)⁻¹ • wordSum F N h k y₀))
      =O[𝓝 0] fun h ↦ h ^ (N + 1) := by
    refine Asymptotics.IsBigO.of_bound B ?_
    filter_upwards [hu₀, hu, Metric.tendstoUniformlyOn_iff.1 hlim ε hε,
      closedBall_mem_nhds 0 one_pos] with h h₀ hh hlt h1
    have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hεB (by simpa [dist_comm] using hlt t ht)
    let v : ℕ → ℝ → E := fun k t ↦ k.casesOn (u h t) fun k ↦ wordSum F N h (k + 1) (u h t)
    have hv (k : ℕ) (_ : k < N + 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt (v k) (v (k + 1) t) (Icc 0 1) t := by
      have hu' := hh t ht
      rw [← wordSum_one_eq_smul] at hu'
      cases k with
      | zero => exact hu'
      | succ k =>
        have hw := (hasFDerivAt_wordSum hU hF N h (k + 1) (hmem t ht).2).differentiableAt
        have := (hw.hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt t hu'
        refine this.congr_deriv ?_
        rw [ContinuousLinearMap.coe_restrictScalars', ← lieDeriv_apply]
        exact lieDeriv_wordSum hU hF N h k (hmem t ht).2
    have hT := norm_sub_sum_le_of_forall_hasDerivWithinAt hv
      (fun t ht ↦ (hmem t ht).1 h (by simpa using h1)) (right_mem_Icc.2 zero_le_one)
    have hnn := (norm_nonneg _).trans
      ((hmem 0 (left_mem_Icc.2 zero_le_one)).1 h (by simpa using h1))
    have hsum : ∑ k ∈ Finset.range (N + 1), (((1 : ℝ) - 0) ^ k / k !) • v k 0 =
        y₀ + ∑ k ∈ Finset.Ico 1 (N + 1), (k ! : ℂ)⁻¹ • wordSum F N h k y₀ := by
      rw [Finset.sum_range_succ', add_comm, Finset.sum_Ico_eq_sum_range]
      simp [v, h₀, add_comm 1, ← Complex.coe_smul]
    rw [hsum] at hT
    rw [norm_pow]
    exact hT.trans (by simpa using div_le_self hnn (mod_cast (N + 1).factorial_pos))
  have h₂ : (fun h : ℂ ↦ ∑ p ∈ compPartialSumTarget 1 (N + 1) (N + 1) with ¬ p.1 ≤ N,
      h ^ p.1 • (p.2.length ! : ℂ)⁻¹ • lieWord ℂ F p.2.blocks y₀) =O[𝓝 0] fun h ↦ h ^ (N + 1) := by
    refine Asymptotics.IsBigO.fun_sum fun p hp ↦ ?_
    have hp' : N + 1 ≤ p.1 := by simpa using (Finset.mem_filter.1 hp).2
    have hle : (fun h : ℂ ↦ h ^ p.1) =O[𝓝 0] fun h ↦ h ^ (N + 1) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with h h1
      simpa using pow_le_pow_of_le_one (norm_nonneg h) (by simpa using h1) hp'
    simpa using hle.smul (Asymptotics.isBigO_refl (fun _ : ℂ ↦
      (p.2.length ! : ℂ)⁻¹ • lieWord ℂ F p.2.blocks y₀) _ |>.trans
        (Asymptotics.isBigO_const_const _ (one_ne_zero (α := ℂ)) _))
  refine (h₁.add h₂).congr_left fun h ↦ ?_
  rw [sum_wordSum_eq]
  abel

end

end TauCeti
