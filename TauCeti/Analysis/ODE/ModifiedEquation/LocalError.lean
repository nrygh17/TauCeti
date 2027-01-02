/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ModifiedEquation.Bounds
public import TauCeti.Analysis.ODE.ModifiedEquation.Truncated
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.ODE.Complex.HolomorphicParameter

/-!
# The local error of the truncated modified equation is exponentially small

Let the Taylor coefficients `d_j` of a one-step method `Φ_h y = y + h d_1 y + h² d_2 y + ⋯` be
holomorphic on the ball of radius `R` about `y₀`, with `‖d_1‖ ≤ M` and
`‖d_j‖ ≤ μ M (2 κ M / R) ^ (j - 1)`, and put `h₀ = R / (e η M)` with `η = TauCeti.bwdEta κ μ`.
If the modified equation is truncated after `N = ⌊h₀ / h⌋` terms, its flow over one step
`h ≤ h₀ / 4` differs from the step of the method by at most `h γ M exp (-h₀ / h)`
(`TauCeti.exists_truncatedFlow_norm_sub_le`). This is the reason why symplectic integrators nearly
conserve the energy over long times, see `TauCeti.Analysis.ODE.ModifiedEquation.Energy`.

## Main definitions

* `TauCeti.bwdH0`, the step size `h₀ = R / (e η M)`.
* `TauCeti.bwdGamma`, the constant `γ = e (2 + 1.65 η + μ)`.

## Implementation notes

For complex `w` with `|w| < ε = R / (η M N)` the field of the truncated equation is at most
`M (1 + 1.65 η)` on the ball of radius `R / 2`, which rests on
`log 2 * ∑ j ∈ [2, N], (j / N) ^ (j - 1) ≤ 1.65` for `N ≥ 4`. The left side is largest at `N = 7`,
where it is `1.6490`. So the flow over the step `w` and the method are holomorphic in `w`, and their
difference, which vanishes to the order `N + 1` at `w = 0`, is at most
`(h / ε) ^ (N + 1)` times its bound by the lemma of Schwarz, where `h / ε ≤ 1 / e`.

## References

* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer, 2006,
  Theorem IX.7.6 with (7.12), (7.13).
* G. Benettin and A. Giorgilli, *On the Hamiltonian interpolation of near-to-the-identity symplectic
  mappings with application to symplectic integration algorithms*, J. Statist. Phys. 74 (1994),
  1117–1143.
-/

public section

open Complex Filter Metric Set Topology

namespace TauCeti

noncomputable section

/-! ### The constants -/

/-- The step size `h₀ = R / (e η M)` of the backward error analysis, with `η = bwdEta κ μ`. The
modified equation of a method is truncated after `⌊h₀ / h⌋` terms. -/
def bwdH0 (R M κ μ : ℝ) : ℝ := R / (Real.exp 1 * bwdEta κ μ * M)

/-- The defining formula of `bwdH0`. -/
theorem bwdH0_def (R M κ μ : ℝ) : bwdH0 R M κ μ = R / (Real.exp 1 * bwdEta κ μ * M) := (rfl)

/-- The constant `γ = e (2 + 1.65 η + μ)` of the local error of the truncated modified equation,
with `η = bwdEta κ μ`. -/
def bwdGamma (κ μ : ℝ) : ℝ := Real.exp 1 * (2 + 1.65 * bwdEta κ μ + μ)

/-- The defining formula of `bwdGamma`. -/
theorem bwdGamma_def (κ μ : ℝ) :
    bwdGamma κ μ = Real.exp 1 * (2 + 1.65 * bwdEta κ μ + μ) := (rfl)

/-- The constant `γ` is positive for `μ > 0`. -/
theorem bwdGamma_pos {κ μ : ℝ} (hμ : 0 < μ) : 0 < bwdGamma κ μ := by
  have := bwdEta_pos (κ := κ) hμ
  rw [bwdGamma_def]
  positivity

/-! ### The numerical bound -/

/-- The bound `∑ j ∈ [2, N], (j / N) ^ (j - 1) ≤ 2.38` for `4 ≤ N < 40`, by computation. -/
private theorem sum_div_pow_le_of_lt {N : ℕ} (h4 : 4 ≤ N) (hN : N < 40) :
    ∑ j ∈ Finset.Ico 2 (N + 1), ((j : ℝ) / N) ^ (j - 1) ≤ 2.38 := by
  have key : ∀ N ∈ Finset.Ico 4 40,
      100 * ∑ j ∈ Finset.Ico 2 (N + 1), j ^ (j - 1) * N ^ (N - j) ≤ 238 * N ^ (N - 1) := by
    decide +kernel
  have h : (100 : ℝ) * ∑ j ∈ Finset.Ico 2 (N + 1), (j : ℝ) ^ (j - 1) * (N : ℝ) ^ (N - j) ≤
      238 * (N : ℝ) ^ (N - 1) := mod_cast key N (Finset.mem_Ico.2 ⟨h4, hN⟩)
  have heq : ∑ j ∈ Finset.Ico 2 (N + 1), ((j : ℝ) / N) ^ (j - 1) =
      (∑ j ∈ Finset.Ico 2 (N + 1), (j : ℝ) ^ (j - 1) * (N : ℝ) ^ (N - j)) / (N : ℝ) ^ (N - 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_Ico.1 hj
    rw [div_pow, div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add]
    congr 2
    lia
  rw [heq, div_le_iff₀ (by positivity)]
  linarith

/-- The terms of index `N - k` decay like `exp (-k (N - k - 1) / N)`. -/
private theorem sub_div_pow_le {N k : ℕ} (hk : k + 1 ≤ N) {c : ℝ} (hc : c * N ≤ k * (N - k - 1)) :
    (((N - k : ℕ) : ℝ) / N) ^ (N - k - 1) ≤ Real.exp (-c) := by
  have hN : (0 : ℝ) < N := mod_cast (Nat.succ_pos k).trans_le hk
  have h₁ : ((N - k : ℕ) : ℝ) / N = 1 - k / N := by
    rw [Nat.cast_sub (by lia)]
    field_simp
  have h₂ : ((N - k - 1 : ℕ) : ℝ) = N - k - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub hk]
    push_cast
    ring
  have h₃ : (0 : ℝ) ≤ 1 - k / N := h₁ ▸ by positivity
  rw [h₁]
  calc _ ≤ Real.exp (-(k / N)) ^ (N - k - 1) := by
        gcongr
        exact Real.one_sub_le_exp_neg _
    _ ≤ _ := by
        rw [← Real.exp_natCast_mul, h₂, Real.exp_le_exp, mul_neg, neg_le_neg_iff, mul_div_assoc',
          le_div_iff₀ hN]
        linarith

/-- An upper bound of `exp (-x)` by the first five terms of the exponential series. -/
private theorem exp_neg_le {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b)
    (h : 1 ≤ b * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)) : Real.exp (-x) ≤ b := by
  have hs := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
  norm_num at hs
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  exact h.trans (by gcongr)

/-- The terms of the indices `4, …, N - 4` have sum at most `0.655`. -/
private theorem sum_middle_le {N : ℕ} (hN : 40 ≤ N) :
    ∑ j ∈ Finset.Ico 4 (N - 3), ((j : ℝ) / N) ^ (j - 1) ≤ 0.655 := by
  have hN' : (40 : ℝ) ≤ N := mod_cast hN
  have hq : Real.exp (-0.475) ≤ 0.6228 := exp_neg_le (by norm_num) (by norm_num) (by norm_num)
  have hterm : ∀ j ∈ Finset.Ico 4 (N - 3),
      ((j : ℝ) / N) ^ (j - 1) ≤ (1 / 2) ^ (j - 1) + 0.6228 ^ (N - j) := by
    intro j hj
    have hj' := Finset.mem_Ico.1 hj
    rcases le_total (2 * j) N with h | h
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [div_le_div_iff₀ (by linarith) two_pos]
      exact_mod_cast (by lia : j * 2 ≤ 1 * N)
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      obtain ⟨k, rfl⟩ : ∃ k, j = N - k := ⟨N - j, by lia⟩
      have hk : 2 * (k : ℝ) ≤ N := mod_cast (by lia : 2 * k ≤ N)
      have h := sub_div_pow_le (N := N) (k := k) (c := k * 0.475) (by lia) (by
        rw [mul_assoc]
        gcongr
        linarith)
      rw [← mul_neg, Real.exp_natCast_mul] at h
      rw [show N - (N - k) = k by lia]
      exact h.trans (by gcongr)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  have h₁ : ∑ i ∈ Finset.range (N - 3 - 4), (1 / 2 : ℝ) ^ (4 + i - 1) ≤ 1 / 4 := by
    have h := geom_sum_Ico_le_of_lt_one (x := (1 / 2 : ℝ)) (m := 0) (n := N - 3 - 4) (by norm_num)
      (by norm_num)
    rw [← Finset.range_eq_Ico] at h
    rw [Finset.sum_congr rfl fun i _ ↦ (by rw [show 4 + i - 1 = 3 + i by lia, pow_add] :
      (1 / 2 : ℝ) ^ (4 + i - 1) = (1 / 2) ^ 3 * (1 / 2) ^ i), ← Finset.mul_sum]
    norm_num at h ⊢
    linarith
  have h₂ : ∑ i ∈ Finset.range (N - 3 - 4), (0.6228 : ℝ) ^ (N - (4 + i)) ≤ 0.4 := by
    have h := geom_sum_Ico_le_of_lt_one (x := (0.6228 : ℝ)) (m := 0) (n := N - 3 - 4) (by norm_num)
      (by norm_num)
    rw [← Finset.range_eq_Ico, ← Finset.sum_range_reflect] at h
    rw [Finset.sum_congr rfl fun i hi ↦ (by
      rw [← pow_add]
      congr 1
      have := Finset.mem_range.1 hi
      lia : (0.6228 : ℝ) ^ (N - (4 + i)) = 0.6228 ^ 4 * 0.6228 ^ (N - 3 - 4 - 1 - i)),
      ← Finset.mul_sum]
    norm_num at h ⊢
    linarith
  linarith

/-- The bound `∑ j ∈ [2, N], (j / N) ^ (j - 1) ≤ 2.38` for `N ≥ 4`. -/
private theorem sum_div_pow_le {N : ℕ} (h4 : 4 ≤ N) :
    ∑ j ∈ Finset.Ico 2 (N + 1), ((j : ℝ) / N) ^ (j - 1) ≤ 2.38 := by
  rcases lt_or_ge N 40 with hN | hN
  · exact sum_div_pow_le_of_lt h4 hN
  have hN' : (40 : ℝ) ≤ N := mod_cast hN
  have hN₀ : (0 : ℝ) < N := by linarith
  have hmid := sum_middle_le hN
  have h₀ : ((N : ℝ) / N) ^ (N - 1) = 1 := by rw [div_self hN₀.ne', one_pow]
  have h₁ := (sub_div_pow_le (N := N) (k := 1) (c := 0.95) (by lia) (by push_cast; linarith)).trans
    (exp_neg_le (b := 0.389) (by norm_num) (by norm_num) (by norm_num))
  have h₂ := (sub_div_pow_le (N := N) (k := 2) (c := 1.85) (by lia) (by push_cast; linarith)).trans
    (exp_neg_le (b := 0.164) (by norm_num) (by norm_num) (by norm_num))
  have h₃ := (sub_div_pow_le (N := N) (k := 3) (c := 2.7) (by lia) (by push_cast; linarith)).trans
    (exp_neg_le (b := 0.079) (by norm_num) (by norm_num) (by norm_num))
  have h₄ : ((2 : ℕ) / N : ℝ) ^ (2 - 1) ≤ 0.05 := by
    rw [Nat.add_one_sub_one, pow_one, div_le_iff₀ hN₀]
    push_cast
    linarith
  have h₅ : ((3 : ℕ) / N : ℝ) ^ (3 - 1) ≤ 0.006 := by
    have : ((3 : ℕ) / N : ℝ) ≤ 0.075 := by
      rw [div_le_iff₀ hN₀]
      push_cast
      linarith
    exact (pow_le_pow_left₀ (by positivity) this _).trans (by norm_num)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by lia⟩
  rw [Finset.sum_Ico_succ_top (by lia), Finset.sum_Ico_succ_top (by lia),
    Finset.sum_Ico_succ_top (by lia), Finset.sum_Ico_succ_top (by lia),
    Finset.sum_eq_sum_Ico_succ_bot (by lia), Finset.sum_eq_sum_Ico_succ_bot (by lia)]
  simp only [Nat.add_sub_cancel, show n + 3 - 1 = n + 2 by lia, show n + 3 - 2 = n + 1 by lia] at *
  linarith

/-! ### The step of the method as a power series -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem norm_pow_smul_le {c : ℕ → E} {A q : ℝ} (hc : ∀ j, ‖c j‖ ≤ A * q ^ j) (hq : 0 ≤ q)
    {w : ℂ} (hw : ‖w‖ * q ≤ 1 / 4) (j : ℕ) :
    ‖w ^ (j + 1) • c j‖ ≤ ‖w‖ * A * (1 / 4) ^ j := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hc 0)
  calc _ ≤ ‖w‖ ^ (j + 1) * (A * q ^ j) := by
        rw [norm_smul, norm_pow]
        gcongr
        exact hc j
    _ = ‖w‖ * A * (‖w‖ * q) ^ j := by ring
    _ ≤ _ := by gcongr

private theorem summable_quarter (b : ℝ) : Summable fun j : ℕ ↦ b * (1 / 4 : ℝ) ^ j :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left b

/-- The step of the method is within `‖w‖ (M + A)` of the initial value. -/
private theorem norm_tsum_pow_smul_le [CompleteSpace E] {c : ℕ → E} {A M q : ℝ}
    (hc : ∀ j, ‖c j‖ ≤ A * q ^ j) (hc₀ : ‖c 0‖ ≤ M) (hq : 0 ≤ q) {w : ℂ} (hw : ‖w‖ * q ≤ 1 / 4) :
    ‖∑' j, w ^ (j + 1) • c j‖ ≤ ‖w‖ * (M + A) := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hc 0)
  have hb := norm_pow_smul_le hc hq hw
  rw [(Summable.of_norm_bounded (summable_quarter _) hb).tsum_eq_zero_add, mul_add]
  refine norm_add_le_of_le ?_ ?_
  · simpa [norm_smul] using mul_le_mul_of_nonneg_left hc₀ (norm_nonneg w)
  · have hg := ((hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (‖w‖ * A * (1 / 4)))
    refine (tsum_of_norm_bounded hg fun j ↦ (hb (j + 1)).trans_eq (by ring)).trans ?_
    have : 0 ≤ ‖w‖ * A := by positivity
    norm_num
    linarith

/-- The Taylor expansion of the step of the method at the step size zero. -/
private theorem isBigO_tsum_sub_sum [CompleteSpace E] {c : ℕ → E} {A q : ℝ}
    (hc : ∀ j, ‖c j‖ ≤ A * q ^ j) (hq : 0 ≤ q) (N : ℕ) :
    (fun w : ℂ ↦ ∑' j, w ^ (j + 1) • c j - ∑ j ∈ Finset.range N, w ^ (j + 1) • c j) =O[𝓝 0]
      fun w ↦ w ^ (N + 1) := by
  have hev : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ * q ≤ 1 / 4 := by
    have : Tendsto (fun w : ℂ ↦ ‖w‖ * q) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : ℂ)).mul_const q
    exact this.eventually_le_const (by norm_num)
  refine Asymptotics.IsBigO.of_bound (A * q ^ N * (1 - 1 / 4)⁻¹) ?_
  filter_upwards [hev] with w hw
  have hs := Summable.of_norm_bounded (summable_quarter _) (norm_pow_smul_le hc hq hw)
  rw [← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hg := ((hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (A * q ^ N * ‖w‖ ^ (N + 1)))
  have hc' (j : ℕ) : ‖c (j + N)‖ ≤ A * q ^ N * q ^ j := (hc _).trans_eq (by ring)
  refine (tsum_of_norm_bounded hg fun j ↦ ?_).trans_eq (by rw [norm_pow]; ring)
  calc _ = ‖w‖ ^ N * ‖w ^ (j + 1) • c (j + N)‖ := by
        rw [norm_smul, norm_smul, norm_pow, norm_pow]
        ring
    _ ≤ ‖w‖ ^ N * (‖w‖ * (A * q ^ N) * (1 / 4) ^ j) := by
        gcongr
        exact norm_pow_smul_le hc' hq hw j
    _ = _ := by ring

/-! ### The local error -/

section

variable [CompleteSpace E] {d : ℕ → E → E} {y₀ : E} {R M κ μ : ℝ}

/-- The field of the truncated modified equation is at most `M (1 + 1.65 η)` on the ball of radius
`R / 2`, for complex steps up to `R / (η M N)`. -/
private theorem norm_truncatedModifiedField_le (hR : 0 < R) (hM : 0 < M) (hμ : 1 ≤ μ)
    (hd : ∀ j, 1 ≤ j → DifferentiableOn ℂ (d j) (ball y₀ R))
    (hdM : ∀ j, 1 ≤ j → ∀ y ∈ ball y₀ R, ‖d j y‖ ≤ μ * M * (2 * κ * M / R) ^ (j - 1))
    (hd₁ : ∀ y ∈ ball y₀ R, ‖d 1 y‖ ≤ M) {N : ℕ} (hN : 4 ≤ N) {w : ℂ}
    (hw : ‖w‖ * (bwdEta κ μ * M / R) ≤ 1 / N) {y : E} (hy : y ∈ closedBall y₀ (R / 2)) :
    ‖truncatedModifiedField ℂ d w N y‖ ≤ M * (1 + 1.65 * bwdEta κ μ) := by
  have hη : 0 < bwdEta κ μ := bwdEta_pos (zero_lt_one.trans_le hμ)
  have hs := sum_div_pow_le hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by lia⟩
  rw [Finset.sum_Ico_eq_sum_range, show n + 1 + 1 - 2 = n by lia] at hs
  rw [truncatedModifiedField_def, Finset.sum_range_succ', mul_add, mul_one, add_comm M]
  refine norm_add_le_of_le ?_ (by simpa using hd₁ y (closedBall_subset_ball (half_lt_self hR) hy))
  calc _ ≤ ∑ j ∈ Finset.range n, Real.log 2 * bwdEta κ μ * M *
          (((2 + j : ℕ) : ℝ) / (n + 1 : ℕ)) ^ (2 + j - 1) := by
        refine norm_sum_le_of_le _ fun j _ ↦ ?_
        have h := norm_modifiedCoeff_le hR hM.le hd hdM (j + 1 + 1) hy
        rw [Nat.add_sub_cancel] at h
        rw [norm_smul, norm_pow, show 2 + j = j + 1 + 1 by lia, Nat.add_sub_cancel]
        calc _ ≤ ‖w‖ ^ (j + 1) * (Real.log 2 * bwdEta κ μ * M *
              (bwdEta κ μ * M * (j + 1 + 1 : ℕ) / R) ^ (j + 1)) := by gcongr
          _ = Real.log 2 * bwdEta κ μ * M *
              (‖w‖ * (bwdEta κ μ * M / R) * (j + 1 + 1 : ℕ)) ^ (j + 1) := by ring
          _ ≤ Real.log 2 * bwdEta κ μ * M * (1 / (n + 1 : ℕ) * (j + 1 + 1 : ℕ)) ^ (j + 1) := by
              gcongr
          _ = _ := by rw [one_div_mul_eq_div]
    _ ≤ Real.log 2 * bwdEta κ μ * M * 2.38 := by
        rw [← Finset.mul_sum]
        gcongr
    _ ≤ _ := by
        have h2 := Real.log_two_lt_d9
        nlinarith [mul_pos hη hM]

/-- The solution of the truncated modified equation, with the time rescaled to `[0, 1]`, is
holomorphic in the complex step `w` for `‖w‖ < ε = R / (η M N)`. -/
private theorem exists_truncatedFlow_param (hR : 0 < R) (hM : 0 < M) (hμ : 1 ≤ μ)
    (hd : ∀ j, 1 ≤ j → DifferentiableOn ℂ (d j) (ball y₀ R))
    (hdM : ∀ j, 1 ≤ j → ∀ y ∈ ball y₀ R, ‖d j y‖ ≤ μ * M * (2 * κ * M / R) ^ (j - 1))
    (hd₁ : ∀ y ∈ ball y₀ R, ‖d 1 y‖ ≤ M) {N : ℕ} (hN : 4 ≤ N) :
    ∃ u : ℂ → ℝ → E, (∀ w ∈ ball (0 : ℂ) (R / (bwdEta κ μ * M * N)), u w 0 = y₀ ∧
        ∀ t ∈ Icc (0 : ℝ) 1, u w t ∈ ball y₀ (R / 2) ∧
          ‖u w t - y₀‖ ≤ ‖w‖ * (M * (1 + 1.65 * bwdEta κ μ)) ∧
          HasDerivWithinAt (u w) (w • truncatedModifiedField ℂ d w N (u w t)) (Icc 0 1) t) ∧
      DifferentiableOn ℂ (fun w ↦ u w 1) (ball 0 (R / (bwdEta κ μ * M * N))) := by
  set η := bwdEta κ μ
  set ε := R / (η * M * N)
  have hη : 5 ≤ η := five_le_bwdEta hμ
  have hN' : (4 : ℝ) ≤ N := mod_cast hN
  have hsub : ball y₀ (R / 2) ⊆ ball y₀ R := ball_subset_ball (half_le_self hR.le)
  set L := M * (1 + 1.65 * η)
  have hL : 0 ≤ L := by positivity
  have hfield {w : ℂ} (hw : w ∈ ball (0 : ℂ) ε) {y : E} (hy : y ∈ ball y₀ (R / 2)) :
      ‖w • truncatedModifiedField ℂ d w N y‖ ≤ ‖w‖ * L := by
    rw [norm_smul]
    gcongr
    refine norm_truncatedModifiedField_le hR hM hμ hd hdM hd₁ hN ?_ (ball_subset_closedBall hy)
    have h : ‖w‖ ≤ ε := (mem_ball_zero_iff.1 hw).le
    calc _ ≤ ε * (η * M / R) := by gcongr
      _ = 1 / N := by
        simp only [ε]
        field_simp
  have hCR : ε * L < R / 2 := by
    have : ε * L = R * ((1 + 1.65 * η) / (η * N)) := by
      simp only [ε, L]
      field_simp
    rw [this, div_eq_mul_one_div R 2]
    refine mul_lt_mul_of_pos_left ?_ hR
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hG : DifferentiableOn ℂ (fun x : ℂ × E ↦ x.1 • truncatedModifiedField ℂ d x.1 N x.2)
      (ball 0 ε ×ˢ ball y₀ (R / 2)) := by
    simp only [truncatedModifiedField_def]
    refine differentiableOn_fst.smul (DifferentiableOn.fun_sum fun j _ ↦
      (differentiableOn_fst.pow j).smul ?_)
    exact (differentiableOn_modifiedCoeff isOpen_ball hd (j + 1)).comp differentiableOn_snd
      fun x hx ↦ hsub hx.2
  obtain ⟨u, hu, hdiff⟩ := exists_hasDerivWithinAt_differentiableOn_param isOpen_ball hG
    (fun x hx ↦ (hfield hx.1 hx.2).trans (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 hx.1).le
      hL)) (by positivity) hCR
  refine ⟨u, fun w hw ↦ ⟨(hu w hw).1, fun t ht ↦ ?_⟩, hdiff 1 (right_mem_Icc.2 zero_le_one)⟩
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : u w t ∈ ball y₀ (R / 2) :=
    mem_ball_iff_norm.2 ((((hu w hw).2 t ht).1.trans (mul_le_of_le_one_right (by positivity)
      ht.2)).trans_lt hCR)
  refine ⟨hmem t ht, ?_, ((hu w hw).2 t ht).2⟩
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (fun s hs ↦ ((hu w hw).2 s hs).2)
    (fun s hs ↦ hfield hw (hmem s (Ico_subset_Icc_self hs))) t ht
  rw [(hu w hw).1, sub_zero] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) ht.2)

/-- The estimate of the lemma of Schwarz at the step `h`, in terms of `h₀`. -/
private theorem mul_div_pow_le {h h₀ C : ℝ} (hh : 0 < h) (hC : 0 ≤ C) (hh₀ : 4 * h ≤ h₀) :
    Real.exp 1 * h₀ / ⌊h₀ / h⌋₊ * C * (h / (Real.exp 1 * h₀ / ⌊h₀ / h⌋₊)) ^ (⌊h₀ / h⌋₊ + 1) ≤
      h * (Real.exp 1 * C) * Real.exp (-h₀ / h) := by
  set N := ⌊h₀ / h⌋₊
  have hN : 4 ≤ N := Nat.le_floor (by rw [le_div_iff₀ hh]; exact_mod_cast hh₀)
  have hpos : 0 < h₀ := by linarith
  have hNh : N ≤ h₀ / h := Nat.floor_le (by positivity)
  have hr : h / (Real.exp 1 * h₀ / N) ≤ Real.exp (-1) := by
    rw [le_div_iff₀ hh] at hNh
    rw [Real.exp_neg, div_div_eq_mul_div, div_le_iff₀ (by positivity),
      inv_mul_cancel_left₀ (Real.exp_pos 1).ne']
    linarith
  calc _ = h * C * (h / (Real.exp 1 * h₀ / N)) ^ N := by
        rw [pow_succ]
        field_simp
    _ ≤ h * C * Real.exp (-1) ^ N := by gcongr
    _ = h * C * Real.exp (-N) := by rw [← Real.exp_natCast_mul, mul_neg_one]
    _ ≤ h * C * Real.exp (1 + -h₀ / h) := by
        gcongr
        have := (Nat.lt_floor_add_one (h₀ / h)).le
        rw [neg_div]
        linarith
    _ = _ := by
        rw [Real.exp_add]
        ring

/-- The bound `M` is positive if there is a step size `0 < h ≤ h₀ / 4`, where `R` and `μ` are
positive. -/
theorem pos_of_le_bwdH0 (hR : 0 < R) (hμ : 0 < μ) {h : ℝ} (hh : 0 < h)
    (hh₀ : h ≤ bwdH0 R M κ μ / 4) : 0 < M := by
  have hη : 0 < bwdEta κ μ := bwdEta_pos hμ
  have h₀ : 0 < bwdH0 R M κ μ := by linarith
  rw [bwdH0_def, div_pos_iff_of_pos_left hR] at h₀
  exact pos_of_mul_pos_right h₀ (by positivity)

omit [NormedSpace ℂ E] [CompleteSpace E] in
/-- The growth parameter `κ` is nonnegative, since the bound of `d 2` is. -/
private theorem nonneg_of_norm_le (hR : 0 < R) (hM : 0 < M) (hμ : 0 < μ)
    (hdM : ∀ j, 1 ≤ j → ∀ y ∈ ball y₀ R, ‖d j y‖ ≤ μ * M * (2 * κ * M / R) ^ (j - 1)) : 0 ≤ κ := by
  have h := (norm_nonneg _).trans (hdM 2 one_le_two y₀ (mem_ball_self hR))
  have h' : 0 ≤ μ * M * (2 * M / R) * κ := h.trans_eq (by ring)
  exact nonneg_of_mul_nonneg_right h' (by positivity)

/-- A step `h ≤ h₀ / 4` satisfies `h η M ≤ R / 4`, where `h₀ = R / (e η M)`. -/
private theorem mul_le_of_le_bwdH0 {h : ℝ} (hh : 0 < h) (hM : 0 < M) (hμ : 0 < μ)
    (hh₀ : h ≤ bwdH0 R M κ μ / 4) : h * (bwdEta κ μ * M) ≤ R / 4 := by
  have hη : 0 < bwdEta κ μ := bwdEta_pos hμ
  rw [bwdH0_def, div_right_comm, le_div_iff₀ (by positivity)] at hh₀
  refine le_trans ?_ hh₀
  gcongr
  exact le_mul_of_one_le_left hη.le (Real.one_le_exp zero_le_one)

/-- The step of the method stays in the ball of radius `R / 2` about the initial value, for the step
sizes `0 < h ≤ h₀ / 4` of the backward error analysis, under the bounds `‖d_1‖ ≤ M` and
`‖d_j‖ ≤ μ M (2 κ M / R) ^ (j - 1)` with `μ ≥ 1` on the ball of radius `R > 0`. -/
theorem mem_ball_of_hasSum_step (hR : 0 < R) (hμ : 1 ≤ μ)
    (hdM : ∀ j, 1 ≤ j → ∀ y ∈ ball y₀ R, ‖d j y‖ ≤ μ * M * (2 * κ * M / R) ^ (j - 1))
    (hd₁ : ∀ y ∈ ball y₀ R, ‖d 1 y‖ ≤ M) {h : ℝ} (hh : 0 < h) (hh₀ : h ≤ bwdH0 R M κ μ / 4) {y₁ : E}
    (hy₁ : HasSum (fun j ↦ (h : ℂ) ^ (j + 1) • d (j + 1) y₀) (y₁ - y₀)) :
    y₁ ∈ ball y₀ (R / 2) := by
  have hμ₀ : 0 < μ := zero_lt_one.trans_le hμ
  have hM : 0 < M := pos_of_le_bwdH0 hR hμ₀ hh hh₀
  have hκ : 0 ≤ κ := nonneg_of_norm_le hR hM hμ₀ hdM
  have hη : 5 ≤ bwdEta κ μ := five_le_bwdEta hμ
  have hμη : μ ≤ bwdEta κ μ / 2 := by
    have h := two_mul_div_le_bwdEta κ μ
    have h₁ := Real.log_two_gt_d9
    have h₂ := Real.log_two_lt_d9
    rw [mul_div_assoc', div_le_iff₀ (by linarith)] at h
    nlinarith
  have hhR := mul_le_of_le_bwdH0 hh hM hμ₀ hh₀
  have hnorm : ‖(h : ℂ)‖ = h := by simp [hh.le]
  have hq : ‖(h : ℂ)‖ * (2 * κ * M / R) ≤ 1 / 4 := by
    rw [hnorm, mul_div_assoc', div_le_iff₀ hR]
    calc _ ≤ h * (bwdEta κ μ * M) := by
          gcongr
          exact two_mul_le_bwdEta κ μ
      _ ≤ _ := by linarith
  have h := norm_tsum_pow_smul_le (fun j ↦ hdM (j + 1) (by lia) y₀ (mem_ball_self hR))
    (hd₁ y₀ (mem_ball_self hR)) (by positivity) hq
  rw [hy₁.tsum_eq, hnorm] at h
  rw [mem_ball_iff_norm]
  nlinarith [mul_pos hh hM]

/-- A family of functions within a multiple of `‖w‖` of `y₀` tends to `y₀` uniformly. -/
private theorem tendstoUniformlyOn_of_norm_le {F : Type*} [NormedAddCommGroup F] {u : ℂ → ℝ → F}
    {x : F} {L : ℝ} {s : Set ℝ} (h : ∀ᶠ w in 𝓝 0, ∀ t ∈ s, ‖u w t - x‖ ≤ ‖w‖ * L) :
    TendstoUniformlyOn u (fun _ ↦ x) (𝓝 0) s := by
  have hL : Tendsto (fun w : ℂ ↦ ‖w‖ * L) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mul_const L
  refine Metric.tendstoUniformlyOn_iff.2 fun δ hδ ↦ ?_
  filter_upwards [h, hL.eventually_lt_const hδ] with w hw hwδ t ht
  rw [dist_comm, dist_eq_norm]
  exact (hw t ht).trans_lt hwδ

/-- The difference of the flow and the step of the method, for a complex step `w` with
`‖w‖ < ε = R / (η M N)`: it vanishes to the order `N + 1` at `w = 0`, so that the lemma of Schwarz
applies. -/
private theorem norm_flow_sub_step_le (hR : 0 < R) (hM : 0 < M) (hκ : 0 ≤ κ) (hμ : 1 ≤ μ)
    (hd : ∀ j, 1 ≤ j → DifferentiableOn ℂ (d j) (ball y₀ R))
    (hdM : ∀ j, 1 ≤ j → ∀ y ∈ ball y₀ R, ‖d j y‖ ≤ μ * M * (2 * κ * M / R) ^ (j - 1))
    (hd₁ : ∀ y ∈ ball y₀ R, ‖d 1 y‖ ≤ M) {N : ℕ} (hN : 4 ≤ N) {ε : ℝ}
    (hεdef : ε = R / (bwdEta κ μ * M * N)) {u : ℂ → ℝ → E}
    (hu : ∀ w ∈ ball (0 : ℂ) ε, u w 0 = y₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, u w t ∈ ball y₀ (R / 2) ∧
      ‖u w t - y₀‖ ≤ ‖w‖ * (M * (1 + 1.65 * bwdEta κ μ)) ∧
      HasDerivWithinAt (u w) (w • truncatedModifiedField ℂ d w N (u w t)) (Icc 0 1) t)
    (hudiff : DifferentiableOn ℂ (fun w ↦ u w 1) (ball 0 ε)) {w : ℂ} (hwε : w ∈ ball (0 : ℂ) ε) :
    ‖u w 1 - y₀ - ∑' j, w ^ (j + 1) • d (j + 1) y₀‖ ≤
      ε * (M * (2 + 1.65 * bwdEta κ μ + μ)) * (‖w‖ / ε) ^ (N + 1) := by
  have hη : 0 < bwdEta κ μ := bwdEta_pos (zero_lt_one.trans_le hμ)
  have hN' : (4 : ℝ) ≤ N := mod_cast hN
  have hε : 0 < ε := hεdef ▸ by positivity
  have hball := ball_mem_nhds (0 : ℂ) hε
  have hc (j : ℕ) : ‖d (j + 1) y₀‖ ≤ μ * M * (2 * κ * M / R) ^ j :=
    hdM (j + 1) (by lia) y₀ (mem_ball_self hR)
  have hq : 0 ≤ 2 * κ * M / R := by positivity
  have hw {w : ℂ} (hw : w ∈ ball (0 : ℂ) ε) : ‖w‖ * (2 * κ * M / R) ≤ 1 / 4 := by
    calc _ ≤ ε * (bwdEta κ μ * M / R) := by
          gcongr
          · exact (mem_ball_zero_iff.1 hw).le
          · exact two_mul_le_bwdEta κ μ
      _ = 1 / N := by
          rw [hεdef]
          field_simp
      _ ≤ _ := by gcongr
  set f : ℂ → E := fun w ↦ u w 1 - y₀ - ∑' j, w ^ (j + 1) • d (j + 1) y₀
  have hfle {w : ℂ} (hwε : w ∈ ball (0 : ℂ) ε) :
      ‖f w‖ ≤ ‖w‖ * (M * (2 + 1.65 * bwdEta κ μ + μ)) := by
    refine (norm_sub_le_of_le ((hu w hwε).2 1 (right_mem_Icc.2 zero_le_one)).2.1
      (norm_tsum_pow_smul_le hc (hd₁ y₀ (mem_ball_self hR)) hq (hw hwε))).trans_eq ?_
    ring
  have hf₀ : f 0 = 0 := by simpa using hfle (mem_ball_self hε)
  have hfdiff : DifferentiableOn ℂ f (ball 0 ε) := by
    refine (hudiff.sub_const y₀).sub (differentiableOn_tsum_of_summable_norm
      (summable_quarter (ε * (μ * M))) (fun j ↦ by fun_prop) isOpen_ball fun j w hwε ↦ ?_)
    refine (norm_pow_smul_le hc hq (hw hwε) j).trans ?_
    have := (mem_ball_zero_iff.1 hwε).le
    gcongr
  have hfO : f =O[𝓝 0] fun w ↦ w ^ (N + 1) := by
    have h₁ := isBigO_flow_truncatedModifiedField isOpen_ball hd (mem_ball_self hR) N
      (eventually_of_mem hball fun w hwε ↦ (hu w hwε).1)
      (eventually_of_mem hball fun w hwε t ht ↦ ((hu w hwε).2 t ht).2.2)
      (tendstoUniformlyOn_of_norm_le (eventually_of_mem hball fun w hwε t ht ↦
        ((hu w hwε).2 t ht).2.1))
    refine (h₁.sub (isBigO_tsum_sub_sum hc hq N)).congr_left fun w ↦ ?_
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [add_comm 1, f]
    abel
  have hschwarz := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := N) hfdiff
    (R₂ := ε * (M * (2 + 1.65 * bwdEta κ μ + μ))) (fun w hwε ↦ ?_) ?_ hwε
  · simpa [hf₀] using hschwarz
  · rw [hf₀, mem_closedBall_zero_iff]
    refine (hfle hwε).trans ?_
    gcongr
    exact (mem_ball_zero_iff.1 hwε).le
  · simp only [hf₀, sub_zero]
    exact hfO.trans_isLittleO ((Asymptotics.isLittleO_pow_pow N.lt_succ_self).norm_right.congr_right
      fun w ↦ norm_pow w N)

/-- **The local error of the truncated modified equation.** Let the coefficients `d_j`, `j ≥ 1`, of
a one-step method be holomorphic on the ball of radius `R` about `y₀` in a complex Banach space,
with `‖d_1‖ ≤ M` and `‖d_j‖ ≤ μ M (2 κ M / R) ^ (j - 1)` there and `μ ≥ 1`. Let `0 < h ≤ h₀ / 4`
with `h₀ = R / (e η M)`, `η = bwdEta κ μ`, and let `y₁ = y₀ + h d_1 y₀ + h² d_2 y₀ + ⋯` be the step
of the method. Then the modified equation truncated after `⌊h₀ / h⌋` terms has a solution `z` on
`[0, h]` with `z 0 = y₀` that stays in the ball of radius `R / 2`, and
`‖z h - y₁‖ ≤ h γ M exp (-h₀ / h)` with `γ = e (2 + 1.65 η + μ)`. -/
theorem exists_truncatedFlow_norm_sub_le (hR : 0 < R) (hμ : 1 ≤ μ)
    (hd : ∀ j, 1 ≤ j → DifferentiableOn ℂ (d j) (ball y₀ R))
    (hdM : ∀ j, 1 ≤ j → ∀ y ∈ ball y₀ R, ‖d j y‖ ≤ μ * M * (2 * κ * M / R) ^ (j - 1))
    (hd₁ : ∀ y ∈ ball y₀ R, ‖d 1 y‖ ≤ M) {h : ℝ} (hh : 0 < h) (hh₀ : h ≤ bwdH0 R M κ μ / 4) {y₁ : E}
    (hy₁ : HasSum (fun j ↦ (h : ℂ) ^ (j + 1) • d (j + 1) y₀) (y₁ - y₀)) :
    ∃ z : ℝ → E, z 0 = y₀ ∧
      (∀ t ∈ Icc 0 h, z t ∈ ball y₀ (R / 2) ∧ HasDerivWithinAt z
        (truncatedModifiedField ℂ d h ⌊bwdH0 R M κ μ / h⌋₊ (z t)) (Icc 0 h) t) ∧
      ‖z h - y₁‖ ≤ h * bwdGamma κ μ * M * Real.exp (-bwdH0 R M κ μ / h) := by
  have hμ₀ : 0 < μ := zero_lt_one.trans_le hμ
  have hM : 0 < M := pos_of_le_bwdH0 hR hμ₀ hh hh₀
  have hκ : 0 ≤ κ := nonneg_of_norm_le hR hM hμ₀ hdM
  have hη : 5 ≤ bwdEta κ μ := five_le_bwdEta hμ
  set N := ⌊bwdH0 R M κ μ / h⌋₊
  have hN : 4 ≤ N := Nat.le_floor (by rw [le_div_iff₀ hh]; push_cast; linarith)
  set ε := R / (bwdEta κ μ * M * N) with hεdef
  have hεh : ε = Real.exp 1 * bwdH0 R M κ μ / N := by
    rw [hεdef, bwdH0_def]
    field_simp
  have hhε : (h : ℂ) ∈ ball (0 : ℂ) ε := by
    have h₀pos : 0 < bwdH0 R M κ μ := by linarith
    have hNh : N * h ≤ bwdH0 R M κ μ := by
      rw [← le_div_iff₀ hh]
      exact Nat.floor_le (by positivity)
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hh.le, hεh, lt_div_iff₀ (by positivity), mul_comm]
    exact hNh.trans_lt (lt_mul_of_one_lt_left h₀pos (Real.one_lt_exp_iff.2 one_pos))
  obtain ⟨u, hu, hudiff⟩ := exists_truncatedFlow_param hR hM hμ hd hdM hd₁ hN
  have hdiff := norm_flow_sub_step_le hR hM hκ hμ hd hdM hd₁ hN hεdef hu hudiff hhε
  rw [hy₁.tsum_eq, sub_sub_sub_cancel_right, Complex.norm_of_nonneg hh.le, hεh] at hdiff
  refine ⟨fun t ↦ u h (t / h), by simpa using (hu h hhε).1, fun t ht ↦ ?_, ?_⟩
  · have hmaps : MapsTo (fun t ↦ t / h) (Icc 0 h) (Icc (0 : ℝ) 1) := fun s hs ↦
      ⟨div_nonneg hs.1 hh.le, (div_le_one hh).2 hs.2⟩
    obtain ⟨hmem, -, hder⟩ := (hu h hhε).2 _ (hmaps ht)
    have h₁ : HasDerivWithinAt (fun t ↦ t / h) h⁻¹ (Icc 0 h) t := by
      simpa using (hasDerivWithinAt_id t _).div_const h
    refine ⟨hmem, (hder.scomp t h₁ hmaps).congr_deriv ?_⟩
    rw [Complex.coe_smul, inv_smul_smul₀ hh.ne']
  · simp only [div_self hh.ne']
    refine (hdiff.trans (mul_div_pow_le hh (by positivity) (by linarith))).trans_eq ?_
    rw [bwdGamma_def]
    ring


end

end

end TauCeti
