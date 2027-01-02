/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ModifiedEquation.LocalError
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Near conservation of energy over exponentially long times

Let `I` be a first integral of the modified equation of a one-step method, truncated after
`⌊h₀ / h⌋` terms. Since one step of the method differs from the flow of the truncated equation by at
most `h γ M exp (-h₀ / h)` (`TauCeti.exists_truncatedFlow_norm_sub_le`), a `Λ`-Lipschitz `I` drifts
along the numerical solution by at most `n h γ M Λ exp (-h₀ / h)` in `n` steps
(`TauCeti.norm_modifiedEnergy_sub_le`). Over the exponentially long time `n h ≤ exp (h₀ / (2 h))`
the drift is at most `γ M Λ exp (-h₀ / (2 h))` (`TauCeti.norm_modifiedEnergy_sub_le_exp`), and a
function `H` within `δ` of `I` drifts by at most `2 δ` more
(`TauCeti.norm_energy_sub_le_of_modifiedEnergy`).

For a symplectic method, `I` is the truncated modified Hamiltonian and `H` the energy. The functions
have values in a normed space, so that several first integrals can be treated at once.

## References

* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer, 2006,
  Theorem IX.8.1 and its proof.
* G. Benettin and A. Giorgilli, *On the Hamiltonian interpolation of near-to-the-identity symplectic
  mappings with application to symplectic integration algorithms*, J. Statist. Phys. 74 (1994),
  1117–1143.
-/

public section

open Metric Set
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {d : ℕ → E → E}
  {y₀ : E} {R M κ μ : ℝ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- **The local drift of a first integral of the truncated modified equation.** Under the hypotheses
of `exists_truncatedFlow_norm_sub_le`, let `I` be complex differentiable and `Λ`-Lipschitz on the
ball of radius `R / 2` about `y₀`, and let its derivative along the modified equation truncated
after `⌊h₀ / h⌋` terms vanish there. Then one step of the method changes `I` by at most `h γ M Λ exp
(-h₀ / h)`. -/
theorem norm_firstIntegral_step_sub_le (hR : 0 < R) (hμ : 1 ≤ μ)
    (hd : ∀ j, 1 ≤ j → DifferentiableOn ℂ (d j) (ball y₀ R))
    (hdM : ∀ j, 1 ≤ j → ∀ y ∈ ball y₀ R, ‖d j y‖ ≤ μ * M * (2 * κ * M / R) ^ (j - 1))
    (hd₁ : ∀ y ∈ ball y₀ R, ‖d 1 y‖ ≤ M) {h : ℝ} (hh : 0 < h) (hh₀ : h ≤ bwdH0 R M κ μ / 4) {y₁ : E}
    (hy₁ : HasSum (fun j ↦ (h : ℂ) ^ (j + 1) • d (j + 1) y₀) (y₁ - y₀)) {I : E → G} {Λ : ℝ≥0}
    (hI : DifferentiableOn ℂ I (ball y₀ (R / 2))) (hΛ : LipschitzOnWith Λ I (ball y₀ (R / 2)))
    (hfirst : ∀ y ∈ ball y₀ (R / 2),
      fderiv ℂ I y (truncatedModifiedField ℂ d h ⌊bwdH0 R M κ μ / h⌋₊ y) = 0) :
    ‖I y₁ - I y₀‖ ≤ h * bwdGamma κ μ * M * Λ * Real.exp (-bwdH0 R M κ μ / h) := by
  obtain ⟨z, hz₀, hz, hzh⟩ := exists_truncatedFlow_norm_sub_le hR hμ hd hdM hd₁ hh hh₀ hy₁
  have hder (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivWithinAt (I ∘ z) 0 (Icc 0 h) t := by
    have hIt := (hI.differentiableAt (isOpen_ball.mem_nhds (hz t ht).1)).hasFDerivAt
    exact ((hIt.restrictScalars ℝ).comp_hasDerivWithinAt t (hz t ht).2).congr_deriv
      (hfirst _ (hz t ht).1)
  have hconst : I (z h) = I y₀ := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hder (C := 0) (by simp) h
      (right_mem_Icc.2 hh.le)
    simpa [hz₀, sub_eq_zero] using h
  rw [← hconst, norm_sub_rev]
  refine (hΛ.norm_sub_le (hz h (right_mem_Icc.2 hh.le)).1
    (mem_ball_of_hasSum_step hR hμ hdM hd₁ hh hh₀ hy₁)).trans ?_
  calc _ ≤ Λ * (h * bwdGamma κ μ * M * Real.exp (-bwdH0 R M κ μ / h)) := by gcongr
    _ = _ := by ring

variable {K : Set E} {h : ℝ} {I : E → G} {Λ : ℝ≥0} {y : ℕ → E} {n : ℕ}

/-- **The drift of a first integral of the truncated modified equation along the numerical
solution.** Let the hypotheses of `exists_truncatedFlow_norm_sub_le` hold about every point of a set
`K`, and let `I` be complex differentiable and `Λ`-Lipschitz on the balls of radius `R / 2` about
the points of `K`, with vanishing derivative along the modified equation truncated after `⌊h₀ / h⌋`
terms. If the first `n` values `y 0, …, y (n - 1)` of a numerical solution lie in `K`, then `I`
changes from `y 0` to `y n` by at most `n h γ M Λ exp (-h₀ / h)`. -/
theorem norm_modifiedEnergy_sub_le (hR : 0 < R) (hμ : 1 ≤ μ)
    (hd : ∀ x ∈ K, ∀ j, 1 ≤ j → DifferentiableOn ℂ (d j) (ball x R))
    (hdM : ∀ x ∈ K, ∀ j, 1 ≤ j → ∀ y ∈ ball x R, ‖d j y‖ ≤ μ * M * (2 * κ * M / R) ^ (j - 1))
    (hd₁ : ∀ x ∈ K, ∀ y ∈ ball x R, ‖d 1 y‖ ≤ M) (hh : 0 < h) (hh₀ : h ≤ bwdH0 R M κ μ / 4)
    (hI : ∀ x ∈ K, DifferentiableOn ℂ I (ball x (R / 2)))
    (hΛ : ∀ x ∈ K, LipschitzOnWith Λ I (ball x (R / 2)))
    (hfirst : ∀ x ∈ K, ∀ y ∈ ball x (R / 2),
      fderiv ℂ I y (truncatedModifiedField ℂ d h ⌊bwdH0 R M κ μ / h⌋₊ y) = 0)
    (hyK : ∀ k < n, y k ∈ K)
    (hy : ∀ k < n, HasSum (fun j ↦ (h : ℂ) ^ (j + 1) • d (j + 1) (y k)) (y (k + 1) - y k)) :
    ‖I (y n) - I (y 0)‖ ≤ n * h * bwdGamma κ μ * M * Λ * Real.exp (-bwdH0 R M κ μ / h) := by
  rw [← Finset.sum_range_sub (fun k ↦ I (y k))]
  refine (norm_sum_le_of_le _ fun k hk ↦ ?_).trans_eq (b := ∑ _k ∈ Finset.range n,
    h * bwdGamma κ μ * M * Λ * Real.exp (-bwdH0 R M κ μ / h)) ?_
  · have hk' := Finset.mem_range.1 hk
    have hK := hyK k hk'
    exact norm_firstIntegral_step_sub_le hR hμ (hd _ hK) (hdM _ hK) (hd₁ _ hK) hh hh₀ (hy k hk')
      (hI _ hK) (hΛ _ hK) (hfirst _ hK)
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring

/-- **Near conservation over exponentially long times.** In the setting of
`norm_modifiedEnergy_sub_le`, if moreover `n h ≤ exp (h₀ / (2 h))`, then `I` changes from `y 0` to
`y n` by at most `γ M Λ exp (-h₀ / (2 h))`. -/
theorem norm_modifiedEnergy_sub_le_exp (hR : 0 < R) (hμ : 1 ≤ μ)
    (hd : ∀ x ∈ K, ∀ j, 1 ≤ j → DifferentiableOn ℂ (d j) (ball x R))
    (hdM : ∀ x ∈ K, ∀ j, 1 ≤ j → ∀ y ∈ ball x R, ‖d j y‖ ≤ μ * M * (2 * κ * M / R) ^ (j - 1))
    (hd₁ : ∀ x ∈ K, ∀ y ∈ ball x R, ‖d 1 y‖ ≤ M) (hh : 0 < h) (hh₀ : h ≤ bwdH0 R M κ μ / 4)
    (hI : ∀ x ∈ K, DifferentiableOn ℂ I (ball x (R / 2)))
    (hΛ : ∀ x ∈ K, LipschitzOnWith Λ I (ball x (R / 2)))
    (hfirst : ∀ x ∈ K, ∀ y ∈ ball x (R / 2),
      fderiv ℂ I y (truncatedModifiedField ℂ d h ⌊bwdH0 R M κ μ / h⌋₊ y) = 0)
    (hyK : ∀ k < n, y k ∈ K)
    (hy : ∀ k < n, HasSum (fun j ↦ (h : ℂ) ^ (j + 1) • d (j + 1) (y k)) (y (k + 1) - y k))
    (hn : n * h ≤ Real.exp (bwdH0 R M κ μ / (2 * h))) :
    ‖I (y n) - I (y 0)‖ ≤ bwdGamma κ μ * M * Λ * Real.exp (-bwdH0 R M κ μ / (2 * h)) := by
  have hμ₀ : 0 < μ := zero_lt_one.trans_le hμ
  have hM : 0 < M := pos_of_le_bwdH0 hR hμ₀ hh hh₀
  have hγ := bwdGamma_pos (κ := κ) hμ₀
  refine (norm_modifiedEnergy_sub_le hR hμ hd hdM hd₁ hh hh₀ hI hΛ hfirst hyK hy).trans ?_
  calc _ = n * h * (bwdGamma κ μ * M * Λ * Real.exp (-bwdH0 R M κ μ / h)) := by ring
    _ ≤ Real.exp (bwdH0 R M κ μ / (2 * h)) *
          (bwdGamma κ μ * M * Λ * Real.exp (-bwdH0 R M κ μ / h)) := by gcongr
    _ = bwdGamma κ μ * M * Λ *
          Real.exp (bwdH0 R M κ μ / (2 * h) + -bwdH0 R M κ μ / h) := by
        rw [Real.exp_add]
        ring
    _ = _ := by
        congr 2
        field_simp
        ring

/-- **The energy of the numerical solution over exponentially long times.** In the setting of
`norm_modifiedEnergy_sub_le_exp`, let `H` be a function within `δ` of the first integral `I` at the
points `y 0` and `y n`. Then `H` changes from `y 0` to `y n` by at most
`2 δ + γ M Λ exp (-h₀ / (2 h))`. For a symplectic method of order `p` with the Hamiltonian `H` and
its truncated modified Hamiltonian `I`, one has `δ = c h ^ p`. -/
theorem norm_energy_sub_le_of_modifiedEnergy (hR : 0 < R) (hμ : 1 ≤ μ)
    (hd : ∀ x ∈ K, ∀ j, 1 ≤ j → DifferentiableOn ℂ (d j) (ball x R))
    (hdM : ∀ x ∈ K, ∀ j, 1 ≤ j → ∀ y ∈ ball x R, ‖d j y‖ ≤ μ * M * (2 * κ * M / R) ^ (j - 1))
    (hd₁ : ∀ x ∈ K, ∀ y ∈ ball x R, ‖d 1 y‖ ≤ M) (hh : 0 < h) (hh₀ : h ≤ bwdH0 R M κ μ / 4)
    (hI : ∀ x ∈ K, DifferentiableOn ℂ I (ball x (R / 2)))
    (hΛ : ∀ x ∈ K, LipschitzOnWith Λ I (ball x (R / 2)))
    (hfirst : ∀ x ∈ K, ∀ y ∈ ball x (R / 2),
      fderiv ℂ I y (truncatedModifiedField ℂ d h ⌊bwdH0 R M κ μ / h⌋₊ y) = 0)
    (hyK : ∀ k < n, y k ∈ K)
    (hy : ∀ k < n, HasSum (fun j ↦ (h : ℂ) ^ (j + 1) • d (j + 1) (y k)) (y (k + 1) - y k))
    (hn : n * h ≤ Real.exp (bwdH0 R M κ μ / (2 * h))) {H : E → G} {δ : ℝ}
    (hH₀ : ‖H (y 0) - I (y 0)‖ ≤ δ) (hHn : ‖H (y n) - I (y n)‖ ≤ δ) :
    ‖H (y n) - H (y 0)‖ ≤
      2 * δ + bwdGamma κ μ * M * Λ * Real.exp (-bwdH0 R M κ μ / (2 * h)) := by
  have hdrift := norm_modifiedEnergy_sub_le_exp hR hμ hd hdM hd₁ hh hh₀ hI hΛ hfirst hyK hy hn
  calc _ = ‖(H (y n) - I (y n)) + (I (y n) - I (y 0)) - (H (y 0) - I (y 0))‖ := by
        congr 1
        abel
    _ ≤ δ + bwdGamma κ μ * M * Λ * Real.exp (-bwdH0 R M κ μ / (2 * h)) + δ :=
        norm_sub_le_of_le (norm_add_le_of_le hHn hdrift) hH₀
    _ = _ := by ring

end TauCeti
