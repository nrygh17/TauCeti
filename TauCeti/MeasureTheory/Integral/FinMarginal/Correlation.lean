/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.Integral.FinMarginal
import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.MeasureTheory.MeasurableSpace.Sigma

/-!
# Correlation functions of a random number of exchangeable particles

Let the number `N` of particles in `α` be random, and let `W_N / N!` be the density of the
configurations `(x_1, …, x_N)` of `N` particles with respect to a measure `μ`, with `W_N` symmetric.
The **correlation function** of order `n` is

`F_n(x_1, …, x_n) = ∑_p (1 / p!) ∫ W_{n + p}(x_1, …, x_n, y_1, …, y_p) dμ(y_1) ⋯ dμ(y_p)`

(`TauCeti.finCorrelation`). It is the density of the expected number of `n`-tuples of distinct
particles (`TauCeti.lintegral_sum_embedding_eq_finCorrelation`):

`𝔼 ∑_{i_1, …, i_n distinct} h(x_{i_1}, …, x_{i_n}) = ∫ F_n h`.

The densities `W_N` are also called Janossy densities, and the functions `F_n` product densities or
factorial moment densities.

## References

* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*, Vol. I,
  2nd ed., Springer 2003, §5.3 and §5.4.
* T. Bodineau, I. Gallagher, L. Saint-Raymond and S. Simonella, *Statistical dynamics of a hard
  sphere gas: fluctuating Boltzmann equation and large deviations*, Ann. of Math. **198** (2023);
  arXiv:2008.10403v2, (1.1.9) and (1.1.10).
-/

public section

open MeasureTheory
open scoped ENNReal Nat

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {n : ℕ} {μ : Measure α}
  {W : ∀ N, (Fin N → α) → ℝ≥0∞}

/-- The **correlation function** of order `n` of a random number of particles with the densities
`W N / N!` of the configurations of `N` particles:
`∑_p (1 / p!) ∫ W_{n + p}(x_1, …, x_n, y_1, …, y_p) dμ(y_1) ⋯ dμ(y_p)`. -/
noncomputable def finCorrelation (μ : Measure α) (W : ∀ N, (Fin N → α) → ℝ≥0∞) (n : ℕ)
    (x : Fin n → α) : ℝ≥0∞ :=
  ∑' p : ℕ, (p ! : ℝ≥0∞)⁻¹ * ∫⁻ y : Fin p → α, W (n + p) (Fin.append x y) ∂Measure.pi fun _ ↦ μ

/-- The defining formula of `finCorrelation`. -/
theorem finCorrelation_def (μ : Measure α) (W : ∀ N, (Fin N → α) → ℝ≥0∞) (n : ℕ)
    (x : Fin n → α) : finCorrelation μ W n x = ∑' p : ℕ, (p ! : ℝ≥0∞)⁻¹ *
      ∫⁻ y : Fin p → α, W (n + p) (Fin.append x y) ∂Measure.pi fun _ ↦ μ := (rfl)

/-- The correlation function of order `n` as a series of marginals of order `n`. -/
theorem finCorrelation_eq_tsum_finMarginal (μ : Measure α) (W : ∀ N, (Fin N → α) → ℝ≥0∞) (n : ℕ)
    (x : Fin n → α) : finCorrelation μ W n x =
      ∑' p : ℕ, (p ! : ℝ≥0∞)⁻¹ * finMarginal μ (n.le_add_right p) (W (n + p)) x := by
  simp only [finCorrelation_def, finMarginal_eq_lintegral_append]

/-- The correlation function vanishes at `x` when the densities vanish at every configuration that
contains `x`. -/
theorem finCorrelation_eq_zero {x : Fin n → α}
    (h : ∀ p (y : Fin p → α), W (n + p) (Fin.append x y) = 0) : finCorrelation μ W n x = 0 := by
  simp [finCorrelation_def, h]

/-- **The correlation functions of symmetric densities are symmetric.** -/
theorem finCorrelation_comp_perm
    (hW : ∀ N (τ : Equiv.Perm (Fin N)) (z : Fin N → α), W N (z ∘ τ) = W N z)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → α) :
    finCorrelation μ W n (x ∘ σ) = finCorrelation μ W n x := by
  simp only [finCorrelation_eq_tsum_finMarginal, finMarginal_comp_perm (hW _)]

variable [SigmaFinite μ]

/-- The correlation functions of measurable densities are measurable. -/
theorem measurable_finCorrelation (hW : ∀ N, Measurable (W N)) (n : ℕ) :
    Measurable (finCorrelation μ W n) := by
  simp only [funext (finCorrelation_eq_tsum_finMarginal μ W n)]
  exact .tsum fun p ↦ (measurable_finMarginal (hW _) _).const_mul _

omit [SigmaFinite μ] in
/-- Integrals against the law with the densities `W N / N!` as series over the number of
particles. -/
private theorem lintegral_sum_map_sigmaMk_withDensity (hW : ∀ N, Measurable (W N))
    {F : ∀ N, (Fin N → α) → ℝ≥0∞} (hF : ∀ N, Measurable (F N)) :
    ∫⁻ q : (Σ N : ℕ, Fin N → α), F q.1 q.2 ∂(Measure.sum fun N ↦
      ((Measure.pi fun _ ↦ μ).withDensity fun z ↦ W N z / N !).map (Sigma.mk N)) =
      ∑' N : ℕ, ∫⁻ z, W N z / N ! * F N z ∂(Measure.pi fun _ ↦ μ) := by
  rw [lintegral_sum_measure]
  refine tsum_congr fun N ↦ ?_
  rw [(measurableEmbedding_sigmaMk N).lintegral_map]
  exact lintegral_withDensity_eq_lintegral_mul _ ((hW N).div_const _) (hF N)

/-- The expected sum over the `n`-tuples of distinct particles, on the event of `N` particles. -/
private theorem lintegral_sum_embedding_mul (hW : ∀ N, Measurable (W N))
    (hW' : ∀ N (τ : Equiv.Perm (Fin N)) (z : Fin N → α), W N (z ∘ τ) = W N z)
    {h : (Fin n → α) → ℝ≥0∞} (hh : Measurable h) (p : ℕ) :
    ∫⁻ z, W (n + p) z / (n + p)! * ∑ a : Fin n ↪ Fin (n + p), h (z ∘ a) ∂(Measure.pi fun _ ↦ μ) =
      ∫⁻ x, (p ! : ℝ≥0∞)⁻¹ * finMarginal μ (n.le_add_right p) (W (n + p)) x * h x
        ∂(Measure.pi fun _ ↦ μ) := by
  have hm (a : Fin n ↪ Fin (n + p)) : Measurable fun z : Fin (n + p) → α ↦
      W (n + p) z * h (z ∘ a) :=
    (hW _).mul (hh.comp (.of_eval fun i ↦ measurable_pi_apply _))
  have hc : ((n + p)! : ℝ≥0∞)⁻¹ * ((n + p).descFactorial n : ℕ) = (p ! : ℝ≥0∞)⁻¹ := by
    have hf := Nat.factorial_mul_descFactorial (n.le_add_right p)
    rw [Nat.add_sub_cancel_left] at hf
    rw [← hf, Nat.cast_mul, ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _))
      (.inl (ENNReal.natCast_ne_top _)), mul_assoc, ENNReal.inv_mul_cancel _
      (ENNReal.natCast_ne_top _), mul_one]
    exact Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 (n.le_add_right p)).ne'
  simp only [mul_assoc, div_eq_mul_inv, mul_left_comm _ ((_ : ℝ≥0∞)⁻¹)]
  rw [lintegral_const_mul' _ _ (by simp [Nat.factorial_ne_zero]),
    lintegral_const_mul' _ _ (by simp [Nat.factorial_ne_zero]),
    lintegral_finMarginal_mul (hW _) _ hh]
  simp only [Finset.mul_sum]
  rw [lintegral_finsetSum _ fun a _ ↦ hm a]
  simp only [lintegral_mul_comp_embedding (hW' _) _ (n.le_add_right p) h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hc]

/-- **The correlation function is the density of the `n`-tuples of distinct particles.** If the
number of particles is random and the configurations of `N` particles have the density `W N / N!`,
with `W N` measurable and symmetric, then the expectation of the sum of `h(x_{i_1}, …, x_{i_n})`
over the distinct labels `i_1, …, i_n` is `∫ F_n h`. -/
theorem lintegral_sum_embedding_eq_finCorrelation (hW : ∀ N, Measurable (W N))
    (hW' : ∀ N (τ : Equiv.Perm (Fin N)) (z : Fin N → α), W N (z ∘ τ) = W N z)
    {h : (Fin n → α) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ q : (Σ N : ℕ, Fin N → α), ∑ a : Fin n ↪ Fin q.1, h (q.2 ∘ a)
        ∂(Measure.sum fun N ↦ ((Measure.pi fun _ ↦ μ).withDensity fun z ↦ W N z / N !).map
          (Sigma.mk N)) =
      ∫⁻ x, finCorrelation μ W n x * h x ∂(Measure.pi fun _ ↦ μ) := by
  have hm {N : ℕ} (a : Fin n ↪ Fin N) : Measurable fun z : Fin N → α ↦ h (z ∘ a) :=
    hh.comp (.of_eval fun i ↦ measurable_pi_apply _)
  have h₁ := lintegral_sum_map_sigmaMk_withDensity (μ := μ) hW
    (F := fun N z ↦ ∑ a : Fin n ↪ Fin N, h (z ∘ a)) fun N ↦
      Finset.measurable_fun_sum _ fun a _ ↦ hm a
  have h₂ := (add_right_injective n).tsum_eq (f := fun N : ℕ ↦ ∫⁻ z : Fin N → α,
    W N z / N ! * ∑ a : Fin n ↪ Fin N, h (z ∘ a) ∂(Measure.pi fun _ ↦ μ)) fun N hN ↦ by
      by_contra hn
      have : IsEmpty (Fin n ↪ Fin N) := Function.Embedding.isEmpty_of_card_lt <| by
        rw [Fintype.card_fin, Fintype.card_fin]
        by_contra! hle
        exact hn ⟨N - n, Nat.add_sub_of_le hle⟩
      simp at hN
  rw [h₁, ← h₂]
  simp only [lintegral_sum_embedding_mul hW hW' hh, finCorrelation_eq_tsum_finMarginal,
    ← ENNReal.tsum_mul_right]
  exact (lintegral_tsum fun p ↦
    (((measurable_finMarginal (hW _) _).const_mul _).mul hh).aemeasurable).symm

end TauCeti
