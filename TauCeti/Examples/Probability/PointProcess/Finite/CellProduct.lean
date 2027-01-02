/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Pseudolikelihood.CellProduct

/-!
# Cell products for a homogeneous Poisson process

For the density `β ^ n(x)` the conditional density in a cell `B`, times `e^{-μ(B)}`, is the
pseudolikelihood `e^{-β μ(B)} β ^ n(x ∩ B)` on `B`. So the cell products of
`TauCeti.tendsto_prod_cellConditionalDensity` do not depend on the partition: each of them is the
limit, which is the likelihood of the Poisson process of intensity `β μ`.
-/

public section

open Finset MeasureTheory TauCeti.Probability
open scoped ENNReal NNReal TauCeti.FiniteConfiguration

namespace TauCeti.Examples.CellProduct

variable {S : Type*} [MeasurableSpace S] [MeasurableEq S] [DecidableEq S]

open scoped Classical in
/-- The conditional density in a cell of finite measure for a homogeneous Poisson process of rate
`β ≠ 0`. -/
theorem cellConditionalDensity_pow_card (μ : Measure S) {B : Set S}
    [NullSingletonClass (μ.restrict B)] (hB : NullMeasurableSet B μ) (hμ : μ B ≠ ∞) {β : ℝ≥0}
    (hβ : β ≠ 0) (x : Finset S) :
    ENNReal.expNeg (μ B) * cellConditionalDensity μ (fun y ↦ β ^ y.card) B x =
      ENNReal.expNeg (β * μ B) * (β : ℝ≥0∞) ^ (x.filter (· ∈ B)).card := by
  have hcard : ∫⁻ y, ((β ^ (y ∪ x.filter (· ∉ B)).card : ℝ≥0) : ℝ≥0∞) ∂poissonConfigLaw μ B =
      ENNReal.ofReal (Real.exp ((β - 1) * (μ B).toReal)) *
        (β : ℝ≥0∞) ^ (x.filter (· ∉ B)).card := by
    rw [← lintegral_pow_card_poissonConfigLaw μ hμ β,
      ← lintegral_mul_const' _ _ (by finiteness)]
    refine lintegral_congr_ae ((ae_subset_poissonConfigLaw μ hB).mono fun y hy ↦ ?_)
    have hd : Disjoint y (x.filter (· ∉ B)) :=
      disjoint_left.2 fun ξ hξ hξ' ↦ (mem_filter.1 hξ').2 (hy hξ)
    simp only [card_union_of_disjoint hd, pow_add, ENNReal.coe_mul, ENNReal.coe_pow]
  have hb : (β : ℝ≥0∞) ^ (x.filter (· ∉ B)).card ≠ 0 := by simpa using fun h ↦ (hβ h).elim
  have hexp : ENNReal.ofReal (Real.exp ((β - 1) * (μ B).toReal)) * ENNReal.expNeg (β * μ B) =
      ENNReal.expNeg (μ B) := by
    rw [ENNReal.ofReal_exp_mul_expNeg _ (by finiteness), ENNReal.coe_expNeg_eq_ofReal hμ,
      ENNReal.toReal_mul, ENNReal.coe_toReal]
    congr 2
    ring
  rw [cellConditionalDensity_def, hcard, ← card_filter_add_card_filter_not (s := x) (· ∈ B),
    pow_add, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_pow,
    ENNReal.mul_div_mul_right _ _ hb (by finiteness), ← hexp, mul_right_comm,
    ENNReal.mul_div_cancel (by positivity) ENNReal.ofReal_ne_top, mul_comm]

end TauCeti.Examples.CellProduct
