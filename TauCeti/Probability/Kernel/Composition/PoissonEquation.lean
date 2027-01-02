/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Composition.Power

/-!
# The Poisson equation and the powers of a kernel

Let `κ` be a kernel and let `h` and `g` be measurable functions with values in `[0, ∞]` such that
`h x = g x + ∫⁻ y, h y ∂κ x` for every state `x`. Iterating the equation gives

```text
h x = ∑_{t < n} ∫⁻ y, g y ∂(κ^t) x + ∫⁻ y, h y ∂(κ^n) x.
```

If moreover `h ≤ C g` for a finite constant `C` and `h x` is finite, then the last term tends to
zero, and `h x` is the sum of the series `∑_t ∫⁻ y, g y ∂(κ^t) x`. For `g` the indicator of a set of
states which the chain leaves for ever, this computes the mean time spent in that set.

The bound `h ≤ C g` cannot be dropped: for a Markov kernel and `g = 0`, every constant function `h`
solves the equation, while the series is zero.

## Main statements

* `ProbabilityTheory.Kernel.eq_sum_range_lintegral_pow_add`: the iterated equation.
* `ProbabilityTheory.Kernel.tsum_lintegral_pow_eq`: the sum of the series.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α] {κ : Kernel α α} {g h : α → ℝ≥0∞}

/-- If `h x = g x + ∫⁻ y, h y ∂κ x` for every `x`, with `g` and `h` measurable, then `h x` is the
sum of the integrals of `g` against the first `n` powers of `κ` at `x` and of the integral of `h`
against `(κ ^ n) x`. -/
theorem eq_sum_range_lintegral_pow_add (hg : Measurable g) (hh : Measurable h)
    (heq : ∀ x, h x = g x + ∫⁻ y, h y ∂κ x) (x : α) (n : ℕ) :
    h x = ∑ t ∈ range n, ∫⁻ y, g y ∂(κ ^ t) x + ∫⁻ y, h y ∂(κ ^ n) x := by
  induction n with
  | zero => simp [lintegral_dirac' x hh]
  | succ n ih =>
    rw [ih, sum_range_succ, add_assoc, pow_succ', mul_def, lintegral_comp _ _ _ hh,
      ← lintegral_add_left hg]
    simp only [← heq]

/-- Let `h x = g x + ∫⁻ y, h y ∂κ x` for every `x`, with `g` and `h` measurable. If `h ≤ C g` for a
finite constant `C`, then at every state `x` with `h x ≠ ∞` the integrals of `g` against the powers
of `κ` at `x` sum to `h x`. -/
theorem tsum_lintegral_pow_eq (hg : Measurable g) (hh : Measurable h)
    (heq : ∀ x, h x = g x + ∫⁻ y, h y ∂κ x) {C : ℝ≥0∞} (hC : C ≠ ∞) (hle : ∀ x, h x ≤ C * g x)
    {x : α} (hx : h x ≠ ∞) : ∑' t, ∫⁻ y, g y ∂(κ ^ t) x = h x := by
  have hsum : ∑' t, ∫⁻ y, g y ∂(κ ^ t) x ≠ ∞ :=
    ne_top_of_le_ne_top hx <| ENNReal.tsum_le_of_sum_range_le fun n =>
      le_self_add.trans_eq (eq_sum_range_lintegral_pow_add hg hh heq x n).symm
  -- The remainder is at most `C` times a term of a convergent series.
  have hrem : Tendsto (fun n => ∫⁻ y, h y ∂(κ ^ n) x) atTop (𝓝 0) := by
    have h0 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum)
      (Or.inr hC)
    rw [mul_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      fun n => ?_
    exact (lintegral_mono hle).trans_eq (lintegral_const_mul C hg)
  have hser := CompleteLattice.summable (f := fun t => ∫⁻ y, g y ∂(κ ^ t) x)
  have hlim := hser.hasSum.tendsto_sum_nat.add hrem
  rw [add_zero] at hlim
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr fun n => eq_sum_range_lintegral_pow_add hg hh heq x n)

end ProbabilityTheory.Kernel
