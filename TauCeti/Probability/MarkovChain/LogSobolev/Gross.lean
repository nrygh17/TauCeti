/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.HeatSemigroup
public import TauCeti.Probability.MarkovChain.LogSobolev.Hypercontractivity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.MeasureTheory.Integral.Entropy.Finite.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Gross's theorem for finite reversible chains

Let `κ` be a Markov kernel on a finite state space, reversible for a probability measure `π`, with
heat semigroup `H_t = exp (t (P - 1))` and logarithmic Sobolev constant `α`. Gross's theorem says
that a constant `c` satisfies the logarithmic Sobolev inequality `c Ent_π(f²) ≤ E(f)`, that is
`c ≤ α`, exactly when the semigroup is hypercontractive with rate `c`: `‖H_t f‖_q ≤ ‖f‖₂` for all
`t ≥ 0` and all `q ≥ 2` with `q - 1 ≤ e ^ (4 c t)`.

For `c ≤ α` the bound holds from every exponent `p ≥ 1`: `‖H_t f‖_q ≤ ‖f‖_p` when
`q - 1 ≤ (p - 1) e ^ (4 c t)`. Along `q (s) = 1 + (p - 1) e ^ (4 c s)` the norm `‖H_s f‖_{q s}` of a
positive function has a nonpositive derivative
(`ProbabilityTheory.Kernel.IsReversible.exists_hasDerivAt_lpNorm_ofReal_nonpos`), so it does not
increase. A general `f` satisfies `|H_t f| ≤ H_t (|f| + ε)` for every `ε > 0`, and smaller exponents
give smaller norms. This half needs no positivity of `π` and allows negative `c`.

Conversely, if the semigroup is hypercontractive, the norm `‖H_t f‖_{1 + e ^ (4 c t)}` of a positive
`f` is at most its value `‖f‖₂` at `t = 0`, so its derivative there, `‖f‖₂⁻¹ (c Ent_π(f²) - E(f))`,
is not positive. The constant `α` is `0` by convention when `π` is a point mass, although every `c`
satisfies the inequality then, so the converse assumes that no state has mass `1`. It holds for
every invariant `π`, reversible or not.

## Main results

* `ProbabilityTheory.Kernel.IsReversible.lpNorm_heatSemigroup_mulVec_le`: hypercontractivity from
  `Lᵖ` to `L^q` for `c ≤ α`.
* `ProbabilityTheory.Kernel.Invariant.le_logSobolevConstant_of_lpNorm_heatSemigroup_mulVec_le`:
  the converse, from positive functions and the largest exponent.
* `ProbabilityTheory.Kernel.IsReversible.forall_lpNorm_heatSemigroup_mulVec_le_iff`: Gross's
  theorem.

## References

* L. Gross, *Logarithmic Sobolev inequalities*, American Journal of Mathematics 97 (1975),
  1061–1083.
* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 8,
  Theorem 24 in the form (57), and its proof, for irreducible chains.
* P. Diaconis and L. Saloff-Coste, *Logarithmic Sobolev inequalities for finite Markov chains*,
  Annals of Applied Probability 6 (1996), 695–750.
-/

public section

open MeasureTheory Set
open scoped Matrix ENNReal

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]

/-- Hypercontractivity for positive functions, at the largest exponent. -/
private theorem IsReversible.lpNorm_heatSemigroup_mulVec_le_of_pos (hrev : κ.IsReversible π)
    {c : ℝ} (hc : c ≤ κ.logSobolevConstant π) {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) {f : S → ℝ}
    (hf : ∀ x, 0 < f x) :
    lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal (1 + (p - 1) * Real.exp (4 * c * t))) π ≤
      lpNorm f (ENNReal.ofReal p) π := by
  set q : ℝ → ℝ := fun s ↦ 1 + (p - 1) * Real.exp (4 * c * s) with hq
  set N : ℝ → ℝ := fun s ↦ lpNorm (κ.heatSemigroup s *ᵥ f) (ENNReal.ofReal (q s)) π with hN
  have hderiv (s : ℝ) (hs : 0 ≤ s) : ∃ d ≤ 0, HasDerivAt N d s := by
    have hqd : HasDerivAt q (4 * c * (q s - 1)) s := by
      have h := (((hasDerivAt_id s).const_mul (4 * c)).exp.const_mul (p - 1)).const_add 1
      refine h.congr_deriv ?_
      simp only [hq, id]
      ring
    exact hrev.exists_hasDerivAt_lpNorm_ofReal_nonpos hc
      (hasDerivAt_pi.1 (κ.hasDerivAt_heatSemigroup_mulVec f s)) hqd rfl
      (κ.heatSemigroup_mulVec_pos hs hf)
      (le_add_of_nonneg_right (mul_nonneg (by linarith) (Real.exp_pos _).le))
  have hanti : AntitoneOn N (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun s hs ↦ ?_) (fun s hs ↦ ?_) fun s hs ↦ ?_
    · obtain ⟨d, -, hd⟩ := hderiv s hs
      exact hd.continuousAt.continuousWithinAt
    · obtain ⟨d, -, hd⟩ := hderiv s (interior_subset hs)
      exact hd.differentiableAt.differentiableWithinAt
    · obtain ⟨d, hd0, hd⟩ := hderiv s (interior_subset hs)
      exact hd.deriv.trans_le hd0
  simpa [hN, hq] using hanti self_mem_Ici ht ht

/-- **Hypercontractivity from a logarithmic Sobolev inequality.** Let a Markov kernel on a finite
state space be reversible for a probability measure `π`, and let `c` be at most its logarithmic
Sobolev constant. Then `‖H_t f‖_q ≤ ‖f‖_p` for `t ≥ 0`, `p ≥ 1` and
`q - 1 ≤ (p - 1) e ^ (4 c t)`. -/
theorem IsReversible.lpNorm_heatSemigroup_mulVec_le (hrev : κ.IsReversible π) {c : ℝ}
    (hc : c ≤ κ.logSobolevConstant π) {p q t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t)
    (hq : q - 1 ≤ (p - 1) * Real.exp (4 * c * t)) (f : S → ℝ) :
    lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal q) π ≤ lpNorm f (ENNReal.ofReal p) π := by
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- Compare with the positive function `|f| + ε`.
  have hpos (x : S) : 0 < (|f| + fun _ ↦ ε : S → ℝ) x := add_pos_of_nonneg_of_pos (abs_nonneg _) hε
  have hle (x : S) : ‖(κ.heatSemigroup t *ᵥ f) x‖ ≤ (κ.heatSemigroup t *ᵥ (|f| + fun _ ↦ ε)) x := by
    rw [Matrix.mulVec_add, κ.heatSemigroup_mulVec_const, Pi.add_apply]
    exact (κ.abs_heatSemigroup_mulVec_le ht f x).trans (le_add_of_nonneg_right hε.le)
  calc lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal q) π
      ≤ lpNorm (κ.heatSemigroup t *ᵥ (|f| + fun _ ↦ ε)) (ENNReal.ofReal q) π :=
        lpNorm_mono_real .of_discrete hle
    _ ≤ lpNorm (κ.heatSemigroup t *ᵥ (|f| + fun _ ↦ ε))
          (ENNReal.ofReal (1 + (p - 1) * Real.exp (4 * c * t))) π :=
        lpNorm_le_lpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith)) .of_discrete
    _ ≤ lpNorm (|f| + fun _ ↦ ε) (ENNReal.ofReal p) π :=
        hrev.lpNorm_heatSemigroup_mulVec_le_of_pos hc hp ht hpos
    _ ≤ lpNorm |f| (ENNReal.ofReal p) π + lpNorm (fun _ : S ↦ ε) (ENNReal.ofReal p) π :=
        lpNorm_add_le .of_discrete hp'
    _ = lpNorm f (ENNReal.ofReal p) π + ε := by
        rw [lpNorm_const (one_pos.trans_le hp').ne' (IsProbabilityMeasure.ne_zero π), probReal_univ,
          Real.one_rpow, mul_one, Real.norm_of_nonneg hε.le,
          lpNorm_abs .of_discrete]

/-- **A logarithmic Sobolev inequality from hypercontractivity.** Let a Markov kernel on a finite
state space have an invariant probability measure `π` without a state of mass `1`. If
`‖H_t f‖_q ≤ ‖f‖₂` for `q = 1 + e ^ (4 c t)`, all `t ≥ 0` and all positive `f`, then `c` is at most
the logarithmic Sobolev constant. -/
theorem Invariant.le_logSobolevConstant_of_lpNorm_heatSemigroup_mulVec_le
    (hinv : κ.Invariant π) (hπ : ∀ x, π.real {x} < 1) {c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → ∀ f : S → ℝ, (∀ x, 0 < f x) →
      lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal (1 + Real.exp (4 * c * t))) π ≤
        lpNorm f 2 π) :
    c ≤ κ.logSobolevConstant π := by
  refine κ.le_logSobolevConstant_of_mul_entropy_sq_le_dirichletForm_of_pos π
    (Measure.exists_entropy_sq_ne_zero_of_forall_measureReal_singleton_lt_one π hπ) fun f hf ↦ ?_
  set q : ℝ → ℝ := fun s ↦ 1 + Real.exp (4 * c * s) with hq
  have hq0 : q 0 = 2 := by norm_num [hq]
  have hqd : HasDerivAt q (4 * c) 0 := by
    simpa [hq] using (((hasDerivAt_id (0 : ℝ)).const_mul (4 * c)).exp).const_add 1
  have hd := hinv.hasDerivAt_lpNorm_ofReal_of_eq_two (g := fun s ↦ κ.heatSemigroup s *ᵥ f)
    (hasDerivAt_pi.1 (κ.hasDerivAt_heatSemigroup_mulVec f 0)) hqd
    (κ.heatSemigroup_mulVec_pos le_rfl hf) hq0
  -- The norm is largest at `t = 0`, so its derivative there is not positive.
  have hmax : IsLocalMaxOn (fun s ↦ lpNorm (κ.heatSemigroup s *ᵥ f) (ENNReal.ofReal (q s)) π)
      (Ici 0) 0 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa [hq0] using h s hs f hf
  have hle := hmax.hasDerivWithinAt_Ici_nonpos hd.hasDerivWithinAt
  have hN : 0 < lpNorm f 2 π := by
    refine lpNorm_nonneg.lt_of_ne' fun h0 ↦ ?_
    obtain ⟨x, hx⟩ := ((lpNorm_eq_zero .of_discrete two_ne_zero).1 h0).exists
    exact (hf x).ne' hx
  rw [heatSemigroup_zero, Matrix.one_mulVec] at hle
  have := nonpos_of_mul_nonpos_right hle (inv_pos.2 hN)
  linarith

/-- **Gross's theorem** for a finite reversible chain. Let a Markov kernel on a finite state space
be reversible for a probability measure `π` without a state of mass `1`; irreducibility is not
needed. For every real `c`, the bound `‖H_t f‖_q ≤ ‖f‖₂` holds for all `t ≥ 0`, all `q ≥ 2` with
`q - 1 ≤ e ^ (4 c t)` and all `f` if and only if `c` is at most the logarithmic Sobolev
constant. -/
theorem IsReversible.forall_lpNorm_heatSemigroup_mulVec_le_iff (hrev : κ.IsReversible π)
    (hπ : ∀ x, π.real {x} < 1) {c : ℝ} :
    (∀ t : ℝ, 0 ≤ t → ∀ q : ℝ, 2 ≤ q → q - 1 ≤ Real.exp (4 * c * t) → ∀ f : S → ℝ,
        lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal q) π ≤ lpNorm f 2 π) ↔
      c ≤ κ.logSobolevConstant π := by
  refine ⟨fun h ↦ ?_, fun hc t ht q _ hq f ↦ ?_⟩
  · rcases le_or_gt c 0 with hc | hc
    · exact hc.trans (κ.logSobolevConstant_nonneg π)
    refine hrev.invariant.le_logSobolevConstant_of_lpNorm_heatSemigroup_mulVec_le hπ fun t ht f _ ↦
      h t ht _ ?_ (by linarith) f
    linarith [Real.one_le_exp (by positivity : 0 ≤ 4 * c * t)]
  · simpa using hrev.lpNorm_heatSemigroup_mulVec_le hc one_le_two ht (by linarith) f

/-- Gross's theorem for a reversible chain with a positive stationary law on at least two states. -/
theorem IsReversible.forall_lpNorm_heatSemigroup_mulVec_le_iff_of_pos [Nontrivial S]
    (hrev : κ.IsReversible π) (hpos : ∀ x, 0 < π {x}) {c : ℝ} :
    (∀ t : ℝ, 0 ≤ t → ∀ q : ℝ, 2 ≤ q → q - 1 ≤ Real.exp (4 * c * t) → ∀ f : S → ℝ,
        lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal q) π ≤ lpNorm f 2 π) ↔
      c ≤ κ.logSobolevConstant π := by
  refine hrev.forall_lpNorm_heatSemigroup_mulVec_le_iff fun x ↦ ?_
  obtain ⟨y, hy⟩ := exists_ne x
  have h : π.real {x} + π.real {y} ≤ 1 := by
    rw [← measureReal_union (by simpa using hy.symm) (measurableSet_singleton y)]
    exact measureReal_le_one
  linarith [ENNReal.toReal_pos (hpos y).ne' (measure_ne_top π {y}), measureReal_def π {y}]

end ProbabilityTheory.Kernel
