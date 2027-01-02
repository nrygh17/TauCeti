/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Kernel.HamiltonianMonteCarlo.Exact
import TauCeti.Examples.Statistics.Bayes.HamiltonianFlow
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting

/-!
# Examples: exact Hamiltonian Monte Carlo on the line

* For the harmonic oscillator `g q = q` one step of duration `t` from `q` has the law
  `N(q cos t, sin² t)`. For `t = π / 2` this is an exact draw from the target `N(0, 1)`, whatever
  `q` is, and for `t = π` the step moves from `q` to `-q`, so the chain is not ergodic. This is the
  known dependence of the method on the duration.
* Without a force one step from `q` has the law `N(q, t²)`, a random walk.
* The gradient in `TauCeti.invariant_exactHmcKernel` must be the one of the target: the kernel of
  the harmonic oscillator for `t = π / 2` does not leave Lebesgue measure, the target of `U = 0`,
  invariant.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace TauCeti.Examples.HamiltonianMonteCarlo

/-- The image of the standard Gaussian law under `p ↦ m + c * p` is `N(m, c²)`. -/
private theorem map_add_mul_stdGaussian (m c : ℝ) :
    (stdGaussian ℝ).map (fun p ↦ m + c * p) = gaussianReal m (.mk (c ^ 2) (sq_nonneg c)) := by
  rw [← Function.comp_def (m + ·) (c * ·), ← Measure.map_map (by fun_prop) (by fun_prop),
    Probability.map_const_mul_stdGaussian_real, gaussianReal_map_const_add, zero_add]

/-- **The harmonic oscillator.** One step of duration `t` from `q` has the law
`N(q cos t, sin² t)`. -/
theorem exactHmcKernel_harmonicOscillator {K : ℝ≥0}
    (hv : LipschitzWith K (separableHamiltonianField fun q : ℝ ↦ q)) (t q : ℝ) :
    exactHmcKernel (fun q : ℝ ↦ q) hv t q =
      gaussianReal (cos t * q) (.mk (sin t ^ 2) (sq_nonneg _)) := by
  simp only [exactHmcKernel_apply, HamiltonianFlow.globalSolution_harmonicOscillator,
    oscillatorEvolution_apply]
  exact map_add_mul_stdGaussian _ _

/-- After a quarter period the position is an exact draw from `N(0, 1)`. -/
theorem exactHmcKernel_harmonicOscillator_pi_div_two {K : ℝ≥0}
    (hv : LipschitzWith K (separableHamiltonianField fun q : ℝ ↦ q)) :
    exactHmcKernel (fun q : ℝ ↦ q) hv (π / 2) = Kernel.const ℝ (gaussianReal 0 1) := by
  ext1 q
  rw [exactHmcKernel_harmonicOscillator, Kernel.const_apply]
  congr 1
  · simp
  · ext
    simp

/-- After half a period the position is `-q`, whatever the momentum was. -/
theorem exactHmcKernel_harmonicOscillator_pi {K : ℝ≥0}
    (hv : LipschitzWith K (separableHamiltonianField fun q : ℝ ↦ q)) (q : ℝ) :
    exactHmcKernel (fun q : ℝ ↦ q) hv π q = Measure.dirac (-q) := by
  rw [exactHmcKernel_harmonicOscillator, ← gaussianReal_zero_var]
  congr 1
  · simp
  · ext
    simp

/-- **No force.** One step of duration `t` from `q` has the law `N(q, t²)`. -/
theorem exactHmcKernel_free {K : ℝ≥0}
    (hv : LipschitzWith K (separableHamiltonianField fun _ : ℝ ↦ 0)) (t q : ℝ) :
    exactHmcKernel (fun _ : ℝ ↦ 0) hv t q = gaussianReal q (.mk (t ^ 2) (sq_nonneg t)) := by
  simp only [exactHmcKernel_apply, HamiltonianFlow.globalSolution_free]
  exact map_add_mul_stdGaussian _ _

/-- **Non-example: a drift that is not the gradient of the potential.** The kernel of the harmonic
oscillator for a quarter period does not leave the target of `U = 0` invariant. -/
theorem not_invariant_exactHmcKernel_zero {K : ℝ≥0}
    (hv : LipschitzWith K (separableHamiltonianField fun q : ℝ ↦ q)) :
    ¬ (exactHmcKernel (fun q : ℝ ↦ q) hv (π / 2)).Invariant (targetMeasure fun _ : ℝ ↦ 0) := by
  intro h
  have h1 := congrArg (· (Set.Icc (0 : ℝ) 1)) h.def
  have h0 : gaussianReal 0 1 (Set.Icc (0 : ℝ) 1) ≠ 0 := fun h0 ↦ by
    simpa using gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  simp [exactHmcKernel_harmonicOscillator_pi_div_two, targetMeasure_def, ENNReal.top_mul h0] at h1

end TauCeti.Examples.HamiltonianMonteCarlo
