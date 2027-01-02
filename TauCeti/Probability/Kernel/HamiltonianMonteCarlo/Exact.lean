/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.OfLipschitz
public import TauCeti.Probability.Kernel.HamiltonianMonteCarlo
public import TauCeti.Statistics.Bayes.HamiltonianFlow
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Statistics.Bayes.Liouville

/-!
# Exact Hamiltonian Monte Carlo

Let `E` be a finite-dimensional real inner product space and `g : E → E` a map for which Hamilton's
equations `q' = p`, `p' = -g q` are Lipschitz, with flow `Φ t`. One step of **exact Hamiltonian
Monte Carlo** of duration `t`, `TauCeti.exactHmcKernel g hv t`, starts at a position `q`, draws a
momentum `p` from the standard Gaussian law and moves to the position of `Φ t (q, p)`. There is no
acceptance step: the flow conserves the energy, so the acceptance probability of
`TauCeti.hmcKernel`, which uses leapfrog steps instead of the flow, would be `1`.

If `g` is the gradient of a potential `U`, the kernel is reversible with respect to the target
`exp (-U)`, which need not be finite. The proof replaces the flow by the flow followed by the
momentum flip. This does not change the kernel, which forgets the momentum, and it gives an
involution that preserves the canonical measure `exp (-H)` on phase space.

## Main definitions

* `TauCeti.exactHmcKernel g hv t`: the exact Hamiltonian Monte Carlo kernel of duration `t`.

## Main results

* `TauCeti.exactHmcKernel_apply`: the law of one step from `q` is the image of the Gaussian law of
  the momentum under `p ↦ (Φ t (q, p)).1`.
* `TauCeti.isReversible_exactHmcKernel`, `TauCeti.invariant_exactHmcKernel`: reversibility and
  invariance of the target.
* `TauCeti.exactHmcKernel_neg`: the flow for the time `-t` gives the same kernel.
* `TauCeti.exactHmcKernel_congr`: the kernel does not depend on the Lipschitz constant.

## References

* N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the Hamiltonian Monte Carlo
  method*, Acta Numerica 27 (2018), Algorithm 5.2 and Theorem 5.1, for the kernel and for the
  invariance of the target.
* S. Duane, A. D. Kennedy, B. J. Pendleton and D. Roweth, *Hybrid Monte Carlo*, Phys. Lett. B 195
  (1987), 216–222.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U : E → ℝ} {g : E → E} {K K' : ℝ≥0}

/-- The **exact Hamiltonian Monte Carlo kernel** of duration `t` for the drift `g`: from `q` it
draws a momentum `p` from the standard Gaussian law and moves to the position at time `t` of the
solution of `q' = p`, `p' = -g q` that starts at `(q, p)` (`TauCeti.exactHmcKernel_apply`). -/
def exactHmcKernel (g : E → E) (hv : LipschitzWith K (separableHamiltonianField g)) (t : ℝ) :
    Kernel E E :=
  (Kernel.deterministic (fun z ↦ ODE.globalSolution (separableHamiltonianField g) hv z t)
    (ODE.measurableEmbedding_globalSolution hv t).measurable).auxiliaryVariable (stdGaussian E)

/-- The exact Hamiltonian Monte Carlo kernel draws the momentum as an auxiliary variable and
follows the flow of Hamilton's equations for the time `t`. -/
theorem exactHmcKernel_def (hv : LipschitzWith K (separableHamiltonianField g)) (t : ℝ) :
    exactHmcKernel g hv t =
      (Kernel.deterministic (fun z ↦ ODE.globalSolution (separableHamiltonianField g) hv z t)
        (ODE.measurableEmbedding_globalSolution hv t).measurable).auxiliaryVariable
          (stdGaussian E) := (rfl)

/-- The exact Hamiltonian Monte Carlo kernel is a Markov kernel. -/
instance isMarkovKernel_exactHmcKernel (hv : LipschitzWith K (separableHamiltonianField g))
    (t : ℝ) : IsMarkovKernel (exactHmcKernel g hv t) := by
  rw [exactHmcKernel_def]
  infer_instance

/-- **The law of one exact Hamiltonian Monte Carlo step** from `q` is the image of the standard
Gaussian law of the momentum `p` under the map from `p` to the position at time `t` of the solution
that starts at `(q, p)`. -/
theorem exactHmcKernel_apply (hv : LipschitzWith K (separableHamiltonianField g)) (t : ℝ) (q : E) :
    exactHmcKernel g hv t q = (stdGaussian E).map
      fun p ↦ (ODE.globalSolution (separableHamiltonianField g) hv (q, p) t).1 := by
  rw [exactHmcKernel_def, Kernel.auxiliaryVariable_deterministic_apply]

/-- The exact Hamiltonian Monte Carlo kernel does not depend on the Lipschitz constant. -/
theorem exactHmcKernel_congr (hv : LipschitzWith K (separableHamiltonianField g))
    (hv' : LipschitzWith K' (separableHamiltonianField g)) (t : ℝ) :
    exactHmcKernel g hv t = exactHmcKernel g hv' t := by
  ext1 q
  simp only [exactHmcKernel_apply, ODE.globalSolution_congr _ hv hv']

/-- For duration `0` the exact Hamiltonian Monte Carlo kernel is the identity. -/
@[simp]
theorem exactHmcKernel_zero (hv : LipschitzWith K (separableHamiltonianField g)) :
    exactHmcKernel g hv 0 = Kernel.id := by
  ext1 q
  simp [exactHmcKernel_apply, Kernel.id_apply]

/-- Following the flow backwards in time gives the same kernel, because the Gaussian law of the
momentum is symmetric. -/
@[simp]
theorem exactHmcKernel_neg (hv : LipschitzWith K (separableHamiltonianField g)) (t : ℝ) :
    exactHmcKernel g hv (-t) = exactHmcKernel g hv t := by
  ext1 q
  have h (p : E) : (ODE.globalSolution (separableHamiltonianField g) hv (q, p) (-t)).1 =
      (ODE.globalSolution (separableHamiltonianField g) hv (q, -p) t).1 := by
    have := globalSolution_separableHamiltonianField_momentumFlip hv (q, p) t
    rw [momentumFlip_apply] at this
    rw [this, momentumFlip_apply]
  have hm : Measurable fun p ↦ (ODE.globalSolution (separableHamiltonianField g) hv (q, p) t).1 :=
    measurable_fst.comp
      ((ODE.measurableEmbedding_globalSolution hv t).measurable.comp measurable_prodMk_left)
  simp only [exactHmcKernel_apply, h]
  conv_rhs => rw [← stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := E)),
    Measure.map_map hm (by fun_prop)]
  rfl

/-- **Reversibility of exact Hamiltonian Monte Carlo.** If `g` is the gradient of `U`, the exact
Hamiltonian Monte Carlo kernel of every duration satisfies detailed balance with respect to the
measure with density `exp (-U)`, which need not be finite. -/
theorem isReversible_exactHmcKernel (hU : ∀ q, HasGradientAt U (g q) q)
    (hv : LipschitzWith K (separableHamiltonianField g)) (t : ℝ) :
    (exactHmcKernel g hv t).IsReversible (targetMeasure U) := by
  have hm := measurePreserving_momentumFlip_comp_globalSolution_withDensity_hamiltonian
    (μ := volume) hU hv t fun x ↦ ENNReal.ofReal (Real.exp (-x))
  -- The momentum flip after the flow does not change the kernel.
  have hK : exactHmcKernel g hv t =
      (Kernel.deterministic _ hm.measurable).auxiliaryVariable (stdGaussian E) := by
    ext1 q
    rw [exactHmcKernel_apply, Kernel.auxiliaryVariable_deterministic_apply]
    simp
  -- A measure-preserving involution satisfies detailed balance.
  have hrev := Kernel.isReversible_deterministicMetropolisHastings_of_measurePreserving
    (p := 1) hm (involutive_momentumFlip_comp_globalSolution hv t) measurable_const (by simp)
  have hone : (fun z : E × E ↦ min 1 ((1 : E × E → ℝ≥0∞)
      (momentumFlip (ODE.globalSolution (separableHamiltonianField g) hv z t)) /
        (1 : E × E → ℝ≥0∞) z)) = 1 := by
    ext
    simp
  rw [hone, Kernel.deterministicMetropolisHastings_one hm.measurable, withDensity_one] at hrev
  rw [hK]
  refine Kernel.IsReversible.auxiliaryVariable ?_
  rw [targetMeasure_prod_stdGaussian
    (continuous_iff_continuousAt.2 fun q ↦ (hU q).continuousAt).measurable]
  exact Kernel.IsReversible.smul hrev _

/-- **Invariance of the target under exact Hamiltonian Monte Carlo.** If `g` is the gradient of `U`,
the exact Hamiltonian Monte Carlo kernel of every duration leaves the measure with density
`exp (-U)` invariant. -/
theorem invariant_exactHmcKernel (hU : ∀ q, HasGradientAt U (g q) q)
    (hv : LipschitzWith K (separableHamiltonianField g)) (t : ℝ) :
    (exactHmcKernel g hv t).Invariant (targetMeasure U) :=
  (isReversible_exactHmcKernel hU hv t).invariant

end TauCeti
