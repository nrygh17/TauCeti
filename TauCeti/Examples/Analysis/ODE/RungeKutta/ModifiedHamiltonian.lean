/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Midpoint
public import TauCeti.Analysis.ODE.RungeKutta.ModifiedHamiltonian
public import TauCeti.Geometry.Symplectic.Hamiltonian.Oscillator.Basic
import TauCeti.Analysis.ODE.RungeKutta.Invariants
import TauCeti.Examples.Analysis.ODE.RungeKutta.AlgebraicStability
import TauCeti.Geometry.Symplectic.Hamiltonian.Potential

/-!
# Examples: the modified Hamiltonian

* The implicit midpoint rule has a modified Hamiltonian at every order.
* For the harmonic oscillator `H (q, p) = (q ^ 2 + p ^ 2) / 2` the modified equation of the explicit
  Euler method is `z' = J z + (h / 2) z + ⋯`, where `J (q, p) = (p, -q)`. The field `z / 2` expands
  the area and is not Hamiltonian. So the condition on the coefficients of the method is needed in
  `TauCeti.ButcherTableau.exists_modifiedHamiltonian`.
-/

public section

open scoped ContDiff NNReal

namespace TauCeti.Examples.ButcherTableau

open TauCeti.ButcherTableau

/-- The implicit midpoint rule has a modified Hamiltonian at every order, for a smooth Hamiltonian
with Lipschitz vector field. -/
theorem exists_modifiedHamiltonian_implicitMidpoint {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ω₀ : SymplecticForm V) {H : V → ℝ} {L : ℝ≥0}
    (hH : ContDiff ℝ ∞ H) (hX : LipschitzWith L (ω₀.hamiltonianVectorField H)) (j : ℕ) :
    ∃ H' : V → ℝ, ContDiff ℝ ∞ H' ∧ ω₀.hamiltonianVectorField H' =
      modifiedCoeff ℝ (implicitMidpoint.rkTaylorCoeff (ω₀.hamiltonianVectorField H)) j :=
  exists_modifiedHamiltonian ω₀ ((algStabMatrix_eq_zero_iff _).1 implicitMidpoint_algStabMatrix)
    hH hX j

/-- The step map of the explicit Euler method is affine in the step: `d_1 = f`. -/
theorem rkTaylorCoeff_explicitEuler_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) : explicitEuler.rkTaylorCoeff f 1 = f := by
  ext y
  have h : HasDerivAt (fun h : ℝ ↦ y + h • f y) (f y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (f y)).const_add y
  simp [rkTaylorCoeff_def, h.deriv]

/-- The step map of the explicit Euler method is affine in the step: `d_2 = 0`. -/
theorem rkTaylorCoeff_explicitEuler_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) : explicitEuler.rkTaylorCoeff f 2 = 0 := by
  ext y
  have h : deriv (fun h : ℝ ↦ y + h • f y) = fun _ ↦ f y := funext fun h ↦ by
    simpa using (((hasDerivAt_id h).smul_const (f y)).const_add y).deriv
  simp [rkTaylorCoeff_def, iteratedDeriv_succ, h]

/-- The second coefficient of the modified equation of the explicit Euler method for the harmonic
oscillator is the field `z / 2`. -/
theorem modifiedCoeff_explicitEuler_oscillator (z : ℝ × ℝ) :
    modifiedCoeff ℝ (explicitEuler.rkTaylorCoeff
      ((stdSymplecticForm (V := ℝ)).hamiltonianVectorField fun z ↦ (z.1 ^ 2 + z.2 ^ 2) / 2)) 2 z =
        (2 : ℝ)⁻¹ • z := by
  let J : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hJ : (stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      (fun z ↦ (z.1 ^ 2 + z.2 ^ 2) / 2) = J :=
    funext fun z ↦ by simp [stdSymplecticForm_hamiltonianVectorField_oscillator, J]
  rw [modifiedCoeff_eq_sub_flowCoeff ℝ _ le_rfl fun k h2 hk ↦ by omega,
    rkTaylorCoeff_explicitEuler_one, rkTaylorCoeff_explicitEuler_two, hJ, flowCoeff_def]
  ext <;> simp [lieDeriv_apply, J]

/-- **Non-example: the explicit Euler method.** The second coefficient of its modified equation for
the harmonic oscillator is not a Hamiltonian vector field. -/
theorem not_exists_modifiedHamiltonian_explicitEuler :
    ¬ ∃ H' : ℝ × ℝ → ℝ, ContDiff ℝ ∞ H' ∧
      (stdSymplecticForm (V := ℝ)).hamiltonianVectorField H' =
        modifiedCoeff ℝ (explicitEuler.rkTaylorCoeff
          ((stdSymplecticForm (V := ℝ)).hamiltonianVectorField
            fun z ↦ (z.1 ^ 2 + z.2 ^ 2) / 2)) 2 := by
  let D : ℝ × ℝ →L[ℝ] ℝ × ℝ := (2 : ℝ)⁻¹ • .id ℝ (ℝ × ℝ)
  rw [show modifiedCoeff ℝ (explicitEuler.rkTaylorCoeff
      ((stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        fun z ↦ (z.1 ^ 2 + z.2 ^ 2) / 2)) 2 = D from
    funext fun z ↦ by simp [modifiedCoeff_explicitEuler_oscillator, D]]
  intro h
  have := (stdSymplecticForm.exists_hamiltonianVectorField_eq_iff (n := ⊤) D.contDiff
    (by simp)).1 (by simpa using h) 0 (1, 0) (0, 1)
  rw [D.fderiv, stdSymplecticForm_real_apply, stdSymplecticForm_real_apply] at this
  norm_num [D] at this

end TauCeti.Examples.ButcherTableau
