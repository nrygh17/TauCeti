/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.Analysis.ODE.ModifiedEquation.Basic
public import TauCeti.Analysis.ODE.RungeKutta.TaylorCoeff
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.ODE.ModifiedEquation.Bilinear
import TauCeti.Analysis.ODE.RungeKutta.Symplectic
import TauCeti.Geometry.Symplectic.Hamiltonian.Potential

/-!
# The modified Hamiltonian of a symplectic Runge–Kutta method

Let a Runge–Kutta method with `b i * A i j + b j * A j i = b i * b j` be applied to a Hamiltonian
system with a smooth Hamiltonian `H` and a Lipschitz vector field, on a finite-dimensional
symplectic space. The numerical solution is, as a formal series in the step `h`, the exact solution
of the modified equation `z' = f_1 z + h f_2 z + h² f_3 z + ⋯`. This file proves that every
coefficient `f_j` is the Hamiltonian vector field of a smooth function `H_j`. So the modified
equation is Hamiltonian too, with the **modified Hamiltonian** `H_1 + h H_2 + h² H_3 + ⋯`, which is
the reason for the good energy conservation of symplectic methods in long simulations.

The derivative of the step map preserves the symplectic form for small `h`
(`TauCeti.ButcherTableau.symplecticForm_fderiv_step_eq`), and the coefficients of `h ^ m` in this
identity are the hypothesis of `TauCeti.apply_fderiv_modifiedCoeff_add`. By the integrability
lemma `TauCeti.SymplecticForm.exists_hamiltonianVectorField_eq` the `f_j` are Hamiltonian on the
whole space.

## Main results

* `TauCeti.ButcherTableau.sum_symplecticForm_fderiv_rkTaylorCoeff`: the step map preserves the
  symplectic form at every order `m ≠ 0` in `h`.
* `TauCeti.ButcherTableau.exists_modifiedHamiltonian`: for a smooth Hamiltonian, the
  coefficients of the modified equation are Hamiltonian vector fields.

## References

* E. Hairer, C. Lubich, G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer 2006,
  Theorem IX.3.1.
* G. Benettin and A. Giorgilli, *On the Hamiltonian interpolation of near-to-the-identity
  symplectic mappings with application to symplectic integration algorithms*, J. Statist. Phys. 74
  (1994), 1117–1143.
-/

public section

open Finset
open scoped ContDiff Nat NNReal Topology

namespace TauCeti.ButcherTableau

variable {s : ℕ} {T : ButcherTableau s} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {H : V → ℝ} {L : ℝ≥0}

/-- **A symplectic Runge–Kutta method is symplectic at every order.** If the coefficients satisfy
`b i * A i j + b j * A j i = b i * b j` and the vector field of the smooth Hamiltonian `H` is
Lipschitz, the Taylor coefficients `d_j` of the step map satisfy
`∑_{a + b = m} ω (d_a' u) (d_b' v) = 0` for `m ≠ 0`. -/
theorem sum_symplecticForm_fderiv_rkTaylorCoeff (ω₀ : SymplecticForm V)
    (hT : ∀ i j, T.b i * T.A i j + T.b j * T.A j i = T.b i * T.b j) (hH : ContDiff ℝ ∞ H)
    (hX : LipschitzWith L (ω₀.hamiltonianVectorField H)) {m : ℕ} (hm : m ≠ 0) (y u v : V) :
    ∑ p ∈ antidiagonal m,
      ω₀ (fderiv ℝ (T.rkTaylorCoeff (ω₀.hamiltonianVectorField H) p.1) y u)
        (fderiv ℝ (T.rkTaylorCoeff (ω₀.hamiltonianVectorField H) p.2) y v) = 0 := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  set X := ω₀.hamiltonianVectorField H
  have hXs : ContDiff ℝ ∞ X := ω₀.contDiff_hamiltonianVectorField (by simpa using hH)
  have hα (i : Fin s) : ∑ j, |T.A i j| ≤ ∑ i, ∑ j, |T.A i j| :=
    single_le_sum (f := fun i ↦ ∑ j, |T.A i j|)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ i)
  set B := ω₀.toBilinForm.toContinuousBilinearMap with hB
  -- The derivative of the step map, as a function of the step.
  set M : ℝ → V →L[ℝ] V := fun h ↦ fderiv ℝ (fun x ↦ x + h • T.increment (fun _ ↦ X) 0 x h) y
    with hM
  have hMs : ContDiffAt ℝ ∞ M 0 :=
    (T.contDiffAt_step hα hX hXs (by simp) (h := 0) (by simp) y).fderiv
      (f := fun h x ↦ x + h • T.increment (fun _ ↦ X) 0 x h) contDiffAt_const (by simp)
  have hMw (w : V) : ContDiffAt ℝ ∞ (fun h ↦ M h w) 0 := hMs.clm_apply contDiffAt_const
  have hev : ∀ᶠ h : ℝ in 𝓝 0, |h| * L * (∑ i, ∑ j, |T.A i j|) < 1 :=
    (by fun_prop : Continuous fun h : ℝ ↦ |h| * L * (∑ i, ∑ j, |T.A i j|)).continuousAt
      |>.eventually_lt continuousAt_const (by simp)
  have hconst : (fun h ↦ B (M h u) (M h v)) =ᶠ[𝓝 0] fun _ ↦ B u v :=
    hev.mono fun h hh ↦ by
      simpa [hB, hM] using symplecticForm_fderiv_step_eq (T := T) ω₀ (H := fun _ ↦ H) hT hα
        (fun _ ↦ hH.of_le (by simp)) (fun _ ↦ hX) hh 0 y u v
  -- The coefficient of `h ^ m` in `ω (M h u) (M h v) = ω u v`.
  have hleib := B.iteratedDeriv_of_bilinear (n := m) ((hMw u).of_le (by exact_mod_cast le_top))
    ((hMw v).of_le (by exact_mod_cast le_top))
  rw [hconst.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right hm] at hleib
  have hcoeff (j : ℕ) (w : V) : fderiv ℝ (T.rkTaylorCoeff X j) y w =
      (j ! : ℝ)⁻¹ • iteratedDeriv j (fun h ↦ M h w) 0 := by
    have h0 : ContDiffAt ℝ j M 0 := hMs.of_le (by exact_mod_cast le_top)
    have h1 := (ContinuousLinearMap.apply ℝ V w).iteratedDeriv_comp_left h0 le_rfl
    rw [T.fderiv_rkTaylorCoeff hX hXs]
    simpa [Function.comp_def] using congrArg ((j ! : ℝ)⁻¹ • ·) h1.symm
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hterm : ∀ i ∈ range (m + 1),
      ω₀ (fderiv ℝ (T.rkTaylorCoeff X i) y u) (fderiv ℝ (T.rkTaylorCoeff X (m - i)) y v) =
        (m ! : ℝ)⁻¹ * (m.choose i • B (iteratedDeriv i (fun h ↦ M h u) 0)
          (iteratedDeriv (m - i) (fun h ↦ M h v) 0)) := fun i hi ↦ by
    have hle := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hch := Nat.choose_mul_factorial_mul_factorial hle
    rw [hcoeff, hcoeff]
    have : (m.choose i : ℝ) * i ! * (m - i)! = m ! := by exact_mod_cast hch
    have h1 : (i ! : ℝ) ≠ 0 := by positivity
    have h2 : ((m - i)! : ℝ) ≠ 0 := by positivity
    have h3 : (m ! : ℝ) ≠ 0 := by positivity
    simp only [hB, map_smul, LinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul,
      LinearMap.toContinuousBilinearMap_apply]
    field_simp
    rw [← this]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, ← hleib, mul_zero]

/-- **The modified Hamiltonian** (Benettin and Giorgilli; Hairer, Lubich and Wanner). Let the
coefficients of a Runge–Kutta method satisfy `b i * A i j + b j * A j i = b i * b j`, and let `H` be
a smooth Hamiltonian with Lipschitz vector field on a finite-dimensional symplectic space. Then
every coefficient `f_j` of the modified equation of the method is the Hamiltonian vector field of a
smooth function `H_j`, defined on the whole space. -/
theorem exists_modifiedHamiltonian (ω₀ : SymplecticForm V)
    (hT : ∀ i j, T.b i * T.A i j + T.b j * T.A j i = T.b i * T.b j) (hH : ContDiff ℝ ∞ H)
    (hX : LipschitzWith L (ω₀.hamiltonianVectorField H)) (j : ℕ) :
    ∃ H' : V → ℝ, ContDiff ℝ ∞ H' ∧ ω₀.hamiltonianVectorField H' =
      modifiedCoeff ℝ (T.rkTaylorCoeff (ω₀.hamiltonianVectorField H)) j := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hd (j : ℕ) := T.contDiff_rkTaylorCoeff hX
    (ω₀.contDiff_hamiltonianVectorField (n := ∞) (by simpa using hH)) j
  obtain ⟨H', hH', h⟩ := ω₀.exists_hamiltonianVectorField_eq (n := ⊤)
    (contDiff_modifiedCoeff fun k _ _ ↦ hd k) (by simp) fun x u v ↦ by
      simpa using apply_fderiv_modifiedCoeff_add ω₀.toBilinForm.toContinuousBilinearMap
        (T.rkTaylorCoeff_zero _) hd (fun m hm y u v ↦ by
          simpa using sum_symplecticForm_fderiv_rkTaylorCoeff ω₀ hT hH hX hm y u v) j x u v
  exact ⟨H', by simpa using hH', h⟩

end TauCeti.ButcherTableau
