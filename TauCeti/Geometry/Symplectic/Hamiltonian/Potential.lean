/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Locally Hamiltonian vector fields on a symplectic vector space

Let `ω` be a symplectic form on a finite-dimensional real vector space `V`. The derivative of a
Hamiltonian vector field is skew for `ω`: `ω (DX u) v + ω u (DX v) = 0`
(`TauCeti.SymplecticForm.apply_fderiv_hamiltonianVectorField_add`). This file proves the converse:
a `C^n` vector field `X`, `n ≥ 1`, whose derivative is skew for `ω` is the Hamiltonian vector field
of a `C^(n+1)` function on all of `V`. The condition says that the one-form `ω(X, ·)` is closed, and
on a vector space a closed one-form is exact by the Poincaré lemma.

## Main results

* `TauCeti.SymplecticForm.exists_hamiltonianVectorField_eq`: a `C^n` vector field, `n ≠ 0`,
  with skew derivative is Hamiltonian.
* `TauCeti.SymplecticForm.exists_hamiltonianVectorField_eq_iff`: the two statements together.

## References

* E. Hairer, C. Lubich, G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer 2006,
  Lemma VI.2.7 (integrability lemma).
-/

public section

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {X : V → V} {n : ℕ∞}

/-- **The integrability lemma.** A `C^n` vector field, `n ≠ 0`, on a symplectic vector space whose
derivative is skew for the symplectic form is the Hamiltonian vector field of a `C^(n+1)`
function. -/
theorem exists_hamiltonianVectorField_eq (ω : SymplecticForm V) (hX : ContDiff ℝ n X) (hn : n ≠ 0)
    (h : ∀ x u v, ω (fderiv ℝ X x u) v + ω u (fderiv ℝ X x v) = 0) :
    ∃ H : V → ℝ, ContDiff ℝ (n + 1) H ∧ ω.hamiltonianVectorField H = X := by
  set B := ω.toBilinForm.toContinuousBilinearMap with hB
  have hBX : ContDiff ℝ n fun x ↦ B (X x) := B.contDiff.comp hX
  have hd (x : V) : HasFDerivAt (fun x ↦ B (X x)) (B ∘L fderiv ℝ X x) x :=
    B.hasFDerivAt.comp x (hX.differentiable (by exact_mod_cast hn) x).hasFDerivAt
  -- The one-form `ω(X, ·)` is closed.
  obtain ⟨H, hH⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
    (ω := fun x ↦ B (X x)) (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
    fun x _ u v ↦ by
      have h1 := h x u v
      rw [← ω.neg_eq (fderiv ℝ X x v) u, add_neg_eq_zero] at h1
      rw [(hd x).fderiv]
      simpa [hB] using h1
  have hfd : fderiv ℝ H = fun x ↦ B (X x) := funext fun x ↦ (hH x (Set.mem_univ x)).fderiv
  refine ⟨H, contDiff_succ_iff_fderiv.2 ⟨fun x ↦ (hH x (Set.mem_univ x)).differentiableAt,
    fun hω ↦ absurd hω (by simp), hfd ▸ hBX⟩, funext fun x ↦ ?_⟩
  exact ((ω.eq_hamiltonianVectorField_iff H x (X x)).2 fun v ↦ by simp [hfd, hB]).symm

/-- **Hamiltonian vector fields on a symplectic vector space** are exactly the vector fields whose
derivative is skew for the symplectic form. Here `X` is of class `C^n` with `n ≠ 0`, and the
Hamiltonian is of class `C^(n+1)`. -/
theorem exists_hamiltonianVectorField_eq_iff (ω : SymplecticForm V) (hX : ContDiff ℝ n X)
    (hn : n ≠ 0) :
    (∃ H : V → ℝ, ContDiff ℝ (n + 1) H ∧ ω.hamiltonianVectorField H = X) ↔
      ∀ x u v, ω (fderiv ℝ X x u) v + ω u (fderiv ℝ X x v) = 0 := by
  refine ⟨?_, ω.exists_hamiltonianVectorField_eq hX hn⟩
  rintro ⟨H, hH, rfl⟩ x u v
  refine ω.apply_fderiv_hamiltonianVectorField_add (hH.of_le ?_).contDiffAt u v
  rw [← one_add_one_eq_two]
  gcongr
  exact ENat.one_le_iff_ne_zero_withTop.2 (by exact_mod_cast hn)

end TauCeti.SymplecticForm
