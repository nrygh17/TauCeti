/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Iterated partial derivatives commute

For a function `f` of two real or complex variables which is `C^(l + m)` at a point, the
derivatives there of order `l` in the first variable and `m` in the second can be taken in either
order (`TauCeti.iteratedDeriv_iteratedDeriv_comm`). The case `l = m = 1` is `deriv_deriv_comm`.
If the second variable is in a normed space, the derivatives of order `l` in the first variable
commute with the Fréchet derivative in the second (`TauCeti.iteratedDeriv_fderiv_comm`).
-/

public section

open Filter
open scoped ContDiff Topology

namespace TauCeti

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {f : 𝕜 × 𝕜 → F}

/-- The case of a first derivative in the second variable. -/
private theorem iteratedDeriv_deriv_comm {l : ℕ} {s t : 𝕜}
    (hf : ContDiffAt 𝕜 (l + 1 : ℕ) f (s, t)) :
    iteratedDeriv l (fun x ↦ deriv (fun y ↦ f (x, y)) t) s =
      deriv (fun y ↦ iteratedDeriv l (fun x ↦ f (x, y)) s) t := by
  induction l generalizing s with
  | zero => simp
  | succ l ih =>
    -- Near `(s, t)` the function is still `C^(l + 1)`, so the induction hypothesis applies there.
    have hev : ∀ᶠ x in 𝓝 s, ContDiffAt 𝕜 (l + 1 : ℕ) f (x, t) :=
      (Continuous.prodMk_left t).continuousAt.eventually
        ((hf.of_le (by exact_mod_cast Nat.le_succ _)).eventually (by simp))
    have h : ContDiffAt 𝕜 (minSmoothness 𝕜 2)
        (fun z : 𝕜 × 𝕜 ↦ iteratedDeriv l (fun x ↦ f (x, z.2)) z.1) (s, t) := by
      simp only [iteratedDeriv_eq_iterate]
      refine hf.contDiffAt_iterate_deriv_fst ?_
      rw [minSmoothness_of_isRCLikeNormedField]
      exact_mod_cast (by omega : 2 + l ≤ l + 1 + 1)
    simp only [iteratedDeriv_succ]
    rw [EventuallyEq.deriv_eq (hev.mono fun x hx ↦ ih hx)]
    exact deriv_deriv_comm h

/-- **Iterated partial derivatives commute.** For a function of two scalar variables which is
`C^(l + m)` at `(s, t)`, the derivatives of order `l` in the first variable and of order `m` in the
second can be taken in either order at `(s, t)`. -/
theorem iteratedDeriv_iteratedDeriv_comm {l m : ℕ} {s t : 𝕜}
    (hf : ContDiffAt 𝕜 (l + m : ℕ) f (s, t)) :
    iteratedDeriv l (fun x ↦ iteratedDeriv m (fun y ↦ f (x, y)) t) s =
      iteratedDeriv m (fun y ↦ iteratedDeriv l (fun x ↦ f (x, y)) s) t := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    -- Near `(s, t)` the function is still `C^(l + 1)`, so the first-order case applies there.
    have hev : ∀ᶠ y in 𝓝 t, ContDiffAt 𝕜 (l + 1 : ℕ) f (s, y) :=
      (Continuous.prodMk_right s).continuousAt.eventually
        ((hf.of_le (by exact_mod_cast (by omega : l + 1 ≤ l + (m + 1)))).eventually (by simp))
    simp only [iteratedDeriv_succ']
    rw [EventuallyEq.iteratedDeriv_eq m (hev.mono fun y hy ↦ (iteratedDeriv_deriv_comm hy).symm)]
    exact ih (hf.contDiffAt_deriv_snd (by exact_mod_cast (by omega : l + m + 1 ≤ l + (m + 1))))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {g : 𝕜 × E → F}

/-- The case of a first derivative in the scalar variable. -/
private theorem deriv_fderiv_comm {s : 𝕜} {x : E} (hg : ContDiffAt 𝕜 2 g (s, x)) :
    deriv (fun t ↦ fderiv 𝕜 (fun y ↦ g (t, y)) x) s =
      fderiv 𝕜 (fun y ↦ deriv (fun t ↦ g (t, y)) s) x := by
  have hd : ∀ᶠ z in 𝓝 (s, x), DifferentiableAt 𝕜 g z :=
    (hg.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt two_ne_zero
  have h2 : HasFDerivAt (fderiv 𝕜 g) (fderiv 𝕜 (fderiv 𝕜 g) (s, x)) (s, x) :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h1 : (fun t ↦ fderiv 𝕜 (fun y ↦ g (t, y)) x) =ᶠ[𝓝 s]
      fun t ↦ fderiv 𝕜 g (t, x) ∘L .inr 𝕜 𝕜 E :=
    ((Continuous.prodMk_left x).continuousAt.eventually hd).mono fun t ht ↦
      (ht.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  have h3 : (fun y ↦ deriv (fun t ↦ g (t, y)) s) =ᶠ[𝓝 x] fun y ↦ fderiv 𝕜 g (s, y) (1, 0) :=
    ((Continuous.prodMk_right s).continuousAt.eventually hd).mono fun y hy ↦ by
      simpa [Function.comp_def] using
        (hy.hasFDerivAt.comp s (hasFDerivAt_prodMk_left s y)).hasDerivAt.deriv
  rw [h1.deriv_eq, h3.fderiv_eq]
  have h4 : HasDerivAt (fun t ↦ fderiv 𝕜 g (t, x)) _ s :=
    (h2.comp s (hasFDerivAt_prodMk_left s x)).hasDerivAt
  have h5 : HasFDerivAt (fun y ↦ fderiv 𝕜 g (s, y) (1, 0)) _ x :=
    (h2.comp x (hasFDerivAt_prodMk_right s x)).clm_apply (hasFDerivAt_const ((1, 0) : 𝕜 × E) x)
  ext v
  rw [(h4.clm_comp (hasDerivAt_const s (ContinuousLinearMap.inr 𝕜 𝕜 E))).deriv, h5.fderiv]
  simpa using (hg.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, v)

/-- **Iterated derivatives in a scalar variable commute with the derivative in the other variable.**
For a function of a scalar variable and a variable in a normed space which is `C^(l + 1)` at
`(s, x)`, the derivative of order `l` in the first variable and the Fréchet derivative in the second
can be taken in either order at `(s, x)`. -/
theorem iteratedDeriv_fderiv_comm {l : ℕ} {s : 𝕜} {x : E}
    (hg : ContDiffAt 𝕜 (l + 1 : ℕ) g (s, x)) :
    iteratedDeriv l (fun t ↦ fderiv 𝕜 (fun y ↦ g (t, y)) x) s =
      fderiv 𝕜 (fun y ↦ iteratedDeriv l (fun t ↦ g (t, y)) s) x := by
  induction l generalizing s with
  | zero => simp
  | succ l ih =>
    have hev : ∀ᶠ t in 𝓝 s, ContDiffAt 𝕜 (l + 1 : ℕ) g (t, x) :=
      (Continuous.prodMk_left x).continuousAt.eventually
        ((hg.of_le (by exact_mod_cast Nat.le_succ _)).eventually (by simp))
    have h : ContDiffAt 𝕜 2
        (fun z : 𝕜 × E ↦ iteratedDeriv l (fun t ↦ g (t, z.2)) z.1) (s, x) := by
      simp only [iteratedDeriv_eq_iterate]
      exact hg.contDiffAt_iterate_deriv_fst (by exact_mod_cast (by omega : 2 + l ≤ l + 1 + 1))
    simp only [iteratedDeriv_succ]
    rw [EventuallyEq.deriv_eq (hev.mono fun t ht ↦ ih ht)]
    exact deriv_fderiv_comm h

end TauCeti
