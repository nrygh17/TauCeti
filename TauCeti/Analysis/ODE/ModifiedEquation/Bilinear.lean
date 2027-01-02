/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.ODE.ModifiedEquation.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.Combinatorics.Enumerative.Composition
import TauCeti.Combinatorics.Enumerative.Composition.FirstPart

/-!
# Conservation of a bilinear map by the modified equation

Let `Φ_h y = y + h d_1 y + h² d_2 y + ⋯` be a one-step method and let `B` be a continuous bilinear
map, such as a symplectic form. The derivative of `Φ_h` preserves `B` as a formal series in `h` if
`∑_{a + b = m} B (d_a' u) (d_b' v) = 0` for every `m ≥ 1`, with `d_0 y = y`. In that case the
derivatives of the coefficients `f_j` of the modified equation are skew for `B`:
`B (f_j' u) v + B u (f_j' v) = 0`. For a symplectic form this says that the `f_j` are locally
Hamiltonian.

The proof is an induction on `j`. Let `F_k = f_k` for `k < j` and `F_k = 0` for `k ≥ j`. The formal
flow for the time `s` of the field `∑ h^k F_k` has the coefficients
`e_m(s) = ∑_c s^i / i! D_{c₁} ⋯ D_{c_i} id`, over the compositions `c = (c₁, …, c_i)` of `m`. It
preserves `B`, because the derivative in `s` of `∑_{a + b = m} B (e_a' u) (e_b' v)` is a sum of Lie
derivatives of the same expressions of lower order. At the time `s = 1` the coefficient `e_m` is
`d_m` for `m < j` and `d_j - f_j` for `m = j`. So the two identities of order `j`, for `d` and for
`e(1)`, differ by the claim for `f_j`.

## Main results

* `ContDiff.lieDeriv`, `TauCeti.contDiff_lieWord`, `TauCeti.contDiff_modifiedCoeff`: the
  coefficients of the modified equation of a smooth method are smooth.
* `TauCeti.apply_fderiv_modifiedCoeff_add`: if the method preserves `B`, the derivatives of the
  coefficients of the modified equation are skew for `B`.

## References

* E. Hairer, C. Lubich, G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer 2006,
  Theorem IX.3.1, for the symplectic case. The proof there uses the flow of the truncated equation
  in place of its formal series.
-/

public section

open Finset
open scoped ContDiff Nat

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The Lie derivative of a smooth map along a smooth vector field is smooth. -/
theorem ContDiff.lieDeriv {g : E → F} {u : E → E} (hg : ContDiff 𝕜 ∞ g) (hu : ContDiff 𝕜 ∞ u) :
    ContDiff 𝕜 ∞ (TauCeti.lieDeriv 𝕜 g u) := by
  have : TauCeti.lieDeriv 𝕜 g u = fun y ↦ fderiv 𝕜 g y (u y) :=
    funext fun y ↦ TauCeti.lieDeriv_apply 𝕜 g u y
  rw [this]
  exact (hg.fderiv_right (m := ∞) (by simp)).clm_apply hu

namespace TauCeti

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] {d f : ℕ → E → E}

/-- The iterated Lie derivative of a word is smooth if the fields of its letters are. -/
theorem contDiff_lieWord {l : List ℕ} (hf : ∀ k ∈ l, ContDiff 𝕜 ∞ (f k)) :
    ContDiff 𝕜 ∞ (lieWord 𝕜 f l) := by
  induction l with
  | nil =>
    rw [lieWord_nil]
    exact contDiff_const
  | cons k l ih =>
    cases l with
    | nil => simpa using hf k
    | cons k' l =>
      rw [lieWord_cons_cons]
      exact (ih fun i hi ↦ hf i (List.mem_cons_of_mem k hi)).lieDeriv (hf k (by simp))

/-- The coefficient `f_j` of the modified equation is smooth if the coefficients `d_k`,
`1 ≤ k ≤ j`, of the method are. -/
theorem contDiff_modifiedCoeff {j : ℕ} (hd : ∀ k, k ≠ 0 → k ≤ j → ContDiff 𝕜 ∞ (d k)) :
    ContDiff 𝕜 ∞ (modifiedCoeff 𝕜 d j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases eq_or_ne j 0 with rfl | hj
    · rw [modifiedCoeff_zero]
      exact contDiff_const
    rw [modifiedCoeff_eq_sub_sum 𝕜 d hj]
    refine (hd j hj le_rfl).sub ?_
    rw [Finset.sum_fn]
    refine ContDiff.sum fun c hc ↦ contDiff_const.smul (contDiff_lieWord fun k hk ↦ ?_)
    have h1 := c.add_length_le_of_mem_blocks hk
    have h2 := (mem_filter.1 hc).2
    exact ih k (by omega) fun i hi hik ↦ hd i hi (by omega)

/-! ### The formal flow -/

/-- The iterated Lie derivative of the identity along a word. It is `lieWord`, except for the empty
word. -/
private noncomputable def idWord (f : ℕ → E → E) : List ℕ → E → E
  | [] => id
  | k :: l => lieDeriv 𝕜 (idWord f l) (f k)

private theorem idWord_eq_lieWord {l : List ℕ} (hl : l ≠ []) :
    idWord (𝕜 := 𝕜) f l = lieWord 𝕜 f l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons k l ih =>
    cases l with
    | nil =>
      ext y
      simp [idWord, lieDeriv_apply]
    | cons k' l => rw [idWord, ih (by simp), lieWord_cons_cons]

private theorem contDiff_idWord (hf : ∀ k, ContDiff 𝕜 ∞ (f k)) (l : List ℕ) :
    ContDiff 𝕜 ∞ (idWord (𝕜 := 𝕜) f l) := by
  induction l with
  | nil => exact contDiff_id
  | cons k l ih => exact ih.lieDeriv (hf k)

/-- The coefficient of `h ^ m` in the formal flow, for the time `s`, of the field
`∑ h ^ k f k`. -/
private noncomputable def formalFlow (f : ℕ → E → E) (s : 𝕜) (m : ℕ) (y : E) : E :=
  ∑ c : Composition m, (s ^ c.length * (c.length ! : 𝕜)⁻¹) • idWord (𝕜 := 𝕜) f c.blocks y

private theorem contDiff_formalFlow (hf : ∀ k, ContDiff 𝕜 ∞ (f k)) (s : 𝕜) (m : ℕ) :
    ContDiff 𝕜 ∞ (formalFlow f s m) :=
  ContDiff.sum fun c _ ↦ contDiff_const.smul (contDiff_idWord hf c.blocks)

private theorem formalFlow_zero_right (s : 𝕜) : formalFlow f s 0 = id := by
  ext y
  have : Subsingleton (Composition 0) := ⟨fun a b ↦ Composition.ext
    ((a.blocks_eq_nil.2 rfl).trans (b.blocks_eq_nil.2 rfl).symm)⟩
  rw [formalFlow, Fintype.sum_subsingleton _ (Composition.ones 0)]
  simp [idWord]

private theorem formalFlow_zero_left {m : ℕ} (hm : m ≠ 0) : formalFlow f (0 : 𝕜) m = 0 := by
  ext y
  refine sum_eq_zero fun c _ ↦ ?_
  rw [zero_pow (by simpa [Composition.length_eq_zero] using hm), zero_mul, zero_smul]

/-- At the time `1` the coefficients of the formal flow are the sums in the recursion of the
modified equation. -/
private theorem formalFlow_one {m : ℕ} (hm : m ≠ 0) :
    formalFlow f (1 : 𝕜) m =
      f m + ∑ c : Composition m with 2 ≤ c.length,
        ((c.length ! : 𝕜)⁻¹) • lieWord 𝕜 f c.blocks := by
  have hw (c : Composition m) : idWord (𝕜 := 𝕜) f c.blocks = lieWord 𝕜 f c.blocks :=
    idWord_eq_lieWord fun h ↦ hm (by simpa using c.blocks_eq_nil.1 h)
  have hpos : 0 < m := Nat.pos_of_ne_zero hm
  have hfilter : (univ.filter fun c : Composition m ↦ ¬ 2 ≤ c.length) =
      {Composition.single m hpos} := by
    ext c
    have := c.length_pos_of_pos hpos
    rw [mem_filter, mem_singleton, Composition.eq_single_iff_length hpos]
    simp only [mem_univ, true_and]
    omega
  ext y
  simp only [formalFlow, one_pow, one_mul, hw, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  rw [← sum_filter_add_sum_filter_not univ (fun c : Composition m ↦ 2 ≤ c.length), hfilter,
    sum_singleton, add_comm]
  simp

/-- The Jacobian matrix of the formal flow solves the variational equation in the time `s`. -/
private theorem hasDerivAt_fderiv_formalFlow (hf : ∀ k, ContDiff 𝕜 ∞ (f k)) (h0 : f 0 = 0) (s : 𝕜)
    (m : ℕ) (y u : E) :
    HasDerivAt (fun s ↦ fderiv 𝕜 (formalFlow f s m) y u)
      (∑ p ∈ antidiagonal m,
        (fderiv 𝕜 (fun x ↦ fderiv 𝕜 (formalFlow f s p.2) x u) y (f p.1 y) +
          fderiv 𝕜 (formalFlow f s p.2) y (fderiv 𝕜 (f p.1) y u))) s := by
  have hw (l : List ℕ) := contDiff_idWord hf l
  have hdw (l : List ℕ) (y : E) : DifferentiableAt 𝕜 (idWord (𝕜 := 𝕜) f l) y :=
    (hw l).differentiable (by simp) y
  have hdf (k : ℕ) : DifferentiableAt 𝕜 (f k) y := (hf k).differentiable (by simp) y
  have hJ (s : 𝕜) (m : ℕ) (y u : E) : fderiv 𝕜 (formalFlow f s m) y u =
      ∑ c : Composition m, (s ^ c.length * (c.length ! : 𝕜)⁻¹) •
        fderiv 𝕜 (idWord (𝕜 := 𝕜) f c.blocks) y u := by
    have : HasFDerivAt (formalFlow f s m) (∑ c : Composition m,
        (s ^ c.length * (c.length ! : 𝕜)⁻¹) • fderiv 𝕜 (idWord (𝕜 := 𝕜) f c.blocks) y) y :=
      HasFDerivAt.fun_sum fun c _ ↦ (hdw c.blocks y).hasFDerivAt.const_smul _
    rw [this.fderiv]
    simp
  -- The derivative of `D_k w`, by the symmetry of the second derivative of `w`.
  have hword (k : ℕ) (l : List ℕ) : fderiv 𝕜 (idWord (𝕜 := 𝕜) f (k :: l)) y u =
      fderiv 𝕜 (fun x ↦ fderiv 𝕜 (idWord (𝕜 := 𝕜) f l) x u) y (f k y) +
        fderiv 𝕜 (idWord (𝕜 := 𝕜) f l) y (fderiv 𝕜 (f k) y u) := by
    have h2 : DifferentiableAt 𝕜 (fderiv 𝕜 (idWord (𝕜 := 𝕜) f l)) y :=
      ((hw l).fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
    have hsymm := (hw l).contDiffAt.isSymmSndFDerivAt (x := y)
      (by simp)
    have h3 : idWord (𝕜 := 𝕜) f (k :: l) = fun x ↦ fderiv 𝕜 (idWord (𝕜 := 𝕜) f l) x (f k x) :=
      funext fun x ↦ lieDeriv_apply 𝕜 _ _ x
    rw [h3, (h2.hasFDerivAt.clm_apply (hdf k).hasFDerivAt).fderiv,
      (h2.hasFDerivAt.clm_apply (hasFDerivAt_const u y)).fderiv]
    simp [hsymm u (f k y), add_comm]
  have hJ2 (k m : ℕ) : fderiv 𝕜 (fun x ↦ fderiv 𝕜 (formalFlow f s m) x u) y (f k y) =
      ∑ c : Composition m, (s ^ c.length * (c.length ! : 𝕜)⁻¹) •
        fderiv 𝕜 (fun x ↦ fderiv 𝕜 (idWord (𝕜 := 𝕜) f c.blocks) x u) y (f k y) := by
    have h2 (l : List ℕ) : DifferentiableAt 𝕜 (fun x ↦ fderiv 𝕜 (idWord (𝕜 := 𝕜) f l) x u) y :=
      (((hw l).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable
        (by simp) y
    have : HasFDerivAt (fun x ↦ fderiv 𝕜 (formalFlow f s m) x u) (∑ c : Composition m,
        (s ^ c.length * (c.length ! : 𝕜)⁻¹) •
          fderiv 𝕜 (fun x ↦ fderiv 𝕜 (idWord (𝕜 := 𝕜) f c.blocks) x u) y) y := by
      simp only [hJ]
      exact HasFDerivAt.fun_sum fun c _ ↦ (h2 c.blocks).hasFDerivAt.const_smul _
    rw [this.fderiv]
    simp
  have hrhs (p : ℕ × ℕ) : fderiv 𝕜 (fun x ↦ fderiv 𝕜 (formalFlow f s p.2) x u) y (f p.1 y) +
      fderiv 𝕜 (formalFlow f s p.2) y (fderiv 𝕜 (f p.1) y u) =
      ∑ c : Composition p.2, (s ^ c.length * (c.length ! : 𝕜)⁻¹) •
        fderiv 𝕜 (idWord (𝕜 := 𝕜) f (p.1 :: c.blocks)) y u := by
    rw [hJ2, hJ, ← sum_add_distrib]
    exact sum_congr rfl fun c _ ↦ by rw [← smul_add, ← hword]
  rw [sum_congr rfl fun p _ ↦ hrhs p, funext fun s ↦ hJ s m y u]
  have hderiv : HasDerivAt (fun s : 𝕜 ↦ ∑ c : Composition m,
      (s ^ c.length * (c.length ! : 𝕜)⁻¹) • fderiv 𝕜 (idWord (𝕜 := 𝕜) f c.blocks) y u)
      (∑ c : Composition m, (c.length * s ^ (c.length - 1) * (c.length ! : 𝕜)⁻¹) •
        fderiv 𝕜 (idWord (𝕜 := 𝕜) f c.blocks) y u) s :=
    HasDerivAt.fun_sum fun c _ ↦ ((hasDerivAt_pow _ s).mul_const _).smul_const _
  refine hderiv.congr_deriv ?_
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.range_succ_eq_Icc_zero,
    ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le m)]
  have hzero (l : List ℕ) : fderiv 𝕜 (idWord (𝕜 := 𝕜) f (0 :: l)) y u = 0 := by
    have : idWord (𝕜 := 𝕜) f (0 :: l) = 0 := by rw [idWord, h0, lieDeriv_zero_right]
    simp [this]
  simp only [hzero, smul_zero, sum_const_zero, zero_add]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  refine Composition.sum_eq_sum_Icc_sum hm _ (fun k β ↦ (s ^ β.length * (β.length ! : 𝕜)⁻¹) •
    fderiv 𝕜 (idWord (𝕜 := 𝕜) f (k :: β.blocks)) y u) fun α k β h ↦ ?_
  have hlen : α.length = β.length + 1 := by
    rw [← α.blocks_length, h, List.length_cons, β.blocks_length]
  have : ((β.length + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 β.length.succ_ne_zero
  rw [h, hlen, Nat.factorial_succ, Nat.add_sub_cancel]
  congr 1
  push_cast at this ⊢
  field_simp

/-- **The formal flow of skew fields preserves `B`.** -/
private theorem sum_apply_fderiv_formalFlow (B : E →L[𝕜] E →L[𝕜] G) (hf : ∀ k, ContDiff 𝕜 ∞ (f k))
    (h0 : f 0 = 0)
    (hB : ∀ k y u v, B (fderiv 𝕜 (f k) y u) v + B u (fderiv 𝕜 (f k) y v) = 0) {m : ℕ}
    (hm : m ≠ 0) (s : 𝕜) (y u v : E) :
    ∑ p ∈ antidiagonal m, B (fderiv 𝕜 (formalFlow f s p.1) y u)
      (fderiv 𝕜 (formalFlow f s p.2) y v) = 0 := by
  induction m using Nat.strong_induction_on generalizing s y u v with
  | _ m ih =>
    set J : 𝕜 → ℕ → E → E → E := fun s a y u ↦ fderiv 𝕜 (formalFlow f s a) y u
    have hJd (s : 𝕜) (a : ℕ) (u : E) : DifferentiableAt 𝕜 (fun x ↦ J s a x u) y :=
      (((contDiff_formalFlow hf s a).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiff_const).differentiable (by simp) y
    -- The derivative in `s` vanishes.
    have hder (s : 𝕜) : HasDerivAt (fun s ↦ ∑ p ∈ antidiagonal m, B (J s p.1 y u) (J s p.2 y v))
        0 s := by
      have h1 := HasDerivAt.fun_sum (u := antidiagonal m) fun p _ ↦
        (B.hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_fderiv_formalFlow hf h0 s p.1 y u)).clm_apply
            (hasDerivAt_fderiv_formalFlow hf h0 s p.2 y v)
      refine h1.congr_deriv ?_
      -- The contribution of the field `f k` is a Lie derivative of the sum of order `m - k`.
      have hlie (k q : ℕ) (hkq : k + q = m) :
          ∑ p ∈ antidiagonal q,
            (B (fderiv 𝕜 (fun x ↦ J s p.1 x u) y (f k y) + J s p.1 y (fderiv 𝕜 (f k) y u))
                (J s p.2 y v) +
              B (J s p.1 y u) (fderiv 𝕜 (fun x ↦ J s p.2 x v) y (f k y) +
                J s p.2 y (fderiv 𝕜 (f k) y v))) = 0 := by
        have hsplit : ∑ p ∈ antidiagonal q,
            (B (fderiv 𝕜 (fun x ↦ J s p.1 x u) y (f k y) + J s p.1 y (fderiv 𝕜 (f k) y u))
                (J s p.2 y v) +
              B (J s p.1 y u) (fderiv 𝕜 (fun x ↦ J s p.2 x v) y (f k y) +
                J s p.2 y (fderiv 𝕜 (f k) y v))) =
            fderiv 𝕜 (fun x ↦ ∑ p ∈ antidiagonal q, B (J s p.1 x u) (J s p.2 x v)) y (f k y) +
              (∑ p ∈ antidiagonal q, B (J s p.1 y (fderiv 𝕜 (f k) y u)) (J s p.2 y v) +
                ∑ p ∈ antidiagonal q, B (J s p.1 y u) (J s p.2 y (fderiv 𝕜 (f k) y v))) := by
          have h2 : HasFDerivAt (fun x ↦ ∑ p ∈ antidiagonal q, B (J s p.1 x u) (J s p.2 x v)) _ y :=
            HasFDerivAt.fun_sum fun p _ ↦
              (B.hasFDerivAt.comp y (hJd s p.1 u).hasFDerivAt).clm_apply (hJd s p.2 v).hasFDerivAt
          rw [h2.fderiv, _root_.sum_apply, ← sum_add_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun p _ ↦ ?_
          simp only [map_add, _root_.add_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.flip_apply, Function.comp_apply]
          abel
        rw [hsplit]
        rcases eq_or_ne k 0 with rfl | hk
        · simp [h0, J]
        rcases eq_or_ne q 0 with rfl | hq
        · simp [J, formalFlow_zero_right, hB]
        have h3 := ih q (by omega) hq s
        simp only [J, h3, add_zero]
        simp
      have e1 := Nat.sum_antidiagonal_sum_antidiagonal_fst m fun k a b ↦
        B (fderiv 𝕜 (fun x ↦ J s a x u) y (f k y) + J s a y (fderiv 𝕜 (f k) y u)) (J s b y v)
      have hcycle (g : ℕ → ℕ → ℕ → G) :
          ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.2, g q.1 p.1 q.2 =
            ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.2, g p.1 q.1 q.2 := by
        rw [← Nat.sum_antidiagonal_sum_antidiagonal_fst,
          Nat.sum_antidiagonal_sum_antidiagonal_fst_swap, ← Nat.sum_antidiagonal_swap]
        rfl
      have e2 := hcycle fun k a b ↦
        B (J s a y u) (fderiv 𝕜 (fun x ↦ J s b x v) y (f k y) + J s b y (fderiv 𝕜 (f k) y v))
      simp only [J] at e1 e2 hlie
      simp only [map_sum, _root_.sum_apply, Function.comp_apply]
      rw [sum_add_distrib, e1, e2, ← sum_add_distrib]
      refine sum_eq_zero fun p hp ↦ ?_
      rw [← sum_add_distrib]
      exact hlie p.1 p.2 (mem_antidiagonal.1 hp)
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hder s).differentiableAt)
      (fun s ↦ (hder s).deriv) s 0
    refine hconst.trans (sum_eq_zero fun p hp ↦ ?_)
    have hp := mem_antidiagonal.1 hp
    rcases eq_or_ne p.1 0 with h | h
    · simp [J, formalFlow_zero_left (f := f) (𝕜 := 𝕜) (m := p.2) (by omega)]
    · simp [J, formalFlow_zero_left (f := f) (𝕜 := 𝕜) h]

/-- **The modified equation of a method that preserves a bilinear map.** Let the coefficients
`d_j`, `j ≥ 1`, of the method `y + h d_1 y + h² d_2 y + ⋯` be smooth and let `d_0 y = y`. If the
derivative of the method preserves `B` at every order in `h`, that is
`∑_{a + b = m} B (d_a' u) (d_b' v) = 0` for all `m ≠ 0`, then the derivatives of the coefficients
`f_j` of the modified equation are skew for `B`. -/
theorem apply_fderiv_modifiedCoeff_add (B : E →L[𝕜] E →L[𝕜] G) (h0 : d 0 = id)
    (hd : ∀ j, ContDiff 𝕜 ∞ (d j))
    (hB : ∀ m ≠ 0, ∀ y u v,
      ∑ p ∈ antidiagonal m, B (fderiv 𝕜 (d p.1) y u) (fderiv 𝕜 (d p.2) y v) = 0)
    (j : ℕ) (y u v : E) :
    B (fderiv 𝕜 (modifiedCoeff 𝕜 d j) y u) v + B u (fderiv 𝕜 (modifiedCoeff 𝕜 d j) y v) = 0 := by
  induction j using Nat.strong_induction_on generalizing y u v with
  | _ j ih =>
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    -- The field without its coefficients of index `≥ j`.
    set f : ℕ → E → E := fun k ↦ if k < j then modifiedCoeff 𝕜 d k else 0 with hf
    have hfs (k : ℕ) : ContDiff 𝕜 ∞ (f k) := by
      simp only [hf]
      split_ifs
      · exact contDiff_modifiedCoeff fun i _ _ ↦ hd i
      · exact contDiff_const
    have hflow := sum_apply_fderiv_formalFlow B hfs (by simp [hf]) (fun k y u v ↦ by
      by_cases hk : k < j
      · simpa [hf, hk] using ih k hk y u v
      · simp [hf, hk]) hj 1 y u v
    have hwords (m : ℕ) (hm : m ≤ j) : ∑ c : Composition m with 2 ≤ c.length,
          ((c.length ! : 𝕜)⁻¹) • lieWord 𝕜 f c.blocks =
        ∑ c : Composition m with 2 ≤ c.length,
          ((c.length ! : 𝕜)⁻¹) • lieWord 𝕜 (modifiedCoeff 𝕜 d) c.blocks := by
      refine sum_congr rfl fun c hc ↦ congrArg _ (lieWord_congr fun k hk ↦ ?_)
      have h1 := c.add_length_le_of_mem_blocks hk
      have h2 := (mem_filter.1 hc).2
      simp [hf, show k < j by omega]
    have hlt (m : ℕ) (hm : m < j) : formalFlow f (1 : 𝕜) m = d m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [formalFlow_zero_right, h0]
      rw [formalFlow_one hm0, hwords m hm.le]
      simp [hf, hm, modifiedCoeff_eq_sub_sum 𝕜 d hm0]
    have heq : formalFlow f (1 : 𝕜) j = d j - modifiedCoeff 𝕜 d j := by
      rw [formalFlow_one hj, hwords j le_rfl]
      simp [hf, modifiedCoeff_eq_sub_sum 𝕜 d hj]
    have hsub (w : E) : fderiv 𝕜 (formalFlow f (1 : 𝕜) j) y w =
        fderiv 𝕜 (d j) y w - fderiv 𝕜 (modifiedCoeff 𝕜 d j) y w := by
      rw [heq, fderiv_sub ((hd j).differentiable (by simp) y)
        ((contDiff_modifiedCoeff fun i _ _ ↦ hd i).differentiable (by simp) y)]
      rfl
    -- The two sums differ in the terms with `a = j` or `b = j` only.
    have hdiff := sub_eq_zero.2 ((hB j hj y u v).trans hflow.symm)
    rw [← sum_sub_distrib] at hdiff
    rw [sum_eq_add (0, j) (j, 0) (by simp [hj]) (fun p hp h ↦ ?_) (by simp) (by simp)] at hdiff
    · simpa [hsub, h0, hlt 0 (Nat.pos_of_ne_zero hj), add_comm] using hdiff
    · have h1 := mem_antidiagonal.1 hp
      have h2 : p.1 ≠ 0 := fun h0 ↦ h.1 (Prod.ext h0 (by simpa [h0] using h1))
      have h3 : p.2 ≠ 0 := fun h0 ↦ h.2 (Prod.ext (by simpa [h0] using h1) h0)
      rw [hlt p.1 (by omega), hlt p.2 (by omega), sub_self]

end TauCeti
