/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ExponentialIntegrators.EvolutionFamily
public import TauCeti.Analysis.ODE.OneStep.Basic
import TauCeti.Analysis.ODE.Gronwall.Discrete

/-!
# From local to global errors of exponential one-step methods

Let `U` be an evolution family with growth bound `(M, ω)`, `ω ≥ 0`, and let `t_k` be the nodes of a
mesh with steps `h k ≥ 0`. For an exponential one-step method applied to
`x' = A(t) x + b(t) F(t, x)`, the errors `e k` at the nodes satisfy a recursion

`e (k + 1) = U t_(k+1) t_k (e k) + ∫ r in t_k..t_(k+1), b r • U t_(k+1) r (f k r)`,

where `f k` is the deviation of the nonlinearity along the solution from its approximation in the
method. If `‖f k‖ ≤ φ k` on the `k`-th step for an integrable `φ k` with
`∫ φ k ≤ h k (C ‖e k‖ + D)`, where `C, D ≥ 0`, then

`‖e n‖ ≤ exp ((ω + B M C) (t_n - t_0)) (M ‖e 0‖ + B M D (t_n - t_0))`

for a weight `|b| ≤ B`
(`TauCeti.ExponentialIntegrators.IsEvolutionFamily.norm_le_exp_mul_of_eq_apply_add_integral`). The
recursion is first unrolled with the composition law of `U`, so the constant `M` enters as a single
factor, not as a power of the number of steps; the discrete Grönwall inequality is applied after
that.

## References

* M. Hochbruck and A. Ostermann, *Exponential integrators*, Acta Numerica **19** (2010),
  209–286, the proof of Theorem 2.14.
-/

public section

open Set MeasureTheory intervalIntegral

namespace TauCeti.ExponentialIntegrators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : ℝ → ℝ → E →L[ℝ] E}
  {b : ℝ → ℝ} {M ω B C D a : ℝ} {h : ℕ → ℝ} {N : ℕ} {e : ℕ → E} {f : ℕ → ℝ → E} {φ : ℕ → ℝ → ℝ}

/-- The unrolled recursion: the error after `n` steps is at most the propagated initial error plus
the propagated contributions of the steps. -/
private theorem norm_le_add_sum (hU : IsEvolutionFamily U)
    (hgb : HasGrowthBound U M ω) (hω : 0 ≤ ω) (hh : ∀ k < N, 0 ≤ h k)
    (hB : ∀ r ∈ Icc a (meshNode a h N), |b r| ≤ B)
    (he : ∀ k < N, e (k + 1) = U (meshNode a h (k + 1)) (meshNode a h k) (e k) +
      ∫ r in meshNode a h k..meshNode a h (k + 1), b r • U (meshNode a h (k + 1)) r (f k r))
    (hf : ∀ k < N, ∀ r ∈ Icc (meshNode a h k) (meshNode a h (k + 1)), ‖f k r‖ ≤ φ k r)
    (hφ : ∀ k < N, IntervalIntegrable (φ k) volume (meshNode a h k) (meshNode a h (k + 1)))
    (hφle : ∀ k < N, ∫ r in meshNode a h k..meshNode a h (k + 1), φ k r ≤
      h k * (C * ‖e k‖ + D)) {n : ℕ} (hn : n ≤ N) :
    ‖e n‖ ≤ M * Real.exp (ω * (meshNode a h n - a)) * ‖e 0‖ + ∑ k ∈ Finset.range n,
      B * M * Real.exp (ω * (meshNode a h n - meshNode a h k)) * (h k * (C * ‖e k‖ + D)) := by
  have hmono := monotoneOn_meshNode (t₀ := a) hh
  have hmem {k : ℕ} (hk : k ≤ N) : meshNode a h k ∈ Icc a (meshNode a h N) :=
    meshNode_mem_Icc hh le_rfl hk
  rw [hU.eq_apply_add_sum (hmono.mono (Iic_subset_Iic.2 hn)) e, meshNode_zero]
  refine (norm_add_le _ _).trans (add_le_add (hgb.norm_apply_le (hmem hn).1 _)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)))
  have hkn : k < n := Finset.mem_range.1 hk
  have hkN : k < N := hkn.trans_le hn
  have hk1 : meshNode a h k ≤ meshNode a h (k + 1) :=
    hmono (mem_Iic.2 hkN.le) (mem_Iic.2 hkN) k.le_succ
  have hkn' : meshNode a h (k + 1) ≤ meshNode a h n := hmono (mem_Iic.2 hkN) (mem_Iic.2 hn) hkn
  rw [he k hkN, add_sub_cancel_left]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB _ (hmem hkN.le))
  exact (hU.norm_apply_integral_smul_apply_le hgb hω hk1 hkn'
    (fun r hr ↦ hB r (Icc_subset_Icc (hmem hkN.le).1 (hmem hkN).2 hr)) (hf k hkN)
    (hφ k hkN)).trans (mul_le_mul_of_nonneg_left (hφle k hkN)
      (mul_nonneg (mul_nonneg hB0 hgb.nonneg) (Real.exp_pos _).le))

/-- **From local to global errors.** Let `U` be an evolution family with growth bound `(M, ω)`,
`ω ≥ 0`, let `t_k` be the nodes of a mesh with first node `a` and `N` steps `h k ≥ 0`, and let
`|b| ≤ B` on `[a, t_N]`. Let `e (k + 1) = U t_(k+1) t_k (e k) + ∫ b r • U t_(k+1) r (f k r)` for
`k < N`, the integral being over the `k`-th step, where `‖f k‖ ≤ φ k` on that step and
`∫ φ k ≤ h k (C ‖e k‖ + D)`. Then, for `n ≤ N`,
`‖e n‖ ≤ exp ((ω + B M C) (t_n - a)) (M ‖e 0‖ + B M D (t_n - a))`. -/
theorem IsEvolutionFamily.norm_le_exp_mul_of_eq_apply_add_integral
    (hU : IsEvolutionFamily U) (hgb : HasGrowthBound U M ω) (hω : 0 ≤ ω) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hh : ∀ k < N, 0 ≤ h k) (hB : ∀ r ∈ Icc a (meshNode a h N), |b r| ≤ B)
    (he : ∀ k < N, e (k + 1) = U (meshNode a h (k + 1)) (meshNode a h k) (e k) +
      ∫ r in meshNode a h k..meshNode a h (k + 1), b r • U (meshNode a h (k + 1)) r (f k r))
    (hf : ∀ k < N, ∀ r ∈ Icc (meshNode a h k) (meshNode a h (k + 1)), ‖f k r‖ ≤ φ k r)
    (hφ : ∀ k < N, IntervalIntegrable (φ k) volume (meshNode a h k) (meshNode a h (k + 1)))
    (hφle : ∀ k < N, ∫ r in meshNode a h k..meshNode a h (k + 1), φ k r ≤
      h k * (C * ‖e k‖ + D)) {n : ℕ} (hn : n ≤ N) :
    ‖e n‖ ≤ Real.exp ((ω + B * M * C) * (meshNode a h n - a)) *
      (M * ‖e 0‖ + B * M * D * (meshNode a h n - a)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB a ⟨le_rfl, self_le_meshNode hh le_rfl⟩)
  have hM := hgb.nonneg
  have hhn : ∀ k < n, 0 ≤ h k := fun k hk ↦ hh k (hk.trans_le hn)
  -- Discrete Grönwall for the weighted errors `exp (-ω (t_k - a)) ‖e k‖`.
  have hgron := le_mul_exp_of_le_add_mul_sum
    (η := fun k ↦ Real.exp (-(ω * (meshNode a h k - a))) * ‖e k‖) (h := h) (K := B * M * C)
    (C := M * ‖e 0‖ + B * M * D * ∑ j ∈ Finset.range n, h j) (n := n)
    (by have := Finset.sum_nonneg fun j hj ↦ hhn j (Finset.mem_range.1 hj); positivity)
    (by positivity) hhn fun k hk ↦ by
      refine (mul_le_mul_of_nonneg_left (norm_le_add_sum hU hgb hω hh hB he hf hφ hφle
        (hk.trans hn)) (Real.exp_pos _).le).trans ?_
      have hsum : ∑ j ∈ Finset.range k, h j ≤ ∑ j ∈ Finset.range n, h j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hk)
          fun j hj _ ↦ hhn j (Finset.mem_range.1 hj)
      refine le_trans ?_ (add_le_add_left (add_le_add_right
        (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ B * M * D)) _) _)
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, add_assoc,
        ← Finset.sum_add_distrib]
      gcongr ?_ + ∑ j ∈ Finset.range k, ?_ with j hj
      · exact le_of_eq (by rw [Real.exp_neg]; field_simp)
      have hj' : j < n := (Finset.mem_range.1 hj).trans_le hk
      -- Move the weight `exp (-ω (t_k - a))` onto the `j`-th node.
      have hexp : Real.exp (-(ω * (meshNode a h k - a))) *
          Real.exp (ω * (meshNode a h k - meshNode a h j)) =
            Real.exp (-(ω * (meshNode a h j - a))) := by
        rw [← Real.exp_add]
        ring_nf
      have hexp1 : Real.exp (-(ω * (meshNode a h j - a))) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hω
          (sub_nonneg.2 (self_le_meshNode hh (hj'.le.trans hn)))))
      have h1 := mul_le_mul_of_nonneg_left hexp1
        (mul_nonneg (by positivity : 0 ≤ B * M * D) (hhn j hj'))
      calc _ = Real.exp (-(ω * (meshNode a h j - a))) * (B * M * (h j * (C * ‖e j‖ + D))) := by
            rw [← hexp]
            ring
        _ ≤ _ := by linarith
  -- Undo the weight.
  rw [← meshNode_sub_self a h n, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hgron
  refine hgron.trans_eq ?_
  rw [add_mul ω, Real.exp_add]
  ring

end TauCeti.ExponentialIntegrators
