/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Composition
public import TauCeti.Probability.MarkovChain.Separation
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.CouplingFromThePast.Separation

/-!
# The separation distance from the least state: two walks on three states

The fair walk on `{0, 1, 2}`, which moves up or down by one and stays put at the ends, is monotone
and reversible with respect to the uniform law. It is sent to `0` from every state in two steps
exactly when both steps go down, so `s_0(2) = 1 - (1/4) / (1/3) = 1/4`.

The chain on `{0, 1, 2}` that jumps to `0` or moves up by one, each with probability `1/2`, is
monotone, but it is not reversible with respect to its stationary law `(1/2, 1/4, 1/4)`, and the
formula fails for it: `s_0(1) = 1`, since the state `2` is not reached from `0` in one step, while
`1 - P(G_1 ≡ 0) / π(0) = 0`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 6.4 and Example 22.8.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Function
open scoped ENNReal

namespace TauCeti.Examples.SeparationExtremeState

/-- The law of a fair coin. -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- The kernel of the chain that applies the map `f(·, b)` of a fair coin `b`. -/
noncomputable def coinKernel (f : Fin 3 → Bool → Fin 3) : Kernel (Fin 3) (Fin 3) where
  toFun x := coin.map (f x)
  measurable' := measurable_of_finite _

/-- The walk on `{0, 1, 2}`: up by one for `true`, down by one for `false`, staying put at the
ends. -/
def walk (x : Fin 3) (b : Bool) : Fin 3 := if b then ![1, 2, 2] x else ![0, 0, 1] x

/-- The chain on `{0, 1, 2}` that moves up by one, staying put at `2`, for `true`, and jumps to `0`
for `false`. -/
def jump (x : Fin 3) (b : Bool) : Fin 3 := if b then ![1, 2, 2] x else 0

private theorem coinKernel_apply (f : Fin 3 → Bool → Fin 3) (x : Fin 3) :
    coinKernel f x = (2⁻¹ : ℝ≥0∞) • Measure.dirac (f x true) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (f x false) := by
  change coin.map (f x) = _
  have h : Measurable (f x) := measurable_of_finite _
  rw [coin, Measure.map_add _ _ h, Measure.map_smul, Measure.map_smul, Measure.map_dirac' h,
    Measure.map_dirac' h]
  all_goals exact h.aemeasurable

/-- The walk is reversible with respect to the uniform law. -/
theorem isReversible_walk :
    (coinKernel walk).IsReversible (uniformOn (Set.univ : Set (Fin 3))) := by
  refine Kernel.isReversible_iff_singleton.mpr fun x y => ?_
  have h (z : Fin 3) : uniformOn (Set.univ : Set (Fin 3)) {z} = 3⁻¹ := by
    simp [uniformOn_univ]
  rw [h, h, coinKernel_apply, coinKernel_apply]
  fin_cases x <;> fin_cases y <;> simp [walk]

/-- The separation distance of the walk from the uniform law, started at `0`, is `1/4` at time
`2`. -/
theorem sepDist_walk_two :
    (coinKernel walk).sepDist (uniformOn (Set.univ : Set (Fin 3))) 0 2 = 1 / 4 := by
  have hev : {u : ℕ → Bool | ∀ x, forwardMap walk (fun i => u i) 2 x = ⊥} =
      Set.pi (Finset.range 2) fun _ => {false} := by
    ext u
    simp only [forwardMap_succ, forwardMap_zero, id_eq, Set.mem_ofPred_eq, Set.mem_pi,
      Finset.coe_range, Set.mem_Iio, Set.mem_singleton_iff, Nat.forall_lt_succ_right,
      Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, true_and]
    cases u 0 <;> cases u 1 <;> decide
  have h := sepDist_bot_eq (f := walk) (π := uniformOn (Set.univ : Set (Fin 3)))
    (measurable_of_finite _) (by decide)
    (iIndepFun_eval_infinitePi (fun _ : ℕ => coin))
    (fun i => ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ _⟩)
    (fun _ => rfl) isReversible_walk (fun y => by simp [uniformOn_univ, measureReal_def]) 2
  rw [hev, measureReal_def, Measure.infinitePi_pi _ (by simp)] at h
  refine h.trans ?_
  simp [coin, uniformOn_univ, measureReal_def]
  norm_num

/-- The law `(1/2, 1/4, 1/4)` on `{0, 1, 2}`. -/
noncomputable def jumpLaw : Measure (Fin 3) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (4⁻¹ : ℝ≥0∞) • Measure.dirac 1 +
    (4⁻¹ : ℝ≥0∞) • Measure.dirac 2

/-- The law `(1/2, 1/4, 1/4)` is invariant for the jump chain. -/
theorem invariant_jumpLaw : (coinKernel jump).Invariant jumpLaw := by
  have h4 : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
  have h2 : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
    rw [← h4, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  have h8 : (4⁻¹ : ℝ≥0∞) * 2⁻¹ + 4⁻¹ * 2⁻¹ = 4⁻¹ := by
    rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  refine Measure.ext_of_singleton fun y => ?_
  rw [Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable _)]
  simp only [jumpLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    coinKernel_apply, smul_eq_mul]
  fin_cases y
  · simp [jump, add_assoc, h8, h4, h2]
  · simp [jump, h4]
  · simp [jump, h8]

/-- **Reversibility is needed.** The jump chain is monotone with the positive invariant law
`(1/2, 1/4, 1/4)`, its separation distance from `0` at time `1` is `1`, and the formula for a
reversible chain would give `0`. -/
theorem sepDist_jump_one :
    (coinKernel jump).sepDist jumpLaw 0 1 = 1 ∧
      1 - (Measure.infinitePi fun _ : ℕ => coin).real {u | ∀ x, forwardMap jump u 1 x = ⊥} /
        jumpLaw.real {⊥} = 0 := by
  constructor
  · refine Kernel.sepDist_eq_one_of_measureReal_pow_apply_eq_zero (y := 2) ?_
    simp [coinKernel_apply, jump, measureReal_def]
  · have hev : {u : ℕ → Bool | ∀ x, forwardMap jump u 1 x = ⊥} =
        Set.pi (Finset.range 1) fun _ => {false} := by
      ext u
      simp only [forwardMap_one, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio,
        Set.mem_singleton_iff, Nat.lt_one_iff, forall_eq]
      cases u 0 <;> decide
    rw [hev, measureReal_def, Measure.infinitePi_pi _ (by simp)]
    have hbot : (⊥ : Fin 3) = 0 := by decide
    simp [coin, jumpLaw, measureReal_def, hbot]

end TauCeti.Examples.SeparationExtremeState
