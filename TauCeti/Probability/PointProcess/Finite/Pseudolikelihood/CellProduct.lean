/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Pseudolikelihood
public import TauCeti.Probability.PointProcess.Finite.Stability
import TauCeti.Analysis.SpecialFunctions.Complex.Log.ProdOneAdd
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.Series
import TauCeti.Probability.PointProcess.Finite.Normalisability

/-!
# The pseudolikelihood as a limit of products over cells

Let `f` be an unnormalized density of a finite point process against the Poisson law of intensity
`μ`. The density of the configuration in a cell `B`, given the configuration outside `B`, is
`f(x) / ∫ f(y ∪ x_{Bᶜ}) dΠ_B(y)`, where `Π_B` is the Poisson law on `B`. For a partition of a set
`A` into small cells the product of these densities, times `e^{-μ(A)}`, is close to the
pseudolikelihood `exp(-∫_A λ*(x, ξ) dμ(ξ)) ∏_{ξ ∈ x ∩ A} λ*(x ∖ {ξ}, ξ)` of the Papangelou
intensity `λ* = papangelou f`. This is the origin of the pseudolikelihood of a point process, as
the analogue of the pseudolikelihood of a lattice field. It contains no normalizing constant.

Two hypotheses on the partitions are needed: the largest measure of a cell tends to `0`, and
eventually no cell contains two points of `x`. The first one makes `μ` free of atoms on `A`, so
this is not a separate hypothesis. The cells need not be refined from one partition to the next.

The proof expands the integral over the configurations in a cell `B` up to one point. With
`I = ∫_B max(1, φ) dμ`, for a stability bound `φ`, the configurations with two or more points
contribute `O(I²)`. The sum of these terms over the cells is at most a constant times the largest
value of `I`, which tends to `0`.

## Main definitions

* `TauCeti.cellConditionalDensity μ f B x`: the conditional density of the configuration in `B`.

## Main statements

* `TauCeti.lintegral_cellConditionalDensity_union`: it is a probability density against the Poisson
  law on `B`.
* `TauCeti.tendsto_prod_cellConditionalDensity`: the limit of the cell products.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman and Hall/CRC, 2004, §9.2.1, (9.12)–(9.13).
* J. L. Jensen and J. Møller, *Pseudolikelihood for exponential family models of spatial point
  processes*, Annals of Applied Probability 1 (1991), 445–461, Theorem 2.2.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, Theorem 5.8, p. 220.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Topology
open scoped ENNReal NNReal TauCeti.FiniteConfiguration
open TauCeti.Probability

namespace TauCeti

variable {S : Type*} [MeasurableSpace S]

section Expansion

variable {μ : Measure S} {B : Set S} {φ : S → ℝ≥0} {h : Finset S → ℝ≥0} {c : ℝ≥0}

private theorem add_add_tsum_add_two (t : ℕ → ℝ≥0∞) :
    t 0 + t 1 + ∑' n, t (n + 2) = ∑' n, t n := by
  rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (f := t) (k := 2), Finset.sum_range_succ,
    Finset.sum_range_one]

/-- The expansion of the Poisson integral of `h` over configurations in `B` up to one point, if
`h y ≤ c ∏_{ξ ∈ y} φ ξ` for `y ⊆ B`. With `I = ∫_B max(1, φ) dμ`, the configurations with at least
two points contribute at most `c I² ∑ₙ Iⁿ / n!`, up to the factor `e^{-μ(B)}`. -/
private theorem exists_lintegral_poissonConfigLaw_eq (hB : NullMeasurableSet B μ)
    (hhm : Measurable h)
    (hc : ∀ y : Finset S, (y : Set S) ⊆ B → h y ≤ c * ∏ ξ ∈ y, φ ξ) :
    ∃ R ≤ c * (∫⁻ ξ in B, (↑(max 1 (φ ξ)) : ℝ≥0∞) ∂μ) ^ 2 *
        ∑' n : ℕ, (∫⁻ ξ in B, (↑(max 1 (φ ξ)) : ℝ≥0∞) ∂μ) ^ n / n.factorial,
      ∫⁻ y, (h y : ℝ≥0∞) ∂poissonConfigLaw μ B =
        ENNReal.expNeg (μ B) * (h ∅ + ∫⁻ ξ in B, h {ξ} ∂μ + R) := by
  set I := ∫⁻ ξ in B, (↑(max 1 (φ ξ)) : ℝ≥0∞) ∂μ
  let t (n : ℕ) : ℝ≥0∞ :=
    (∫⁻ y, (h y : ℝ≥0∞) ∂(Measure.pi fun _ : Fin n ↦ μ.restrict B).map toConfig) / n.factorial
  have ht (n : ℕ) : t n ≤ c * (I ^ n / n.factorial) := by
    rw [← mul_div_assoc]
    exact ENNReal.div_le_div_right (lintegral_map_toConfig_le_of_product_bound hB hc n) _
  refine ⟨∑' n, t (n + 2), ?_, ?_⟩
  · rw [mul_assoc, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n ↦ (ht (n + 2)).trans ?_
    rw [← mul_div_assoc (I ^ 2), ← pow_add, add_comm 2 n]
    gcongr
    omega
  · have h0 : t 0 = h ∅ := by
      simp [t, lintegral_map hhm.coe_nnreal_ennreal (measurable_toConfig 0)]
    have h1 : t 1 = ∫⁻ ξ in B, h {ξ} ∂μ := by
      have hm : Measurable fun ξ : S ↦ (h {ξ} : ℝ≥0∞) := by
        classical
        simpa using measurable_apply_insert hhm.coe_nnreal_ennreal ∅
      have hone (y : Fin 1 → S) : toConfig y = {y 0} := by
        ext a
        simp [eq_comm]
      simp only [t, lintegral_map hhm.coe_nnreal_ennreal (measurable_toConfig 1), hone,
        Nat.factorial_one, Nat.cast_one, div_one]
      exact (measurePreserving_funUnique (μ.restrict B) (Fin 1)).lintegral_comp hm
    rw [← h0, ← h1, add_add_tsum_add_two, lintegral_poissonConfigLaw_eq_tsum,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [t, div_eq_mul_inv]
    ring

end Expansion

variable [DecidableEq S]

/-- The **conditional density of the configuration in a cell** `B` given the configuration outside
`B`, for an unnormalized density `f` against the Poisson law of intensity `μ`:
`f(x) / ∫ f(y ∪ x_{Bᶜ}) dΠ_B(y)`, with `x_{Bᶜ}` the points of `x` outside `B` and `Π_B` the
Poisson law on `B`. -/
def cellConditionalDensity (μ : Measure S) (f : Finset S → ℝ≥0) (B : Set S) (x : Finset S) :
    ℝ≥0∞ :=
  haveI := Classical.decPred (· ∈ B)
  f x / ∫⁻ y, f (y ∪ x.filter (· ∉ B)) ∂poissonConfigLaw μ B

open scoped Classical in
/-- The formula for the conditional density of the configuration in a cell. -/
theorem cellConditionalDensity_def (μ : Measure S) (f : Finset S → ℝ≥0) (B : Set S)
    (x : Finset S) :
    cellConditionalDensity μ f B x =
      f x / ∫⁻ y, f (y ∪ x.filter (· ∉ B)) ∂poissonConfigLaw μ B :=
  (rfl)

open scoped Classical in
/-- The conditional density in a null-measurable cell `B` integrates to one over the
configurations in `B`, if the integral that normalizes it is neither zero nor infinite. -/
theorem lintegral_cellConditionalDensity_union {μ : Measure S} {f : Finset S → ℝ≥0} {B : Set S}
    (hB : NullMeasurableSet B μ) (x : Finset S)
    (h0 : ∫⁻ y, f (y ∪ x.filter (· ∉ B)) ∂poissonConfigLaw μ B ≠ 0)
    (htop : ∫⁻ y, f (y ∪ x.filter (· ∉ B)) ∂poissonConfigLaw μ B ≠ ∞) :
    ∫⁻ y, cellConditionalDensity μ f B (y ∪ x.filter (· ∉ B)) ∂poissonConfigLaw μ B = 1 := by
  rw [← ENNReal.div_self h0 htop]
  simp only [div_eq_mul_inv]
  rw [← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 h0)]
  refine lintegral_congr_ae ((ae_subset_poissonConfigLaw μ hB).mono fun y hy ↦ ?_)
  have hz : (y ∪ x.filter (· ∉ B)).filter (· ∉ B) = x.filter (· ∉ B) := by
    rw [filter_union, filter_filter, filter_false_of_mem fun ξ hξ h ↦ h (hy hξ), empty_union]
    simp only [and_self]
  simp only [cellConditionalDensity_def, hz, div_eq_mul_inv]

variable {μ : Measure S} {A B W : Set S} {φ : S → ℝ≥0} {f : Finset S → ℝ≥0} {x : Finset S}

section Cell

variable {a K m : ℝ≥0}

/-- The integral of the Papangelou intensity over a cell is at most a constant times the integral
of `max(1, φ)`. -/
private theorem setLIntegral_papangelou_le
    (ha : ∀ y : Finset S, (y : Set S) ⊆ W → f y ≤ a * ∏ ξ ∈ y, φ ξ)
    (hK : a * ∏ ξ ∈ x, φ ξ ≤ K) (hm : (f x)⁻¹ ≤ m) (hxW : (x : Set S) ⊆ W)
    (hB : MeasurableSet B) (hBW : B ⊆ W) :
    ∫⁻ ξ in B, ((papangelou f x ξ : ℝ≥0) : ℝ≥0∞) ∂μ ≤
      m * K * ∫⁻ ξ in B, (↑(max 1 (φ ξ)) : ℝ≥0∞) ∂μ := by
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine setLIntegral_mono' hB fun ξ hξ ↦ ?_
  have h : f (insert ξ x) ≤ K * max 1 (φ ξ) := by
    refine (ha _ ?_).trans ?_
    · rw [coe_insert]
      exact Set.insert_subset (hBW hξ) hxW
    by_cases hξx : ξ ∈ x
    · rw [insert_eq_of_mem hξx]
      exact hK.trans (le_mul_of_one_le_right zero_le (le_max_left _ _))
    · rw [prod_insert hξx, mul_left_comm, mul_comm]
      exact mul_le_mul' hK (le_max_right _ _)
  rw [papangelou_def, div_eq_mul_inv]
  exact_mod_cast (mul_le_mul' h hm).trans_eq (by ring)

open scoped Classical in
/-- The expansion of the conditional density in a cell `B`: up to the factors `e^{μ(B)}` and
`f(x) / f(x_{Bᶜ})` it is `(1 + (J + R) / f(x_{Bᶜ}))⁻¹`, with `J` the integral over the
configurations with one point in `B` and `R` the remainder. -/
private theorem exists_expNeg_mul_cellConditionalDensity_eq (hfm : Measurable f)
    (ha : ∀ y : Finset S, (y : Set S) ⊆ W → f y ≤ a * ∏ ξ ∈ y, φ ξ)
    (hK : a * ∏ ξ ∈ x.filter (· ∉ B), φ ξ ≤ K) (hxW : (x : Set S) ⊆ W)
    (hx : f (x.filter (· ∉ B)) ≠ 0) (hB : MeasurableSet B) (hBW : B ⊆ W) (hμB : μ B ≠ ∞) :
    ∃ R ≤ K * (∫⁻ ξ in B, (↑(max 1 (φ ξ)) : ℝ≥0∞) ∂μ) ^ 2 *
        ∑' n : ℕ, (∫⁻ ξ in B, (↑(max 1 (φ ξ)) : ℝ≥0∞) ∂μ) ^ n / n.factorial,
      ∫⁻ ξ in B, (f (insert ξ (x.filter (· ∉ B))) : ℝ≥0∞) ∂μ ≤
          K * ∫⁻ ξ in B, (↑(max 1 (φ ξ)) : ℝ≥0∞) ∂μ ∧
        ENNReal.expNeg (μ B) * cellConditionalDensity μ f B x =
          ((f x / f (x.filter (· ∉ B)) : ℝ≥0) : ℝ≥0∞) *
            (1 + (∫⁻ ξ in B, (f (insert ξ (x.filter (· ∉ B))) : ℝ≥0∞) ∂μ + R) *
              (f (x.filter (· ∉ B)) : ℝ≥0∞)⁻¹)⁻¹ := by
  set z := x.filter (· ∉ B)
  -- The density with the points outside `B` fixed satisfies a product bound on `B`.
  have hbound (y : Finset S) (hy : (y : Set S) ⊆ B) : f (y ∪ z) ≤ K * ∏ ξ ∈ y, φ ξ := by
    have hd : Disjoint y z := disjoint_left.2 fun ξ hξ hξz ↦ (mem_filter.1 hξz).2 (hy hξ)
    refine (ha _ ?_).trans ?_
    · rw [coe_union]
      exact Set.union_subset (hy.trans hBW) ((coe_subset.2 (filter_subset _ _)).trans hxW)
    · rw [prod_union hd, mul_left_comm, mul_comm]
      gcongr
  obtain ⟨R, hR, hexp⟩ := exists_lintegral_poissonConfigLaw_eq hB.nullMeasurableSet
    (measurable_apply_union hfm z) hbound
  simp only [empty_union, ← insert_eq] at hexp
  refine ⟨R, hR, ?_, ?_⟩
  · rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine setLIntegral_mono' hB fun ξ hξ ↦ ?_
    have h := hbound {ξ} (by simpa using hξ)
    rw [prod_singleton, ← insert_eq] at h
    exact_mod_cast h.trans (by gcongr; exact le_max_right _ _)
  · have hz0 : (f z : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hx
    have he : (ENNReal.expNeg (μ B) : ℝ≥0∞) ≠ 0 := by simpa using hμB
    have hD (J : ℝ≥0∞) : (f z : ℝ≥0∞) + J + R = f z * (1 + (J + R) * (f z : ℝ≥0∞)⁻¹) := by
      rw [mul_add, mul_one, mul_left_comm, ENNReal.mul_inv_cancel hz0 ENNReal.coe_ne_top, mul_one,
        add_assoc]
    rw [cellConditionalDensity_def, hexp, hD, ← mul_div_assoc,
      ENNReal.mul_div_mul_left _ _ he ENNReal.coe_ne_top, ENNReal.coe_div hx, div_eq_mul_inv,
      div_eq_mul_inv, ENNReal.mul_inv (.inl hz0) (.inl ENNReal.coe_ne_top), mul_assoc]

end Cell

omit [MeasurableSpace S] [DecidableEq S] in
/-- The arithmetic behind `exists_const_forall_cell`. -/
private theorem add_mul_le_of_le {I T E J R Λ q k m : ℝ≥0∞} {N : ℕ} (hIT : I ≤ T)
    (hJ : J ≤ k * I) (hR : R ≤ k * I ^ 2 * E) (hq : q ≤ m) (hΛ : Λ ≤ m * k * I)
    (h0 : N = 0 → J * q = Λ) :
    (J + R) * q ≤ m * k * (1 + T * E + E) * I ∧
      (J + R) * q ≤ Λ + m * k * (1 + T * E + E) * I * (I + N) ∧
      Λ ≤ (J + R) * q + m * k * (1 + T * E + E) * I * (I + N) := by
  have hβ : (J + R) * q ≤ m * k * (1 + T * E + E) * I := by
    calc _ ≤ (k * I + k * I ^ 2 * E) * m := by gcongr
      _ = m * k * (1 + I * E) * I := by ring
      _ ≤ m * k * (1 + T * E) * I := by gcongr
      _ ≤ _ := mul_le_mul_left (mul_le_mul_right le_self_add _) _
  have hΛ' : Λ ≤ m * k * (1 + T * E + E) * I := by
    refine hΛ.trans (mul_le_mul_left (le_mul_of_one_le_right zero_le ?_) _)
    rw [add_assoc]
    exact le_self_add
  refine ⟨hβ, ?_⟩
  rcases eq_or_ne N 0 with rfl | hN
  · rw [add_mul, h0 rfl, Nat.cast_zero, add_zero]
    refine ⟨add_le_add_right ?_ _, le_add_right le_self_add⟩
    calc _ ≤ k * I ^ 2 * E * m := by gcongr
      _ = m * k * E * I * I := by ring
      _ ≤ _ := by gcongr; exact le_add_self
  · have h1 : (1 : ℝ≥0∞) ≤ I + N := le_add_left (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN)
    exact ⟨(hβ.trans (le_mul_of_one_le_right zero_le h1)).trans le_add_self,
      (hΛ'.trans (le_mul_of_one_le_right zero_le h1)).trans le_add_self⟩

open scoped Classical in
/-- For the cells `B` of a set `A`, the conditional density times `e^{-μ(B)}` is
`f(x) / f(x_{Bᶜ}) (1 + β)⁻¹`, where `β` is of the order of `I = ∫_B max(1, φ) dμ` and differs from
`∫_B λ*(x, ξ) dμ(ξ)` by at most a constant times `I (I + n(x ∩ B))`. -/
private theorem exists_const_forall_cell (hfm : Measurable f) (hher : IsHereditary f)
    (hR : IsRuelleStable W φ f) (hAW : A ⊆ W) (hxW : (x : Set S) ⊆ W) (hx : f x ≠ 0)
    (hT : ∫⁻ ξ in A, (↑(max 1 (φ ξ)) : ℝ≥0∞) ∂μ ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ B ⊆ A, MeasurableSet B → ∃ β : ℝ≥0∞,
      ENNReal.expNeg (μ B) * cellConditionalDensity μ f B x =
          ((f x / f (x.filter (· ∉ B)) : ℝ≥0) : ℝ≥0∞) * (1 + β)⁻¹ ∧
        β ≤ C * ∫⁻ ξ in B, (↑(max 1 (φ ξ)) : ℝ≥0∞) ∂μ ∧
        β ≤ ∫⁻ ξ in B, (papangelou f x ξ : ℝ≥0) ∂μ +
          C * (∫⁻ ξ in B, (↑(max 1 (φ ξ)) : ℝ≥0∞) ∂μ) *
          (∫⁻ ξ in B, (↑(max 1 (φ ξ)) : ℝ≥0∞) ∂μ + (x.filter (· ∈ B)).card) ∧
        ∫⁻ ξ in B, (papangelou f x ξ : ℝ≥0) ∂μ ≤ β +
          C * (∫⁻ ξ in B, (↑(max 1 (φ ξ)) : ℝ≥0∞) ∂μ) *
          (∫⁻ ξ in B, (↑(max 1 (φ ξ)) : ℝ≥0∞) ∂μ + (x.filter (· ∈ B)).card) := by
  obtain ⟨a, ha⟩ := isRuelleStable_def.1 hR
  set T := ∫⁻ ξ in A, (↑(max 1 (φ ξ)) : ℝ≥0∞) ∂μ
  set E : ℝ≥0∞ := ∑' n : ℕ, T ^ n / n.factorial
  have hE : E ≠ ∞ := (ENNReal.tsum_pow_div_factorial_lt_top_iff.2 hT.lt_top).ne
  let K : ℝ≥0 := a * ∑ y ∈ x.powerset, ∏ ξ ∈ y, φ ξ
  let m : ℝ≥0 := ∑ y ∈ x.powerset, (f y)⁻¹
  have hK {y : Finset S} (hy : y ⊆ x) : a * ∏ ξ ∈ y, φ ξ ≤ K :=
    mul_le_mul_right (single_le_sum (f := fun y : Finset S ↦ ∏ ξ ∈ y, φ ξ) (fun _ _ ↦ zero_le)
      (mem_powerset.2 hy)) a
  have hm {y : Finset S} (hy : y ⊆ x) : (f y)⁻¹ ≤ m :=
    single_le_sum (f := fun y : Finset S ↦ (f y)⁻¹) (fun _ _ ↦ zero_le) (mem_powerset.2 hy)
  refine ⟨m * K * (1 + T * E + E), by finiteness, fun B hBA hB ↦ ?_⟩
  have hzx : x.filter (· ∉ B) ⊆ x := filter_subset _ _
  have hz : f (x.filter (· ∉ B)) ≠ 0 := hher.ne_zero hzx hx
  have hμB : μ B ≠ ∞ := by
    refine ne_top_of_le_ne_top hT ((measure_mono hBA).trans ?_)
    rw [← setLIntegral_one]
    exact lintegral_mono fun ξ ↦ ENNReal.one_le_coe_iff.2 (le_max_left _ _)
  obtain ⟨R, hR, hJ, heq⟩ := exists_expNeg_mul_cellConditionalDensity_eq hfm ha (hK hzx) hxW hz hB
    (hBA.trans hAW) hμB
  have hα := setLIntegral_papangelou_le (μ := μ) ha (hK subset_rfl) (hm subset_rfl) hxW hB
    (hBA.trans hAW)
  have hIT : ∫⁻ ξ in B, (↑(max 1 (φ ξ)) : ℝ≥0∞) ∂μ ≤ T := lintegral_mono_set hBA
  refine ⟨_, heq, add_mul_le_of_le hIT hJ (hR.trans ?_) ?_ hα fun h0 ↦ ?_⟩
  · exact mul_le_mul_right (tsum_le_tsum fun n ↦ by gcongr) _
  · rw [← ENNReal.coe_inv hz]
    exact ENNReal.coe_le_coe.2 (hm hzx)
  · -- Without points of `x` in the cell nothing is removed from `x`.
    have hzx' : x.filter (· ∉ B) = x := filter_true_of_mem fun ξ hξ hξB ↦
      notMem_empty ξ (card_eq_zero.1 h0 ▸ mem_filter.2 ⟨hξ, hξB⟩)
    rw [hzx', ← lintegral_mul_const' _ _ (by simpa using hx)]
    refine lintegral_congr fun ξ ↦ ?_
    rw [papangelou_def, ENNReal.coe_div hx, div_eq_mul_inv]

section Limit

variable {α ι : Type*} {l : Filter α} {s : α → Finset ι} {B : α → ι → Set S}

omit [DecidableEq S] in
/-- If the cells of partitions of `A` have `μ`-measures tending uniformly to `0`, so do the
integrals over them of a function with finite integral over `A`. -/
private theorem tendsto_sup_setLIntegral {g : S → ℝ≥0∞} (hg : ∫⁻ ξ in A, g ξ ∂μ ≠ ∞)
    (hBA : ∀ a, ∀ i ∈ s a, B a i ⊆ A)
    (hB0 : Tendsto (fun a ↦ (s a).sup fun i ↦ μ (B a i)) l (𝓝 0)) :
    Tendsto (fun a ↦ (s a).sup fun i ↦ ∫⁻ ξ in B a i, g ξ ∂μ) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := exists_pos_setLIntegral_lt_of_measure_lt hg hε.ne'
  filter_upwards [hB0.eventually_lt_const hδ] with a ha
  refine Finset.sup_le fun i hi ↦ ?_
  have hlt := h (B a i) ((Measure.restrict_apply_le _ _).trans_lt
    ((Finset.le_sup (f := fun i ↦ μ (B a i)) hi).trans_lt ha))
  rw [Measure.restrict_restrict_of_subset (hBA a i hi)] at hlt
  exact hlt.le

omit [MeasurableSpace S] [DecidableEq S] in
open scoped Classical in
/-- The parts of `x` in disjoint sets are disjoint. -/
private theorem pairwiseDisjoint_filter_mem {t : Set ι} {D : ι → Set S}
    (hd : t.PairwiseDisjoint D) : t.PairwiseDisjoint fun i ↦ x.filter (· ∈ D i) :=
  fun _ hi _ hj hij ↦ disjoint_left.2 fun _ hξ hξ' ↦
    Set.disjoint_left.1 (hd hi hj hij) (mem_filter.1 hξ).2 (mem_filter.1 hξ').2

omit [MeasurableSpace S] in
open scoped Classical in
/-- The product over the cells of the ratios `f(x) / f(x_{Bᶜ})` is the product over the points of
`x` in `A` of `λ*(x ∖ {ξ}, ξ)`, if no cell contains two points of `x`. -/
private theorem prod_div_filter_eq {t : Finset ι} {D : ι → Set S}
    (hd : (t : Set ι).PairwiseDisjoint D) (hA : ⋃ i ∈ t, D i = A)
    (h1 : ∀ i ∈ t, ((x : Set S) ∩ D i).Subsingleton) (hx : f x ≠ 0) :
    ∏ i ∈ t, f x / f (x.filter (· ∉ D i)) =
      ∏ ξ ∈ x.filter (· ∈ A), papangelou f (x.erase ξ) ξ := by
  have hU : x.filter (· ∈ A) = t.biUnion fun i ↦ x.filter (· ∈ D i) := by
    ext ξ
    simp only [← hA, mem_filter, Set.mem_iUnion, mem_biUnion, exists_prop]
    tauto
  rw [hU, prod_biUnion (pairwiseDisjoint_filter_mem hd)]
  refine prod_congr rfl fun i hi ↦ ?_
  rcases (x.filter (· ∈ D i)).eq_empty_or_nonempty with h0 | ⟨ξ, hξ⟩
  · have hz : x.filter (· ∉ D i) = x := filter_true_of_mem fun ξ hξ hξB ↦
      notMem_empty ξ (h0 ▸ mem_filter.2 ⟨hξ, hξB⟩)
    rw [h0, prod_empty, hz, div_self hx]
  · obtain ⟨hξx, hξD⟩ := mem_filter.1 hξ
    have huniq {η : S} (hη : η ∈ x) (hηD : η ∈ D i) : η = ξ := h1 i hi ⟨hη, hηD⟩ ⟨hξx, hξD⟩
    have hs : x.filter (· ∈ D i) = {ξ} := eq_singleton_iff_unique_mem.2
      ⟨hξ, fun η hη ↦ huniq (mem_filter.1 hη).1 (mem_filter.1 hη).2⟩
    have hz : x.filter (· ∉ D i) = x.erase ξ := by
      ext η
      simp only [mem_filter, mem_erase]
      exact ⟨fun h ↦ ⟨fun he ↦ h.2 (he ▸ hξD), h.1⟩, fun h ↦ ⟨h.2, fun hD ↦ h.1 (huniq h.2 hD)⟩⟩
    rw [hs, prod_singleton, hz, papangelou_def, insert_erase hξx]

omit [MeasurableSpace S] [DecidableEq S] in
/-- Numbers `β` over the cells that are close to numbers `p` of sum `Λ`, in the sense of
`exists_const_forall_cell`, have sums tending to `Λ` and sums of squares tending to `0`. -/
private theorem tendsto_sum_and_tendsto_sum_sq {β I p : α → ι → ℝ≥0∞} {N : α → ι → ℕ} {n : ℕ}
    {C T Λ : ℝ≥0∞} (hC : C ≠ ∞) (hT : T ≠ ∞) (hΛ : Λ ≠ ∞)
    (hβ : ∀ a, ∀ i ∈ s a, β a i ≤ C * I a i ∧ β a i ≤ p a i + C * I a i * (I a i + N a i) ∧
      p a i ≤ β a i + C * I a i * (I a i + N a i))
    (hI : ∀ a, ∑ i ∈ s a, I a i = T) (hp : ∀ a, ∑ i ∈ s a, p a i = Λ)
    (hN : ∀ a, ∑ i ∈ s a, N a i ≤ n) (hsup : Tendsto (fun a ↦ (s a).sup (I a)) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s a, β a i) l (𝓝 Λ) ∧
      Tendsto (fun a ↦ ∑ i ∈ s a, β a i ^ 2) l (𝓝 0) := by
  have hle {a : α} {i : ι} (hi : i ∈ s a) : I a i ≤ (s a).sup (I a) := Finset.le_sup hi
  -- The sums of the errors and of the squares tend to zero.
  have herr (a : α) : ∑ i ∈ s a, C * I a i * (I a i + N a i) ≤ C * (s a).sup (I a) * (T + n) := by
    calc _ ≤ ∑ i ∈ s a, C * (s a).sup (I a) * (I a i + N a i) :=
          sum_le_sum fun i hi ↦ by gcongr; exact hle hi
      _ = C * (s a).sup (I a) * (T + (∑ i ∈ s a, N a i : ℕ)) := by
          rw [← mul_sum, sum_add_distrib, hI, Nat.cast_sum]
      _ ≤ _ := by gcongr; exact hN a
  have hδ (c d : ℝ≥0∞) (hc : c ≠ ∞) (hd : d ≠ ∞) :
      Tendsto (fun a ↦ c * (s a).sup (I a) * d) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hsup (.inr hc)) (.inr hd)
  constructor
  · have he := hδ C (T + n) hC (by finiteness)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using ENNReal.Tendsto.sub tendsto_const_nhds he (.inl hΛ))
      (by simpa using tendsto_const_nhds.add he) (fun a ↦ tsub_le_iff_right.2 ?_) fun a ↦ ?_
    · calc Λ = ∑ i ∈ s a, p a i := (hp a).symm
        _ ≤ ∑ i ∈ s a, (β a i + C * I a i * (I a i + N a i)) :=
          sum_le_sum fun i hi ↦ (hβ a i hi).2.2
        _ ≤ _ := by rw [sum_add_distrib]; gcongr; exact herr a
    · calc ∑ i ∈ s a, β a i ≤ ∑ i ∈ s a, (p a i + C * I a i * (I a i + N a i)) :=
          sum_le_sum fun i hi ↦ (hβ a i hi).2.1
        _ ≤ _ := by rw [sum_add_distrib, hp]; gcongr; exact herr a
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hδ (C ^ 2) T (by finiteness) hT) (fun _ ↦ zero_le) fun a ↦ ?_
    calc _ ≤ ∑ i ∈ s a, C ^ 2 * (s a).sup (I a) * I a i := sum_le_sum fun i hi ↦ by
          calc _ ≤ (C * I a i) ^ 2 := by gcongr; exact (hβ a i hi).1
            _ = C ^ 2 * I a i * I a i := by ring
            _ ≤ _ := by gcongr; exact hle hi
      _ = _ := by rw [← mul_sum, hI]

omit [MeasurableSpace S] [DecidableEq S] in
/-- The product of the factors `(1 + β)⁻¹` over the cells tends to `e^{-Λ}`, if the numbers `β` are
close to numbers `p` of sum `Λ` in the sense of `exists_const_forall_cell`. -/
private theorem tendsto_prod_one_add_inv {β I p : α → ι → ℝ≥0∞} {N : α → ι → ℕ} {n : ℕ}
    {C T Λ : ℝ≥0∞} (hC : C ≠ ∞) (hT : T ≠ ∞) (hΛ : Λ ≠ ∞)
    (hβ : ∀ a, ∀ i ∈ s a, β a i ≤ C * I a i ∧ β a i ≤ p a i + C * I a i * (I a i + N a i) ∧
      p a i ≤ β a i + C * I a i * (I a i + N a i))
    (hI : ∀ a, ∑ i ∈ s a, I a i = T) (hp : ∀ a, ∑ i ∈ s a, p a i = Λ)
    (hN : ∀ a, ∑ i ∈ s a, N a i ≤ n) (hsup : Tendsto (fun a ↦ (s a).sup (I a)) l (𝓝 0)) :
    Tendsto (fun a ↦ ∏ i ∈ s a, (1 + β a i)⁻¹) l (𝓝 (ENNReal.expNeg Λ)) := by
  obtain ⟨hsum, hsq⟩ := tendsto_sum_and_tendsto_sum_sq hC hT hΛ hβ hI hp hN hsup
  have hfin {a : α} {i : ι} (hi : i ∈ s a) : β a i ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (ne_top_of_le_ne_top hT
      (hI a ▸ single_le_sum (f := I a) (fun _ _ ↦ zero_le) hi))) (hβ a i hi).1
  have hreal := Real.tendsto_prod_one_add_exp (s := s) (b := fun a i ↦ (β a i).toReal)
    (((ENNReal.tendsto_toReal hΛ).comp hsum).congr fun a ↦ ENNReal.toReal_sum fun i hi ↦ hfin hi)
    (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsq).congr fun a ↦ by
      simp only [Function.comp_apply, ENNReal.toReal_sum fun _ hi ↦ ENNReal.pow_ne_top (hfin hi),
        ENNReal.toReal_pow])
  have hinv := (ENNReal.tendsto_ofReal hreal).inv
  rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
    ← ENNReal.coe_expNeg_eq_ofReal hΛ] at hinv
  refine hinv.congr fun a ↦ ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity,
    ENNReal.prod_inv_distrib fun i _ j _ _ ↦ .inr (by finiteness)]
  refine prod_congr rfl fun i hi ↦ ?_
  rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal (hfin hi)]

/-- **The pseudolikelihood is a limit of products of conditional densities over cells.** Let `f`
be measurable, hereditary and Ruelle stable on `W` with bound `φ`, let `A ⊆ W` have finite measure
and `φ` finite integral over `A`, and let `x ⊆ W` be a configuration with `f x ≠ 0`. For
partitions of `A` into finitely many measurable cells `B a i`, `i ∈ s a`, such that the largest
`μ`-measure of a cell tends to `0` and eventually no cell contains two points of `x`, the product
of the conditional densities of the configurations in the cells, times `e^{-μ(A)}`, tends to the
pseudolikelihood of the Papangelou intensity of `f` on `A`. -/
theorem tendsto_prod_cellConditionalDensity (hfm : Measurable f) (hher : IsHereditary f)
    (hR : IsRuelleStable W φ f) (hAW : A ⊆ W) (hμA : μ A ≠ ∞)
    (hφ : ∫⁻ ξ in A, (φ ξ : ℝ≥0∞) ∂μ ≠ ∞) (hxW : (x : Set S) ⊆ W) (hx : f x ≠ 0)
    (hB : ∀ a, ∀ i ∈ s a, MeasurableSet (B a i))
    (hBd : ∀ a, (s a : Set ι).PairwiseDisjoint (B a)) (hBA : ∀ a, ⋃ i ∈ s a, B a i = A)
    (hB0 : Tendsto (fun a ↦ (s a).sup fun i ↦ μ (B a i)) l (𝓝 0))
    (hB1 : ∀ᶠ a in l, ∀ i ∈ s a, ((x : Set S) ∩ B a i).Subsingleton) :
    Tendsto (fun a ↦ ENNReal.expNeg (μ A) * ∏ i ∈ s a, cellConditionalDensity μ f (B a i) x) l
      (𝓝 (pseudolikelihood (papangelou f) μ A x)) := by
  classical
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hsub (a : α) (i : ι) (hi : i ∈ s a) : B a i ⊆ A :=
    hBA a ▸ Set.subset_biUnion_of_mem (u := B a) (mem_coe.2 hi)
  have hT : ∫⁻ ξ in A, (↑(max 1 (φ ξ)) : ℝ≥0∞) ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hμA, hφ⟩) ?_
    rw [← setLIntegral_one, ← lintegral_add_left measurable_const]
    refine lintegral_mono fun ξ ↦ ?_
    simpa only [ENNReal.coe_add, ENNReal.coe_one] using
      ENNReal.coe_le_coe.2 (max_le_add_of_nonneg (zero_le (a := (1 : ℝ≥0))) (zero_le (a := φ ξ)))
  obtain ⟨C, hC, hcell⟩ := exists_const_forall_cell hfm hher hR hAW hxW hx hT
  choose! β hβ using fun a i hi ↦ hcell (B a i) (hsub a i hi) (hB a i hi)
  have hadd (a : α) (g : S → ℝ≥0∞) : ∑ i ∈ s a, ∫⁻ ξ in B a i, g ξ ∂μ = ∫⁻ ξ in A, g ξ ∂μ := by
    rw [← hBA a, lintegral_biUnion_finset (hBd a) (hB a)]
  have hΛ : ∫⁻ ξ in A, ((papangelou f x ξ : ℝ≥0) : ℝ≥0∞) ∂μ ≠ ∞ := by
    obtain ⟨a₀⟩ := l.nonempty_of_neBot
    obtain ⟨c, hc⟩ := isRuelleStable_def.1 hR
    exact ne_top_of_le_ne_top (by finiteness) (setLIntegral_papangelou_le hc le_rfl le_rfl hxW
      (hBA a₀ ▸ (s a₀).measurableSet_biUnion (hB a₀)) hAW)
  have hcard (a : α) : ∑ i ∈ s a, (x.filter (· ∈ B a i)).card ≤ x.card := by
    rw [← card_biUnion (pairwiseDisjoint_filter_mem (hBd a))]
    exact card_le_card (biUnion_subset.2 fun _ _ ↦ filter_subset _ _)
  have hlim := tendsto_prod_one_add_inv hC hT hΛ (fun a i hi ↦ (hβ a i hi).2) (fun a ↦ hadd a _)
    (fun a ↦ hadd a _) hcard (tendsto_sup_setLIntegral hT hsub hB0)
  rw [pseudolikelihood_def]
  refine (ENNReal.Tendsto.mul_const hlim
    (.inr (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.coe_ne_top))).congr' ?_
  filter_upwards [hB1] with a ha
  have hμ : μ A = ∑ i ∈ s a, μ (B a i) := by
    rw [← hBA a, measure_biUnion_finset (hBd a) (hB a)]
  rw [hμ, ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd, ← prod_mul_distrib,
    prod_congr rfl fun i hi ↦ (hβ a i hi).1, prod_mul_distrib, mul_comm]
  congr 1
  rw [← ENNReal.ofNNReal_finsetProd, ← ENNReal.ofNNReal_finsetProd,
    prod_div_filter_eq (hBd a) (hBA a) ha hx]

end Limit

end TauCeti
