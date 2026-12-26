import DC1.Reduction.Aprime
import DC1.Found.Low

/-!
# Nodes T1–T3 of `DC1/Aprime/PLAN.md`: lowest shift, order of the leading coefficient

Cases (1) and (3) of Theorem A′ (`thm:Aprime`, paper l. 1880–1893).
-/

noncomputable section

namespace DC1.Aprime

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open DC1.Found
open scoped nonZeroDivisors RatFunc

theorem ord0_eq (f : Kt) : ord0 f = (Φ f).order := rfl

theorem Φ_ne_zero {f : Kt} (hf : f ≠ 0) : Φ f ≠ 0 := (map_ne_zero_iff _ Φ_injective).mpr hf

/-- T1: every nonzero coefficient satisfies `ord₀ ℓ_j ≥ s + j`. -/
theorem le_ord0_coeff {L : Rt} {s : ℤ} (h : HasLowestShift L s) {j : ℕ}
    (hj : (coeffs L).coeff j ≠ 0) : s + j ≤ ord0 ((coeffs L).coeff j) := by
  by_contra hlt
  push_neg at hlt
  have := low_vanish h j _ hlt
  rw [coeff0_eq] at this
  exact Φ_ne_zero hj (HahnSeries.coeff_order_eq_zero.mp this)

theorem shiftPoly_natDegree_le (L : Rt) (s : ℤ) : (shiftPoly L s).natDegree ≤ ordR L := by
  unfold shiftPoly
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine natDegree_C_mul_le _ _ |>.trans ?_
  rw [descPochhammer_natDegree]
  exact le_natDegree_of_mem_supp j hj

theorem shiftPoly_coeff_top (L : Rt) (s : ℤ) :
    (shiftPoly L s).coeff (ordR L) = coeff0 (lead L) (s + ordR L) := by
  unfold shiftPoly
  rw [finsetSum_coeff]
  by_cases hL : coeffs L = 0
  · simp [hL, lead, ordR, coeff0_zero]
  rw [Finset.sum_eq_single (ordR L)]
  · have hmon := monic_descPochhammer ℂ (ordR L)
    rw [Monic, leadingCoeff, descPochhammer_natDegree] at hmon
    rw [coeff_C_mul, hmon, mul_one]; rfl
  · intro j hj hjn
    have hle : j ≤ ordR L := le_natDegree_of_mem_supp j hj
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := descPochhammer ℂ j) (by rw [descPochhammer_natDegree]; omega),
      mul_zero]
  · intro h; exact absurd (natDegree_mem_support_of_nonzero hL) h

theorem lead_ne_zero {L : Rt} (hL : L ≠ 0) : lead L ≠ 0 := by
  unfold lead
  exact leadingCoeff_ne_zero.mpr (coeffs_ne_zero' hL)

/-- T2 (case (1)): if the lowest shift is `≥ 0` then `ord₀ ℓ_n ≥ n`. -/
theorem case1 {L : Rt} (hL : L ≠ 0) {s : ℤ} (h : HasLowestShift L s) (hs : 0 ≤ s) :
    (ordR L : ℤ) ≤ ord0 (lead L) := by
  have h2 : s + (ordR L : ℤ) ≤ ord0 (lead L) := le_ord0_coeff h (j := ordR L) (lead_ne_zero hL)
  omega

/-- T3 (case (3)): if `deg f = n` then `t = 0` is regular singular of full degree and
`ord₀ ℓ_n = n - w`. -/
theorem case3 {L : Rt} (hL : L ≠ 0) {w : ℤ} (h : HasLowestShift L (-w))
    (hd : (shiftPoly L (-w)).natDegree = ordR L) :
    RegSingFull L w ∧ ord0 (lead L) = ordR L - w := by
  refine ⟨⟨h, hd⟩, le_antisymm ?_ ?_⟩
  · have htop : (shiftPoly L (-w)).coeff (ordR L) ≠ 0 := by
      rw [← hd]; exact leadingCoeff_ne_zero.mpr h.1
    rw [shiftPoly_coeff_top, coeff0_eq] at htop
    have := HahnSeries.order_le_of_coeff_ne_zero htop
    rw [ord0_eq]; omega
  · have h2 : -w + (ordR L : ℤ) ≤ ord0 (lead L) :=
      le_ord0_coeff h (j := ordR L) (lead_ne_zero hL)
    omega

end DC1.Aprime
