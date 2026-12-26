import DC1.Found.API

/-!
# Ultrametric inequality for `v_{ρ,σ}` and the bound `v(P) + v(Q) ≥ 0`

`v_{ρ,σ}` is a degree-type valuation: `v(x + y) ≤ max (v x) (v y)`. On `ℂ(t)[∂]` this follows
from `deg (f + g) ≤ max (deg f) (deg g)` at `t = ∞`; on `𝒟` from a common left denominator
(obtained from `exists_rep`). Consequently, for `P Q` with `PQ - QP = 1`,
`0 = v(1) ≤ max (v(PQ)) (v(QP)) = v(P) + v(Q)`.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open scoped nonZeroDivisors

/-- The weight of the `j`-th coefficient. -/
private def wt (ρ σ : ℕ) (L : Rt) (j : ℕ) : ℤ :=
  (ρ : ℤ) * intDeg ((coeffs L).coeff j) + (σ : ℤ) * j

theorem coeffs_add (L L' : Rt) : coeffs (L + L') = coeffs L + coeffs L' := by
  unfold coeffs; exact map_add _ _ _

theorem coeffs_ne_zero {L : Rt} (hL : L ≠ 0) : coeffs L ≠ 0 := by
  intro h; apply hL
  have : (normalFormAddEquiv oreD).symm L = (normalFormAddEquiv oreD).symm 0 := by
    rw [map_zero]; exact h
  exact (normalFormAddEquiv oreD).symm.injective this

theorem le_vR {ρ σ : ℕ} {L : Rt} {j : ℕ} (hj : j ∈ (coeffs L).support) :
    (ρ : ℤ) * intDeg ((coeffs L).coeff j) + (σ : ℤ) * j ≤ vR ρ σ L := by
  unfold vR
  have h := Finset.le_sup (f := fun j =>
    (((ρ : ℤ) * intDeg ((coeffs L).coeff j) + (σ : ℤ) * j : ℤ) : WithBot ℤ)) hj
  revert h
  generalize ((coeffs L).support.sup fun j =>
    (((ρ : ℤ) * intDeg ((coeffs L).coeff j) + (σ : ℤ) * j : ℤ) : WithBot ℤ)) = s
  intro h
  cases s with
  | bot => exact absurd h (WithBot.not_coe_le_bot _)
  | coe b => exact WithBot.coe_le_coe.mp h

theorem vR_le {ρ σ : ℕ} {L : Rt} (hL : L ≠ 0) {K : ℤ}
    (h : ∀ j ∈ (coeffs L).support, (ρ : ℤ) * intDeg ((coeffs L).coeff j) + (σ : ℤ) * j ≤ K) :
    vR ρ σ L ≤ K := by
  unfold vR
  have hne : (coeffs L).support.Nonempty :=
    Polynomial.support_nonempty.mpr (coeffs_ne_zero hL)
  have h1 := Finset.sup_le (f := fun j =>
    (((ρ : ℤ) * intDeg ((coeffs L).coeff j) + (σ : ℤ) * j : ℤ) : WithBot ℤ))
    (a := (K : WithBot ℤ)) (fun j hj => WithBot.coe_le_coe.mpr (h j hj))
  obtain ⟨j0, hj0⟩ := hne
  have h2 := Finset.le_sup (f := fun j =>
    (((ρ : ℤ) * intDeg ((coeffs L).coeff j) + (σ : ℤ) * j : ℤ) : WithBot ℤ)) hj0
  revert h1 h2
  generalize ((coeffs L).support.sup fun j =>
    (((ρ : ℤ) * intDeg ((coeffs L).coeff j) + (σ : ℤ) * j : ℤ) : WithBot ℤ)) = s
  intro h1 h2
  cases s with
  | bot => exact absurd h2 (WithBot.not_coe_le_bot _)
  | coe b => exact WithBot.coe_le_coe.mp h1

theorem intDeg_add_le {f g : Kt} (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    intDeg (f + g) ≤ max (intDeg f) (intDeg g) := by
  unfold intDeg
  rw [map_add]
  refine RatFunc.intDegree_add_le ?_ ?_
  · intro h; exact hg (toRat.injective (by rw [h, map_zero]))
  · intro h; rw [← map_add] at h; exact hfg (toRat.injective (by rw [h, map_zero]))

/-- Ultrametric inequality for `v_{ρ,σ}` on `ℂ(t)[∂]`. -/
theorem vR_add_le (ρ σ : ℕ) {L L' : Rt} (hLL : L + L' ≠ 0) :
    vR ρ σ (L + L') ≤ max (vR ρ σ L) (vR ρ σ L') := by
  apply vR_le hLL
  intro j hj
  rw [coeffs_add, Polynomial.coeff_add]
  rw [coeffs_add, Polynomial.mem_support_iff, Polynomial.coeff_add] at hj
  by_cases ha : (coeffs L).coeff j = 0
  · rw [ha, zero_add] at hj ⊢
    exact (le_vR (Polynomial.mem_support_iff.mpr hj)).trans (le_max_right _ _)
  by_cases hb : (coeffs L').coeff j = 0
  · rw [hb, add_zero] at hj ⊢
    exact (le_vR (Polynomial.mem_support_iff.mpr hj)).trans (le_max_left _ _)
  have h1 := le_vR (ρ := ρ) (σ := σ) (Polynomial.mem_support_iff.mpr ha)
  have h2 := le_vR (ρ := ρ) (σ := σ) (Polynomial.mem_support_iff.mpr hb)
  have hd := intDeg_add_le hb hj
  have hρ : (0 : ℤ) ≤ ρ := Int.natCast_nonneg ρ
  rcases le_total (intDeg ((coeffs L).coeff j)) (intDeg ((coeffs L').coeff j)) with h | h
  · rw [max_eq_right h] at hd
    have := mul_le_mul_of_nonneg_left hd hρ
    exact le_max_of_le_right (by linarith)
  · rw [max_eq_left h] at hd
    have := mul_le_mul_of_nonneg_left hd hρ
    exact le_max_of_le_left (by linarith)

theorem coeffs_neg (L : Rt) : coeffs (-L) = -coeffs L := by
  unfold coeffs; exact map_neg _ _

theorem intDeg_neg (f : Kt) : intDeg (-f) = intDeg f := by
  unfold intDeg; rw [map_neg]; exact RatFunc.intDegree_neg _

theorem vR_neg (ρ σ : ℕ) (L : Rt) : vR ρ σ (-L) = vR ρ σ L := by
  unfold vR; rw [coeffs_neg, Polynomial.support_neg]
  simp only [Polynomial.coeff_neg, intDeg_neg]

theorem ιR_ne_zero {L : Rt} (hL : L ≠ 0) : ιR L ≠ 0 := by
  intro h; apply hL; apply ιR_injective; rw [h, map_zero]

/-- Common left denominator for two elements of `𝒟`. -/
theorem exists_common_rep (x y : 𝒟) :
    ∃ L L' D : Rt, IsRep x L D ∧ IsRep y L' D := by
  obtain ⟨L, M, hM, hx⟩ := exists_rep x
  obtain ⟨L', M', hM', hy⟩ := exists_rep y
  obtain ⟨U', U, hU, h⟩ := exists_rep (ιR M * (ιR M')⁻¹)
  have hUM : ιR U * ιR M = ιR U' * ιR M' := by
    have := congrArg (fun z => ιR U * z * ιR M') h
    rw [mul_assoc, inv_mul_cancel_right₀ (ιR_ne_zero hM')] at this
    rw [this, ← mul_assoc, mul_inv_cancel₀ (ιR_ne_zero hU), one_mul]
  have hD : ιR (U * M) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero (ιR_ne_zero hU) (ιR_ne_zero hM)
  have hU' : ιR U' ≠ 0 := by
    intro h0; apply hD; rw [map_mul, hUM, h0, zero_mul]
  refine ⟨U * L, U' * L', U * M, ⟨fun h0 => hD (by rw [h0, map_zero]), ?_⟩,
    ⟨fun h0 => hD (by rw [h0, map_zero]), ?_⟩⟩
  · rw [hx, map_mul, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (ιR_ne_zero hU)]
  · rw [hy, map_mul, hUM, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hU']

theorem IsRep.ne_zero {x : 𝒟} {L M : Rt} (h : IsRep x L M) (hx : x ≠ 0) : L ≠ 0 := by
  rintro rfl; apply hx; rw [h.2, map_zero, mul_zero]

/-- Ultrametric inequality for `v_{ρ,σ}` on `𝒟`. -/
theorem vD_add_le (ρ σ : ℕ) {x y : 𝒟} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    vD ρ σ (x + y) ≤ max (vD ρ σ x) (vD ρ σ y) := by
  obtain ⟨L, L', D, h1, h2⟩ := exists_common_rep x y
  have h3 : IsRep (x + y) (L + L') D := ⟨h1.1, by
    rw [map_add, h1.2, h2.2]; exact (mul_add (ιR D)⁻¹ (ιR L) (ιR L')).symm⟩
  rw [vD_eq ρ σ h1 (h1.ne_zero hx), vD_eq ρ σ h2 (h2.ne_zero hy),
    vD_eq ρ σ h3 (h3.ne_zero hxy)]
  have := vR_add_le ρ σ (h3.ne_zero hxy)
  rw [max_sub_sub_right]
  linarith

theorem vD_one (ρ σ : ℕ) : vD ρ σ 1 = 0 := by
  have := vD_mul ρ σ (one_ne_zero (α := 𝒟)) (one_ne_zero (α := 𝒟))
  rw [one_mul] at this; linarith

/-- Ultrametric inequality for differences (`𝒟` has no usable `HasDistribNeg` instance, so we
state it separately instead of going through `-y`). -/
theorem vD_sub_le (ρ σ : ℕ) {x y : 𝒟} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x - y ≠ 0) :
    vD ρ σ (x - y) ≤ max (vD ρ σ x) (vD ρ σ y) := by
  obtain ⟨L, L', D, h1, h2⟩ := exists_common_rep x y
  have h3 : IsRep (x - y) (L - L') D := ⟨h1.1, by
    rw [map_sub, h1.2, h2.2]; exact (mul_sub (ιR D)⁻¹ (ιR L) (ιR L')).symm⟩
  have hL' : -L' ≠ 0 := neg_ne_zero.mpr (h2.ne_zero hy)
  have h4 : L - L' ≠ 0 := h3.ne_zero hxy
  rw [vD_eq ρ σ h1 (h1.ne_zero hx), vD_eq ρ σ h2 (h2.ne_zero hy), vD_eq ρ σ h3 h4]
  have := vR_add_le ρ σ (L := L) (L' := -L') (by rw [← sub_eq_add_neg]; exact h4)
  rw [← sub_eq_add_neg, vR_neg] at this
  rw [max_sub_sub_right]
  linarith

/-- If `PQ - QP = 1` then `v_{ρ,σ}(P) + v_{ρ,σ}(Q) ≥ 0`. -/
theorem vD_add_nonneg_of_comm (ρ σ : ℕ) {P Q : 𝒟} (h : P * Q - Q * P = 1) :
    0 ≤ vD ρ σ P + vD ρ σ Q := by
  have hP : P ≠ 0 := by rintro rfl; simp at h
  have hQ : Q ≠ 0 := by rintro rfl; simp at h
  have hPQ : P * Q ≠ 0 := mul_ne_zero hP hQ
  have hQP : Q * P ≠ 0 := mul_ne_zero hQ hP
  have h1 : P * Q - Q * P ≠ 0 := by rw [h]; exact one_ne_zero
  have := vD_sub_le ρ σ hPQ hQP h1
  rw [h, vD_one, vD_mul ρ σ hP hQ, vD_mul ρ σ hQ hP, add_comm (vD ρ σ Q), max_self] at this
  exact this

theorem CElt.vD_add_nonneg (ρ σ : ℕ) (x : CElt) : 0 ≤ vD ρ σ x.P + vD ρ σ x.Q :=
  vD_add_nonneg_of_comm ρ σ x.comm

end DC1
