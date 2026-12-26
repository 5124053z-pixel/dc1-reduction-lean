import DC1.GGV.Lead

/-!
# Leading forms on `𝒟`

`ℓF ρ σ : 𝒟 → K`, `K = Frac(ℂ(t)[ξ])`, the multiplicative extension of `ℓR` through
representatives `x = (ιR M)⁻¹ ιR L`. It is invariant under conjugation.
-/

noncomputable section

namespace DC1.GGV

open Polynomial DC1.Found AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity

attribute [local instance 10000] DC1.Found.ringD

variable {ρ σ : ℕ}

/-- The field of fractions of `ℂ(t)[ξ]`. -/
abbrev KF : Type := FractionRing Kt[X]

/-- `ℓR` into `KF`. -/
def ℓK (ρ σ : ℕ) (L : Rt) : KF := algebraMap Kt[X] KF (ℓR ρ σ L)

theorem ℓR_zero : ℓR ρ σ (0 : Rt) = 0 := by
  rw [ℓR, coeffs_zero']; ext j; simp [symbK]

theorem ℓR_mul' (hρ : 1 ≤ ρ) (L M : Rt) : ℓR ρ σ (L * M) = ℓR ρ σ L * ℓR ρ σ M := by
  by_cases hL : L = 0
  · rw [hL, zero_mul, ℓR_zero, zero_mul]
  by_cases hM : M = 0
  · rw [hM, mul_zero, ℓR_zero, mul_zero]
  exact ℓR_mul hρ hL hM

theorem ℓK_mul (hρ : 1 ≤ ρ) (L M : Rt) : ℓK ρ σ (L * M) = ℓK ρ σ L * ℓK ρ σ M := by
  rw [ℓK, ℓK, ℓK, ℓR_mul' hρ, map_mul]

theorem ℓK_ne_zero (hρ : 1 ≤ ρ) {L : Rt} (hL : L ≠ 0) : ℓK ρ σ L ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective Kt[X] KF)).mpr (ℓR_ne_zero hρ hL)

open Classical in
/-- The leading form, extended to `𝒟`. -/
def ℓF (ρ σ : ℕ) (x : 𝒟) : KF :=
  if h : ∃ L M, IsRep x L M then
    ℓK ρ σ (Classical.choose h) / ℓK ρ σ (Classical.choose (Classical.choose_spec h))
  else 0

theorem rep_ne_zero' {x : 𝒟} {L M : Rt} (h : IsRep x L M) (hx : x ≠ 0) : L ≠ 0 := by
  rintro rfl; apply hx; rw [h.2, map_zero, mul_zero]

theorem ℓK_rep_indep (hρ : 1 ≤ ρ) {x : 𝒟} {L M L0 M0 : Rt} (h : IsRep x L M) (hL : L ≠ 0)
    (h0 : IsRep x L0 M0) : ℓK ρ σ L0 / ℓK ρ σ M0 = ℓK ρ σ L / ℓK ρ σ M := by
  have hx : x ≠ 0 := by
    rw [h.2]; exact mul_ne_zero (inv_ne_zero (ιR_ne_zero' h.1)) (ιR_ne_zero' hL)
  obtain ⟨U, V, hU, hV, hUV⟩ := Rt_ore h.1 h0.1
  have key : V * L0 = U * L := by
    apply ιR_injective'
    rw [map_mul, map_mul, ← h0.mul_eqF, ← h.mul_eqF, ← mul_assoc, ← mul_assoc, ← map_mul,
      ← map_mul, hUV]
  have e1 := congrArg (ℓK ρ σ) key
  have e2 := congrArg (ℓK ρ σ) hUV
  rw [ℓK_mul hρ, ℓK_mul hρ] at e1 e2
  have hM := ℓK_ne_zero (σ := σ) hρ h.1
  have hM0 := ℓK_ne_zero (σ := σ) hρ h0.1
  rw [div_eq_div_iff hM0 hM]
  apply mul_left_cancel₀ (mul_ne_zero (ℓK_ne_zero (σ := σ) hρ hU) (ℓK_ne_zero (σ := σ) hρ hV))
  linear_combination (ℓK ρ σ U * ℓK ρ σ M) * e1 + (ℓK ρ σ U * ℓK ρ σ L) * e2

theorem ℓF_eq (hρ : 1 ≤ ρ) {x : 𝒟} {L M : Rt} (h : IsRep x L M) (hL : L ≠ 0) :
    ℓF ρ σ x = ℓK ρ σ L / ℓK ρ σ M := by
  have hex : ∃ L M, IsRep x L M := ⟨L, M, h⟩
  unfold ℓF
  rw [dif_pos hex]
  exact ℓK_rep_indep hρ h hL (Classical.choose_spec (Classical.choose_spec hex))

theorem isRep_ιR' (L : Rt) : IsRep (ιR L) L 1 :=
  ⟨Rt_one_ne_zero, by rw [map_one, inv_one, one_mul]⟩

theorem ℓK_one (hρ : 1 ≤ ρ) : ℓK ρ σ (1 : Rt) = 1 := by
  rw [ℓK, ℓR_one hρ, map_one]

theorem ℓF_ιR (hρ : 1 ≤ ρ) {L : Rt} (hL : L ≠ 0) : ℓF ρ σ (ιR L) = ℓK ρ σ L := by
  rw [ℓF_eq hρ (isRep_ιR' L) hL, ℓK_one hρ, div_one]

theorem ℓF_ne_zero (hρ : 1 ≤ ρ) {x : 𝒟} (hx : x ≠ 0) : ℓF ρ σ x ≠ 0 := by
  obtain ⟨L, M, h⟩ := exists_rep x
  rw [ℓF_eq hρ h (rep_ne_zero' h hx)]
  exact div_ne_zero (ℓK_ne_zero hρ (rep_ne_zero' h hx)) (ℓK_ne_zero hρ h.1)

theorem ℓF_mul (hρ : 1 ≤ ρ) {x y : 𝒟} (hx : x ≠ 0) (hy : y ≠ 0) :
    ℓF ρ σ (x * y) = ℓF ρ σ x * ℓF ρ σ y := by
  obtain ⟨L, M, hxr⟩ := exists_rep x
  obtain ⟨K, N, hyr⟩ := exists_rep y
  have hL := rep_ne_zero' hxr hx
  have hK := rep_ne_zero' hyr hy
  obtain ⟨U, V, hU, hV, hUV⟩ := Rt_ore hL hyr.1
  have hrep : IsRep (x * y) (V * K) (U * M) := by
    refine ⟨Rt_mul_ne_zero hU hxr.1, ?_⟩
    rw [eq_inv_mul_iff_mul_eq₀ (ιR_ne_zero' (Rt_mul_ne_zero hU hxr.1)), map_mul, map_mul,
      mul_assoc, ← mul_assoc (ιR M), hxr.mul_eqF, ← mul_assoc, ← map_mul, hUV, map_mul,
      mul_assoc, hyr.mul_eqF]
  rw [ℓF_eq hρ hrep (Rt_mul_ne_zero hV hK), ℓF_eq hρ hxr hL, ℓF_eq hρ hyr hK,
    ℓK_mul hρ, ℓK_mul hρ]
  have e := congrArg (ℓK ρ σ) hUV
  rw [ℓK_mul hρ, ℓK_mul hρ] at e
  have h1 := ℓK_ne_zero (σ := σ) hρ hU
  have h2 := ℓK_ne_zero (σ := σ) hρ hxr.1
  have h3 := ℓK_ne_zero (σ := σ) hρ hyr.1
  have h4 := ℓK_ne_zero (σ := σ) hρ hL
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h2 h3)]
  linear_combination (-(ℓK ρ σ K * ℓK ρ σ M)) * e

theorem ℓF_inv_mul (hρ : 1 ≤ ρ) {x y : 𝒟} (hx : x ≠ 0) (hy : y ≠ 0) :
    ℓF ρ σ (x⁻¹ * y) = ℓF ρ σ y / ℓF ρ σ x := by
  have h := ℓF_mul (σ := σ) hρ (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx, ← map_one ιR, ℓF_ιR hρ Rt_one_ne_zero, ℓK_one hρ] at h
  rw [ℓF_mul hρ (inv_ne_zero hx) hy, eq_div_iff (ℓF_ne_zero hρ hx), mul_comm, ← mul_assoc,
    mul_comm (ℓF ρ σ x), ← h, one_mul]

theorem ℓF_conj (hρ : 1 ≤ ρ) (κ : 𝒟ˣ) {z : 𝒟} (hz : z ≠ 0) :
    ℓF ρ σ ((κ : 𝒟) * z * (κ⁻¹ : 𝒟ˣ)) = ℓF ρ σ z := by
  have hk := κ.ne_zero
  have hki := (κ⁻¹).ne_zero
  have h1 : ℓF ρ σ (κ : 𝒟) * ℓF ρ σ ((κ⁻¹ : 𝒟ˣ) : 𝒟) = 1 := by
    rw [← ℓF_mul hρ hk hki, Units.mul_inv, ← map_one ιR, ℓF_ιR hρ Rt_one_ne_zero, ℓK_one hρ]
  rw [ℓF_mul hρ (mul_ne_zero hk hz) hki, ℓF_mul hρ hk hz]
  linear_combination ℓF ρ σ z * h1

end DC1.GGV
