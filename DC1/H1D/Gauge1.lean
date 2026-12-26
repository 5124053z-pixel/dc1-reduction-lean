import DC1.H1.GaugeAPI
import DC1.H1.Symbol

/-!
# H1D: (G1) `symbol_one_root`

Multiplying `σ(χ) = σ χ'^a` by `y^b` gives, with `δ = h - (ζ - 1) c`, `P = 1 - c y`, the power
series identity `(P + y δ)^b = P^b (1 - y² δ_y)^a`. With `w = y δ / P` this is
`(1 + w)^b = (1 + D)^a`; if `δ ≠ 0` has order `k`, the `y^{k+1}` coefficients give
`b δ_k = -a k δ_k`, impossible for `b > 0`.
-/

set_option maxHeartbeats 400000

noncomputable section

namespace DC1.H1Skew

open DC1
open DC1.HalfInt (Ψ Dinf)

/-- The power series core of (G1). -/
theorem one_root_core (a b : ℕ) (hb : 0 < b) (c : ℂ) (δ : PowerSeries ℂ)
    (hE : (1 - PowerSeries.C c * PowerSeries.X + PowerSeries.X * δ) ^ b =
      (1 - PowerSeries.C c * PowerSeries.X) ^ b *
        (1 - PowerSeries.X ^ 2 * PowerSeries.derivative δ) ^ a) : δ = 0 := by
  classical
  open PowerSeries in
  by_contra hne
  have hex : ∃ n, coeff n δ ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hne (PowerSeries.ext fun n => by simpa using h' n)
  set k := Nat.find hex
  have hk : coeff k δ ≠ 0 := Nat.find_spec hex
  have hlt : ∀ i < k, coeff i δ = 0 := fun i hi => by
    have := Nat.find_min hex hi; push Not at this; exact this
  set P : PowerSeries ℂ := 1 - C c * X
  have hP0 : constantCoeff P = 1 := by simp [P]
  have hPinv : P * P⁻¹ = 1 := PowerSeries.mul_inv_cancel P (by rw [hP0]; exact one_ne_zero)
  have hPne : P ≠ 0 := fun h0 => by rw [h0, constantCoeff_zero] at hP0; exact zero_ne_one hP0
  set w : PowerSeries ℂ := X * δ * P⁻¹
  set D : PowerSeries ℂ := -(X ^ 2 * d⁄dX δ)
  have hPw : P + X * δ = P * (1 + w) := by
    simp only [w]; rw [mul_add, mul_one, mul_comm P, mul_assoc, mul_comm P⁻¹, hPinv, mul_one]
  have hE' : P ^ b * (1 + w) ^ b = P ^ b * (1 + D) ^ a := by
    rw [← mul_pow, ← hPw, hE]; simp only [D, P]; ring
  have hwD : (1 + w) ^ b = (1 + D) ^ a := mul_left_cancel₀ (pow_ne_zero b hPne) hE'
  -- coefficients of `w`
  obtain ⟨δ₁, hδ₁⟩ : (X : PowerSeries ℂ) ^ k ∣ δ := X_pow_dvd_iff.2 hlt
  have hδ₁0 : coeff 0 δ₁ = coeff k δ := by
    rw [hδ₁, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  have hw : w = X ^ (k + 1) * (δ₁ * P⁻¹) := by
    simp only [w]; rw [hδ₁]; ring
  have hwlt : ∀ i < k + 1, coeff i w = 0 := fun i hi => by
    rw [hw, coeff_X_pow_mul', if_neg (by omega)]
  have hwk : coeff (k + 1) w = coeff k δ := by
    rw [hw, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff,
      map_mul, constantCoeff_inv, hP0, inv_one, mul_one, ← coeff_zero_eq_constantCoeff, hδ₁0]
  -- coefficients of `D`
  have hD : ∀ n, coeff (n + 2) D = -(coeff (n + 1) δ * (n + 1)) := fun n => by
    simp only [D, map_neg]
    rw [coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel, coeff_derivative]
  have hD0 : coeff 0 D = 0 := by simp [D, coeff_X_pow_mul']
  have hD1 : coeff 1 D = 0 := by simp [D, coeff_X_pow_mul']
  have hDlt : ∀ i < k + 1, coeff i D = 0 := fun i hi => by
    rcases i with _ | _ | n
    · exact hD0
    · exact hD1
    · rw [hD n, hlt (n + 1) (by omega), zero_mul, neg_zero]
  have hDk : coeff (k + 1) D = -((k : ℂ) * coeff k δ) := by
    rcases k.eq_zero_or_pos with h0 | h0
    · rw [h0] at hk ⊢; rw [hD1]; simp
    · obtain ⟨n, hn⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      rw [hn, hD n]; push_cast; ring
  have := congrArg (coeff (k + 1)) hwD
  rw [H1Symbol.coeff_one_add_pow w (by omega) hwlt, H1Symbol.coeff_one_add_pow D (by omega) hDlt,
    hwk, hDk] at this
  have h2 : ((b : ℂ) + a * k) * coeff k δ = 0 := by linear_combination this
  have h3 : ((b + a * k : ℕ) : ℂ) = 0 := by
    push_cast; exact (mul_eq_zero.1 h2).resolve_right hk
  have h4 : b + a * k = 0 := by exact_mod_cast h3
  omega

open Polynomial in
theorem symbol_one_root' (ζ : ℂ) (hζ0 : ζ ≠ 0) (a b : ℕ) (hb : 0 < b) (hζab : ζ ^ a = ζ ^ b)
    (σ₀ c : ℂ) (hσ₀ : σ₀ ≠ 0) (h : PowerSeries ℂ)
    (hsym : Polynomial.eval₂ HahnSeries.C (H1NF.chiLS ζ h) (Polynomial.C σ₀ * (Polynomial.X - Polynomial.C c) ^ b) =
      Ψ (algebraMap ℂ[X] Kt (Polynomial.C σ₀ * (Polynomial.X - Polynomial.C c) ^ b)) * H1NF.chiDerLS ζ h ^ a) :
    h = PowerSeries.C ((ζ - 1) * c) := by
  set O := HahnSeries.ofPowerSeries ℤ ℂ
  set Y : LaurentSeries ℂ := HahnSeries.single (1 : ℤ) 1
  set yi : LaurentSeries ℂ := HahnSeries.single (-1 : ℤ) 1
  set χ := H1NF.chiLS ζ h
  set χd := H1NF.chiDerLS ζ h
  have hY : Y * yi = 1 := by
    simp only [Y, yi, HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl
  have hOX : O PowerSeries.X = Y := HahnSeries.ofPowerSeries_X
  have hOC : ∀ r : ℂ, O (PowerSeries.C r) = HahnSeries.C r := fun r => HahnSeries.ofPowerSeries_C r
  have hζ' : HahnSeries.C ζ * HahnSeries.C ζ⁻¹ = (1 : LaurentSeries ℂ) := by
    rw [← map_mul, mul_inv_cancel₀ hζ0, map_one]
  have hχ : χ = HahnSeries.C ζ⁻¹ * (yi + O h) := by
    simp only [χ, H1NF.chiLS, HahnSeries.C_mul_eq_smul]; rfl
  have hχd : χd = HahnSeries.C ζ⁻¹ * (1 - O (PowerSeries.X ^ 2 * PowerSeries.derivative h)) := by
    rw [map_mul, HahnSeries.ofPowerSeries_X_pow]
    simp only [χd, H1NF.chiDerLS, HahnSeries.C_mul_eq_smul]; rfl
  set δ := h - PowerSeries.C ((ζ - 1) * c)
  have hδ' : PowerSeries.derivative δ = PowerSeries.derivative h := by
    simp only [δ, map_sub, PowerSeries.derivative_C, sub_zero]
  have hL : Polynomial.eval₂ HahnSeries.C χ (Polynomial.C σ₀ * (Polynomial.X - Polynomial.C c) ^ b) =
      HahnSeries.C σ₀ * (χ - HahnSeries.C c) ^ b := by
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_X]
  have hR : Ψ (algebraMap ℂ[X] Kt (Polynomial.C σ₀ * (Polynomial.X - Polynomial.C c) ^ b)) =
      HahnSeries.C σ₀ * (yi - HahnSeries.C c) ^ b := by
    rw [HalfInt.Ψ_poly]
    simp only [HalfInt.φinf, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, HalfInt.yinv, yi]
  rw [hL, hR] at hsym
  have e1 : O (1 - PowerSeries.C c * PowerSeries.X + PowerSeries.X * δ) =
      HahnSeries.C ζ * Y * (χ - HahnSeries.C c) := by
    simp only [δ, map_add, map_sub, map_mul, map_one, hOX, hOC, hχ]
    linear_combination (-(Y * yi + Y * O h)) * hζ' - hY
  have e2 : O (1 - PowerSeries.C c * PowerSeries.X) = Y * (yi - HahnSeries.C c) := by
    simp only [map_sub, map_mul, map_one, hOX, hOC]
    linear_combination -hY
  have e3 : O (1 - PowerSeries.X ^ 2 * PowerSeries.derivative δ) = HahnSeries.C ζ * χd := by
    rw [hδ', hχd, map_sub, map_one]
    linear_combination (-(1 - O (PowerSeries.X ^ 2 * PowerSeries.derivative h))) * hζ'
  have hz : (HahnSeries.C ζ : LaurentSeries ℂ) ^ a = HahnSeries.C ζ ^ b := by
    rw [← map_pow, ← map_pow, hζab]
  have key : HahnSeries.C σ₀ * O ((1 - PowerSeries.C c * PowerSeries.X + PowerSeries.X * δ) ^ b) =
      HahnSeries.C σ₀ * O ((1 - PowerSeries.C c * PowerSeries.X) ^ b *
        (1 - PowerSeries.X ^ 2 * PowerSeries.derivative δ) ^ a) := by
    rw [map_pow, e1, map_mul, map_pow, map_pow, e2, e3]
    simp only [mul_pow]
    linear_combination (HahnSeries.C ζ * Y) ^ b * hsym +
      (-(HahnSeries.C σ₀ * Y ^ b * (yi - HahnSeries.C c) ^ b * χd ^ a)) * hz
  have hCσ : (HahnSeries.C σ₀ : LaurentSeries ℂ) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ HahnSeries.C_injective]; exact hσ₀
  have hE := HahnSeries.ofPowerSeries_injective (mul_left_cancel₀ hCσ key)
  have := one_root_core a b hb c δ hE
  exact sub_eq_zero.1 this

end DC1.H1Skew
