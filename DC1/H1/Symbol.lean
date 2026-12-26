import Mathlib

/-!
# Symbol-level lemmas at `x = ∞`

* `rot_symbol` (Proposition `roots:prop:rot`, symbol part): write `χ = ζ⁻¹ x (1 + ψ)` with
  `ψ ∈ x⁻¹ ℂ[[x⁻¹]]`. If `σ = σ₀ x^b` (one root, translated to `0`), the identity
  `σ(χ) = σ χ'^a` of the normal form (`C:prop:W2`) becomes `(1 + ψ + x ψ')^a = (1 + ψ)^b`
  (using `ζ^{b-a} = 1`). In the variable `y = 1/x`, `x ψ' = -y dψ/dy`. Then `ψ = 0`, i.e.
  `χ(x) = ζ⁻¹ x`.
-/

namespace DC1.H1Symbol

open PowerSeries

theorem one_add_pow_eq (u : ℂ⟦X⟧) (n : ℕ) :
    ∃ q : ℂ⟦X⟧, (1 + u) ^ n = 1 + C (n : ℂ) * u + u ^ 2 * q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨C (n : ℂ) + q + u * q, ?_⟩
    rw [pow_succ, hq]
    push_cast
    rw [map_add, map_one]
    ring

theorem coeff_one_add_pow (u : ℂ⟦X⟧) {k : ℕ} (hk : 1 ≤ k) (hu : ∀ i < k, coeff i u = 0) (n : ℕ) :
    coeff k ((1 + u) ^ n) = n * coeff k u := by
  obtain ⟨q, hq⟩ := one_add_pow_eq u n
  have hdvd : (X : ℂ⟦X⟧) ^ (2 * k) ∣ u ^ 2 * q := by
    have h1 : (X : ℂ⟦X⟧) ^ k ∣ u := X_pow_dvd_iff.2 hu
    rw [show 2 * k = k * 2 by ring, pow_mul]
    exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd h1 2) q
  rw [hq, map_add, map_add, coeff_one, if_neg (by omega), coeff_C_mul,
    X_pow_dvd_iff.1 hdvd k (by omega)]
  ring

/-- **`roots:prop:rot`** (symbol part): `(1 + ψ - y ψ_y)^a = (1 + ψ)^b`, `ψ(0) = 0`, `b > 0`
imply `ψ = 0`. -/
theorem rot_symbol (a b : ℕ) (hb : 0 < b) (ψ : ℂ⟦X⟧) (hψ : constantCoeff ψ = 0)
    (h : (1 + (ψ - X * d⁄dX ψ)) ^ a = (1 + ψ) ^ b) : ψ = 0 := by
  classical
  by_contra hne
  have hex : ∃ k, coeff k ψ ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hne (PowerSeries.ext fun n => by simpa using h' n)
  set k := Nat.find hex with hkdef
  have hk : coeff k ψ ≠ 0 := Nat.find_spec hex
  have hlt : ∀ i < k, coeff i ψ = 0 := fun i hi => by
    have := Nat.find_min hex hi
    push Not at this
    exact this
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact absurd (by rw [coeff_zero_eq_constantCoeff_apply, hψ] : coeff 0 ψ = 0) (h0 ▸ hk)
    · exact h0
  set v := ψ - X * d⁄dX ψ
  have hv : ∀ i < k, coeff i v = 0 := by
    intro i hi
    rcases i with _ | j
    · rw [map_sub, coeff_zero_X_mul, hlt 0 hi, sub_zero]
    · rw [map_sub, coeff_succ_X_mul, coeff_derivative, hlt _ hi]; ring
  have hvk : coeff k v = (1 - k) * coeff k ψ := by
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [map_sub, hj, coeff_succ_X_mul, coeff_derivative]
    push_cast; ring
  have := congrArg (coeff k) h
  rw [coeff_one_add_pow v hk1 hv, coeff_one_add_pow ψ hk1 hlt, hvk] at this
  have h2 : ((a : ℂ) * (1 - k) - b) * coeff k ψ = 0 := by linear_combination this
  have h3 : (a : ℂ) * (1 - k) = b := by
    have := (mul_eq_zero.1 h2).resolve_right hk
    linear_combination this
  have h4 : (a : ℤ) * (1 - k) = b := by exact_mod_cast h3
  nlinarith
end DC1.H1Symbol
