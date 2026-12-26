import DC1.GGV.PolEmb
import DC1.Reduction.Realise

/-!
# Lemma K3, polynomial part: leading forms of elements of `End(I)` are polynomials

For a realised element `x` and `0 ≠ L ∈ ℂ(t)[∂]` with `ιR L ∈ End(I)`, every coefficient of
`ℓR ρ σ L` (`ρ ≥ 1`) is a polynomial in `t`. Proof: with `0 ≠ p ∈ I ∩ ℂ[t]` and a common
denominator `q` of `I`, `q L^n p` has polynomial coefficients for all `n`, so
`ℓ(q) ℓ(L)^n ℓ(p)` has polynomial coefficients; the leading coefficient in `ξ` of `ℓ(L)` is then
`κ t^k` with `k ≥ 0`, and homogeneity gives `k_j ≥ k` for the other coefficients.
This replaces the determinant trick of the paper (only the prime `t` occurs at `∞`).
-/

noncomputable section

namespace DC1.GGV

open Polynomial DC1.Found DC1.Poisson AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity
  OreLocalization
open scoped nonZeroDivisors

variable {ρ σ : ℕ}

/-- All coefficients are polynomials in `t`. -/
def PolyCoeffs (f : Kt[X]) : Prop := ∀ j, f.coeff j ∈ Set.range (algebraMap ℂ[X] Kt)

theorem tpow_mem_range {k : ℤ} (hk : 0 ≤ k) : tpow k ∈ Set.range (algebraMap ℂ[X] Kt) :=
  ⟨X ^ k.toNat, by rw [map_pow, tpow, ← Int.toNat_of_nonneg hk, zpow_natCast, Int.toNat_natCast]⟩

theorem intDeg_nonneg_of_mem_range {c : Kt} (hc : c ∈ Set.range (algebraMap ℂ[X] Kt)) (hc0 : c ≠ 0) :
    0 ≤ intDeg c := by
  obtain ⟨p, rfl⟩ := hc
  rw [intDeg, toRat_algebraMap, RatFunc.intDegree_polynomial]; omega

theorem algC_mem_range (a : ℂ) : algebraMap ℂ Kt a ∈ Set.range (algebraMap ℂ[X] Kt) :=
  ⟨C a, (algebraMap_C_eq a).symm⟩

theorem polyCoeffs_symbK (hρ : 1 ≤ ρ) {m : ℤ} {g : Kt[X]} (hg : PolyCoeffs g) :
    PolyCoeffs (symbK ρ σ m g) := by
  intro j
  rw [coeff_symbK hρ]
  by_cases hex : ∃ k : ℤ, (ρ : ℤ) * k + σ * j = m
  · obtain ⟨k, hk⟩ := hex
    rw [symbCoeff_of hρ hk]
    by_cases h0 : topC k (g.coeff j) = 0
    · rw [h0, map_zero, zero_mul]; exact ⟨0, map_zero _⟩
    obtain ⟨hc0, hdeg⟩ := topC_ne_zero_iff.mp h0
    have hk0 : 0 ≤ k := hdeg ▸ intDeg_nonneg_of_mem_range (hg j) hc0
    obtain ⟨a, ha⟩ := algC_mem_range (topC k (g.coeff j))
    obtain ⟨b, hb⟩ := tpow_mem_range hk0
    exact ⟨a * b, by rw [map_mul, ha, hb]⟩
  · rw [symbCoeff_of_not hex]; exact ⟨0, map_zero _⟩

/-- The leading coefficient (in `ξ`) of a symbol is `κ t^k` at the top index. -/
theorem symbK_coeff_form (hρ : 1 ≤ ρ) (m : ℤ) (g : Kt[X]) (j : ℕ) :
    (symbK ρ σ m g).coeff j = 0 ∨ ∃ (κ : ℂ) (k : ℤ), κ ≠ 0 ∧ (ρ : ℤ) * k + σ * j = m ∧
      (symbK ρ σ m g).coeff j = algebraMap ℂ Kt κ * tpow k := by
  rw [coeff_symbK hρ]
  by_cases hex : ∃ k : ℤ, (ρ : ℤ) * k + σ * j = m
  · obtain ⟨k, hk⟩ := hex
    rw [symbCoeff_of hρ hk]
    by_cases h0 : topC k (g.coeff j) = 0
    · left; rw [h0, map_zero, zero_mul]
    · exact Or.inr ⟨_, k, h0, hk, rfl⟩
  · left; exact symbCoeff_of_not hex _

/-- A symbol `φ` such that `C u * φ^n` has polynomial coefficients for all `n` has polynomial
coefficients. -/
theorem polyCoeffs_of_pow (hρ : 1 ≤ ρ) {m : ℤ} {g : Kt[X]} {u : Kt} (hu : u ≠ 0)
    (hφ : symbK ρ σ m g ≠ 0) (h : ∀ n : ℕ, PolyCoeffs (C u * symbK ρ σ m g ^ n)) :
    PolyCoeffs (symbK ρ σ m g) := by
  set φ := symbK ρ σ m g
  set j₀ := φ.natDegree
  have hlc : φ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hφ
  rcases symbK_coeff_form hρ m g j₀ with h0 | ⟨κ, k, hκ, hk, hφk⟩
  · exact absurd h0 hlc
  have hκ' : algebraMap ℂ Kt κ ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ Kt).injective).mpr hκ
  -- `k ≥ 0`
  have hk0 : 0 ≤ k := by
    by_contra hneg
    push Not at hneg
    set n := (intDeg u).toNat + 1
    have h1 := h n (n * j₀)
    have e : (C u * φ ^ n).coeff (n * j₀) = u * φ.leadingCoeff ^ n := by
      have := leadingCoeff_mul (C u) (φ ^ n)
      rw [leadingCoeff_C, leadingCoeff_pow] at this
      rw [← this, leadingCoeff, natDegree_mul (C_ne_zero.mpr hu) (pow_ne_zero n hφ), natDegree_C,
        zero_add, natDegree_pow, mul_comm]
    rw [e] at h1
    have hne : u * φ.leadingCoeff ^ n ≠ 0 := mul_ne_zero hu (pow_ne_zero n hlc)
    have h2 := intDeg_nonneg_of_mem_range h1 hne
    rw [intDeg_mul hu (pow_ne_zero n hlc)] at h2
    have h3 : intDeg (φ.leadingCoeff ^ n) = n * k := by
      rw [show φ.leadingCoeff = φ.coeff j₀ from rfl, hφk, mul_pow]
      rw [intDeg_mul (pow_ne_zero n hκ') (pow_ne_zero n (tpow_ne_zero k)), ← map_pow,
        intDeg_algebraMap_C, tpow, ← zpow_natCast, ← zpow_mul, ← tpow]
      rw [intDeg_tpow]; ring
    rw [h3] at h2
    have : (intDeg u) ≤ n - 1 := by
      have := Int.self_le_toNat (intDeg u); push_cast [n]; omega
    nlinarith
  intro j
  rcases symbK_coeff_form hρ m g j with h0 | ⟨κ', k', hκ'', hk', hφk'⟩
  · rw [h0]; exact ⟨0, map_zero _⟩
  have hne : (symbK ρ σ m g).coeff j ≠ 0 := by
    rw [hφk']; exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap ℂ Kt).injective).mpr hκ'') (tpow_ne_zero _)
  have hj : j ≤ j₀ := le_natDegree_of_ne_zero hne
  have hkk : k ≤ k' := by
    have : (ρ : ℤ) * k ≤ ρ * k' := by
      have : (σ : ℤ) * j ≤ σ * j₀ := by
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (by positivity)
      linarith
    exact le_of_mul_le_mul_left this (by omega)
  obtain ⟨a, ha⟩ := algC_mem_range κ'
  obtain ⟨b, hb⟩ := tpow_mem_range (hk0.trans hkk)
  exact ⟨a * b, by rw [hφk', map_mul, ha, hb]⟩

/-! ## Leading forms of `1`, of `h ∈ ℂ(t)`, of powers -/

theorem coeffs_one' : coeffs (1 : Rt) = C 1 := by
  rw [← coeffs_ncR, map_one]

theorem ℓR_ncR (hρ : 1 ≤ ρ) {h : Kt} (hh : h ≠ 0) :
    ℓR ρ σ (ncR h) = C (algebraMap ℂ Kt (lcInf h) * tpow (intDeg h)) := by
  have hv : vR ρ σ (ncR h) = ρ * intDeg h := by
    apply vR_eq_of
    · intro j hj
      rw [coeffs_ncR, support_C hh, Finset.mem_singleton] at hj
      subst hj; rw [coeffs_ncR, coeff_C_zero]; simp
    · exact ⟨0, by rw [coeffs_ncR, support_C hh]; exact Finset.mem_singleton_self 0,
        by rw [coeffs_ncR, coeff_C_zero]; simp⟩
  ext j
  rw [ℓR, hv, coeff_symbK hρ, coeffs_ncR, coeff_C, coeff_C]
  split_ifs with hj
  · subst hj
    rw [symbCoeff_of hρ (k := intDeg h) (by simp), topC_self hh]
  · exact symbCoeff_zero hρ _ _

theorem ℓR_one (hρ : 1 ≤ ρ) : ℓR ρ σ (1 : Rt) = 1 := by
  have := ℓR_ncR (ρ := ρ) (σ := σ) hρ (one_ne_zero (α := Kt))
  rw [map_one] at this
  rw [this, show intDeg (1 : Kt) = 0 by simp [intDeg], tpow, zpow_zero, mul_one]
  have : lcInf (1 : Kt) = 1 := by
    have h := lcInf_frac (p := 1) (q := 1) one_ne_zero
    simpa using h
  rw [this, map_one, C_1]

theorem Rt_pow_ne_zero {L : Rt} (hL : L ≠ 0) (n : ℕ) : L ^ n ≠ 0 := by
  induction n with
  | zero => rw [pow_zero]; exact Rt_one_ne_zero
  | succ n ih => rw [pow_succ]; exact Rt_mul_ne_zero ih hL

theorem ℓR_pow (hρ : 1 ≤ ρ) {L : Rt} (hL : L ≠ 0) (n : ℕ) : ℓR ρ σ (L ^ n) = ℓR ρ σ L ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ℓR_one hρ]
  | succ n ih => rw [pow_succ, pow_succ, ℓR_mul hρ (Rt_pow_ne_zero hL n) hL, ih]

/-! ## Lemma K3 (polynomial part) -/

theorem mem_Mq_iff {q : ℂ[X]} {c : Kt} (hc : c ∈ Mq q) :
    algebraMap ℂ[X] Kt q * c ∈ Set.range (algebraMap ℂ[X] Kt) := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hc
  by_cases hq : q = 0
  · rw [hq, map_zero, zero_mul]; exact ⟨0, map_zero _⟩
  refine ⟨r, ?_⟩
  rw [Algebra.smul_def, mul_left_comm, mul_inv_cancel₀ (algebraMap_ne_zero hq), mul_one]

theorem K3P (hρ : 1 ≤ ρ) {x : CElt} (hx : x.Realised) {L : Rt} (hL : ιR L ∈ EndI x.I)
    (hL0 : L ≠ 0) : PolyCoeffs (ℓR ρ σ L) := by
  obtain ⟨q, hq, hbd⟩ := exists_bd_I hx
  obtain ⟨-, p, hp, hpI⟩ := hx
  set P := ncR (algebraMap ℂ[X] Kt p)
  set Qn := ncR (algebraMap ℂ[X] Kt q)
  have hp' : algebraMap ℂ[X] Kt p ≠ 0 := algebraMap_ne_zero hp
  have hq' : algebraMap ℂ[X] Kt q ≠ 0 := algebraMap_ne_zero hq
  have hP0 : P ≠ 0 := fun h => hp' (ncR_injective (by rw [map_zero]; exact h))
  have hQ0 : Qn ≠ 0 := fun h => hq' (ncR_injective (by rw [map_zero]; exact h))
  have hmem : ∀ n : ℕ, ιR (L ^ n * P) ∈ x.I := by
    intro n
    induction n with
    | zero => rwa [pow_zero, one_mul]
    | succ n ih => rw [pow_succ', mul_assoc, map_mul]; exact hL _ ih
  have hpoly : ∀ n : ℕ, PolyCoeffs (coeffs (Qn * (L ^ n * P))) := by
    intro n j
    obtain ⟨Z, hZ, hb⟩ := hbd _ (hmem n)
    rw [ιR_injective hZ] at hb
    rw [coeffs_ncR_mul, coeff_C_mul]
    exact mem_Mq_iff (hb j)
  have hφ := ℓR_ne_zero (σ := σ) hρ hL0
  refine polyCoeffs_of_pow hρ (u := algebraMap ℂ Kt (lcInf (algebraMap ℂ[X] Kt q)) *
    tpow (intDeg (algebraMap ℂ[X] Kt q)) * (algebraMap ℂ Kt (lcInf (algebraMap ℂ[X] Kt p)) *
    tpow (intDeg (algebraMap ℂ[X] Kt p)))) ?_ hφ fun n => ?_
  · refine mul_ne_zero (mul_ne_zero ?_ (tpow_ne_zero _)) (mul_ne_zero ?_ (tpow_ne_zero _)) <;>
      exact (map_ne_zero_iff _ (algebraMap ℂ Kt).injective).mpr (lcInf_ne_zero (by assumption))
  · have h := polyCoeffs_symbK (σ := σ) hρ (m := vR ρ σ (Qn * (L ^ n * P))) (hpoly n)
    have e : symbK ρ σ (vR ρ σ (Qn * (L ^ n * P))) (coeffs (Qn * (L ^ n * P))) =
        ℓR ρ σ (Qn * (L ^ n * P)) := rfl
    rw [e, ℓR_mul hρ hQ0 (Rt_mul_ne_zero (Rt_pow_ne_zero hL0 n) hP0),
      ℓR_mul hρ (Rt_pow_ne_zero hL0 n) hP0, ℓR_pow hρ hL0, ℓR_ncR hρ hp', ℓR_ncR hρ hq'] at h
    have e2 : C (algebraMap ℂ Kt (lcInf (algebraMap ℂ[X] Kt q)) * tpow (intDeg (algebraMap ℂ[X] Kt q)))
        * (ℓR ρ σ L ^ n * C (algebraMap ℂ Kt (lcInf (algebraMap ℂ[X] Kt p)) *
          tpow (intDeg (algebraMap ℂ[X] Kt p)))) =
        C (algebraMap ℂ Kt (lcInf (algebraMap ℂ[X] Kt q)) * tpow (intDeg (algebraMap ℂ[X] Kt q)) *
          (algebraMap ℂ Kt (lcInf (algebraMap ℂ[X] Kt p)) * tpow (intDeg (algebraMap ℂ[X] Kt p))))
          * ℓR ρ σ L ^ n := by
      simp only [C_mul]; ring
    rw [e2] at h
    exact h

end DC1.GGV
