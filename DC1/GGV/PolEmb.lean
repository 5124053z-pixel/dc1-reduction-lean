import DC1.GGV.Bracket
import DC1.Poisson.B3

/-!
# `ℂ[t, ξ] ↪ ℂ(t)[ξ]`

`ιQ : Pol → ℂ[t][ξ]` (`t ↦ C X`, `ξ ↦ X`) is bijective; `ιP = map (ℂ[t] → ℂ(t)) ∘ ιQ`.
`ιP` carries the Poisson bracket `pb` of `DC1/Poisson` to `pbK`, and a polynomial whose image
is a weight-`m` symbol is weighted homogeneous of weight `m`.
-/

noncomputable section

namespace DC1.GGV

open Polynomial DC1.Found DC1.Poisson
open scoped nonZeroDivisors

/-- `Pol → ℂ[t][ξ]`. -/
def ιQ : Pol →ₐ[ℂ] Polynomial ℂ[X] := MvPolynomial.aeval ![C X, X]

/-- `ℂ[t][ξ] → Pol`. -/
def ιQinv : Polynomial ℂ[X] →+* Pol :=
  Polynomial.eval₂RingHom (Polynomial.aeval tP).toRingHom ξP

theorem ιQ_tP : ιQ tP = C X := by simp [ιQ]

theorem ιQ_ξP : ιQ ξP = X := by simp [ιQ]

theorem ιQinv_ιQ (f : Pol) : ιQinv (ιQ f) = f := by
  have h : (ιQinv.comp ιQ.toRingHom) = RingHom.id Pol := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ιQinv, ιQ, MvPolynomial.algebraMap_eq]
    · intro i
      fin_cases i <;> simp [ιQinv, ιQ]
  exact congrArg (fun φ : Pol →+* Pol => φ f) h

theorem ιQ_ιQinv (g : Polynomial ℂ[X]) : ιQ (ιQinv g) = g := by
  have h : (ιQ.toRingHom.comp ιQinv) = RingHom.id (Polynomial ℂ[X]) := by
    apply Polynomial.ringHom_ext
    · intro a
      have : ∀ p : ℂ[X], ιQ (Polynomial.aeval tP p) = C p := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add, map_add, hp, hq, C_add]
        | monomial n a =>
          rw [aeval_monomial, map_mul, map_pow, ιQ_tP, AlgHom.commutes, ← C_pow,
            Polynomial.algebraMap_apply, ← C_mul, Polynomial.algebraMap_eq, C_mul_X_pow_eq_monomial]
      simpa [ιQinv] using this a
    · simp [ιQinv, ιQ_ξP]
  exact congrArg (fun φ => φ g) h

theorem ιQ_injective : Function.Injective ιQ := fun f g h => by
  rw [← ιQinv_ιQ f, ← ιQinv_ιQ g, h]

/-- `Pol → ℂ(t)[ξ]`. -/
def ιP : Pol →+* Kt[X] := (Polynomial.mapRingHom (algebraMap ℂ[X] Kt)).comp ιQ.toRingHom

theorem ιP_apply (f : Pol) : ιP f = (ιQ f).map (algebraMap ℂ[X] Kt) := rfl

theorem ιP_injective : Function.Injective ιP := by
  intro f g h
  apply ιQ_injective
  exact Polynomial.map_injective _ (IsFractionRing.injective ℂ[X] Kt) h

theorem ιP_tP : ιP tP = C tK := by rw [ιP_apply, ιQ_tP, map_C]

theorem ιP_ξP : ιP ξP = X := by rw [ιP_apply, ιQ_ξP, map_X]

theorem ιP_C (a : ℂ) : ιP (MvPolynomial.C a) = C (algebraMap ℂ Kt a) := by
  rw [ιP_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_apply,
    map_C, algebraMap_C_eq]
  rfl

theorem coeff_ιP (f : Pol) (j : ℕ) : (ιP f).coeff j = algebraMap ℂ[X] Kt ((ιQ f).coeff j) := by
  rw [ιP_apply, coeff_map]

/-- The coefficients of `ιQ f`. -/
theorem coeff_coeff_ιQ (f : Pol) (i j : ℕ) :
    ((ιQ f).coeff j).coeff i = f.coeff (Finsupp.single 0 i + Finsupp.single 1 j) := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]; rfl
  | monomial u a =>
    rw [ιQ, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_apply, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
    have hu : u = Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1) := by
      ext k; fin_cases k <;> simp
    by_cases h1 : j = u 1
    · by_cases h0 : i = u 0
      · subst h1 h0; rw [if_pos hu]; simp
      · rw [if_pos h1, if_neg]
        · simp [coeff_C_mul_X_pow, h0]
        · intro h; apply h0; rw [h]; simp
    · rw [if_neg h1, if_neg]
      · simp
      · intro h; apply h1; rw [h]; simp

/-! ## Derivations -/

theorem dT_add (f g : Kt[X]) : dT (f + g) = dT f + dT g := by
  ext j; simp only [coeff_dT, coeff_add, map_add]

theorem dT_mul (f g : Kt[X]) : dT (f * g) = dT f * g + f * dT g := by
  ext j
  simp only [coeff_dT, coeff_add, coeff_mul, map_sum, Derivation.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem dT_C (c : Kt) : dT (C c) = C (dKt c) := by
  ext j; rw [coeff_dT, coeff_C, coeff_C]; split_ifs <;> simp

theorem dT_X : dT (X : Kt[X]) = 0 := by
  ext j; rw [coeff_dT, coeff_X, coeff_zero]; split_ifs <;> simp

theorem dKt_tK : dKt tK = 1 := by
  rw [← oreD_apply, oreD_algebraMap_poly, derivative_X, map_one]

theorem ιP_pderiv1 (f : Pol) : ιP (MvPolynomial.pderiv 1 f) = derivative (ιP f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [ιP_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, derivative_add]
  | mul_X p n hp =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp, map_mul,
      derivative_mul]
    fin_cases n
    · simp [ιP_tP]; ring
    · simp [ιP_ξP]; ring

theorem ιP_pderiv0 (f : Pol) : ιP (MvPolynomial.pderiv 0 f) = dT (ιP f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [ιP_C, dT_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, dT_add]
  | mul_X p n hp =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp, map_mul,
      dT_mul]
    fin_cases n
    · simp [ιP_tP, dT_C, dKt_tK]; ring
    · simp [ιP_ξP, dT_X]; ring

theorem ιP_pb (f g : Pol) : ιP (pb f g) = pbK (ιP f) (ιP g) := by
  rw [pb, pbK, map_sub, map_mul, map_mul, ιP_pderiv1, ιP_pderiv1, ιP_pderiv0, ιP_pderiv0]

/-! ## Homogeneity and range -/

theorem poly_eq_monomial {p : ℂ[X]} (hp : p ≠ 0) {κ : ℂ} {k : ℤ}
    (h : algebraMap ℂ[X] Kt p = algebraMap ℂ Kt κ * tpow k) :
    0 ≤ k ∧ p = C κ * X ^ k.toNat := by
  have hκ : κ ≠ 0 := by
    rintro rfl; rw [map_zero, zero_mul] at h; exact algebraMap_ne_zero hp h
  have hk : 0 ≤ k := by
    have h1 := congrArg intDeg h
    rw [intDeg, toRat_algebraMap, RatFunc.intDegree_polynomial,
      intDeg_mul ((map_ne_zero_iff _ (algebraMap ℂ Kt).injective).mpr hκ) (tpow_ne_zero k),
      intDeg_algebraMap_C, intDeg_tpow, zero_add] at h1
    omega
  refine ⟨hk, IsFractionRing.injective ℂ[X] Kt ?_⟩
  rw [h, map_mul, map_pow, ← algebraMap_C_eq]
  congr 1
  rw [tpow, ← Int.toNat_of_nonneg hk, zpow_natCast, Int.toNat_natCast]

/-- A polynomial whose image is a weight-`m` symbol is homogeneous of weight `m`. -/
theorem isWeightedHomogeneous_of_symbK {ρ σ : ℕ} (hρ : 1 ≤ ρ) {f : Pol} {m : ℤ} {g : Kt[X]}
    (h : ιP f = symbK ρ σ m g) :
    ∀ u : Fin 2 →₀ ℕ, f.coeff u ≠ 0 → (ρ : ℤ) * u 0 + σ * u 1 = m := by
  intro u hu
  have hu' : u = Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1) := by
    ext k; fin_cases k <;> simp
  set p := (ιQ f).coeff (u 1)
  have hpi : p.coeff (u 0) ≠ 0 := by rw [coeff_coeff_ιQ, ← hu']; exact hu
  have hp : p ≠ 0 := fun h0 => hpi (by rw [h0, coeff_zero])
  have hc := congrArg (fun q => q.coeff (u 1)) h
  simp only [coeff_ιP, coeff_symbK hρ] at hc
  by_cases hex : ∃ k : ℤ, (ρ : ℤ) * k + σ * (u 1 : ℕ) = m
  · obtain ⟨k, hk⟩ := hex
    rw [symbCoeff_of hρ hk] at hc
    obtain ⟨hk0, hpk⟩ := poly_eq_monomial hp hc
    have : u 0 = k.toNat := by
      by_contra hne
      apply hpi
      rw [hpk, coeff_C_mul_X_pow, if_neg hne]
    rw [this, Int.toNat_of_nonneg hk0]; exact hk
  · rw [symbCoeff_of_not hex] at hc
    exact absurd hc (algebraMap_ne_zero hp)

theorem isWeightedHomogeneous_of_symbK' {ρ σ : ℕ} (hρ : 1 ≤ ρ) {f : Pol} {m : ℤ} {g : Kt[X]}
    (h : ιP f = symbK ρ σ m g) (hm : 0 ≤ m) :
    MvPolynomial.IsWeightedHomogeneous (wt ρ σ) f m.toNat := by
  intro u hu
  have := isWeightedHomogeneous_of_symbK hρ h u hu
  rw [weight_wt]
  omega

theorem mem_range_ιP {g : Kt[X]} (h : ∀ j, g.coeff j ∈ Set.range (algebraMap ℂ[X] Kt)) :
    ∃ f : Pol, ιP f = g := by
  obtain ⟨g₀, rfl⟩ := (Polynomial.lifts_iff_coeff_lifts g).mpr h |> (Polynomial.mem_lifts g).mp
  exact ⟨ιQinv g₀, by rw [ιP_apply, ιQ_ιQinv]⟩

end DC1.GGV
