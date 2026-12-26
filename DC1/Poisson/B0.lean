import DC1.Poisson.Basic

/-!
# Lemma `C:lem:B0` (B-0)

A homogeneous `g ∈ ℂ(t, ξ)` of weight `0` is written `g = a / b` with `a, b` homogeneous of the same
weight, `b ≠ 0`; then `{f, g} = 0` reads `b {f, a} = a {f, b}`, and `g ∈ ℂ` reads `a = c b`.
-/

noncomputable section

namespace DC1.Poisson

open MvPolynomial UniqueFactorizationMonoid

/-- Vanishing Wronskians in both variables ⇒ proportional. -/
theorem prop_of_wronskian {a b : Pol} (hb0 : b ≠ 0)
    (h0 : b * pderiv 0 a = a * pderiv 0 b) (h1 : b * pderiv 1 a = a * pderiv 1 b) :
    ∃ c : ℂ, a = C c * b := by
  by_cases ha0 : a = 0
  · exact ⟨0, by rw [ha0]; simp⟩
  obtain ⟨a', b', c', hrel, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' a b hb0
  have hc' : c' ≠ 0 := left_ne_zero_of_mul hb0
  have hb' : b' ≠ 0 := right_ne_zero_of_mul hb0
  have ha' : a' ≠ 0 := right_ne_zero_of_mul ha0
  have red : ∀ i : Fin 2, c' * b' * pderiv i (c' * a') = c' * a' * pderiv i (c' * b') →
      b' * pderiv i a' = a' * pderiv i b' := by
    intro i hi
    rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul] at hi
    have : c' ^ 2 * (b' * pderiv i a' - a' * pderiv i b') = 0 := by linear_combination hi
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) hc'
    · exact sub_eq_zero.mp h
  have e0 := red 0 h0
  have e1 := red 1 h1
  have zb : ∀ i : Fin 2, b' * pderiv i a' = a' * pderiv i b' → pderiv i b' = 0 := fun i hi =>
    pderiv_eq_zero_of_dvd i (hrel.symm.dvd_of_dvd_mul_left ⟨_, hi.symm⟩)
  have za : ∀ i : Fin 2, b' * pderiv i a' = a' * pderiv i b' → pderiv i a' = 0 := fun i hi =>
    pderiv_eq_zero_of_dvd i (hrel.dvd_of_dvd_mul_left ⟨_, hi⟩)
  have hA := eq_C_of_pderiv (za 0 e0) (za 1 e1)
  have hB := eq_C_of_pderiv (zb 0 e0) (zb 1 e1)
  have hβ : b'.coeff 0 ≠ 0 := by
    intro h; apply hb'; rw [hB, h, map_zero]
  refine ⟨a'.coeff 0 / b'.coeff 0, ?_⟩
  rw [hA, hB]
  simp only [coeff_C, ite_true]
  rw [mul_left_comm, ← map_mul, div_mul_cancel₀ _ hβ]

/-- **B-0.** `f` homogeneous of weight `n > 0`, `g = a / b` homogeneous of weight `0` with
`{f, g} = 0` (i.e. `b {f,a} = a {f,b}`) ⇒ `g ∈ ℂ` (i.e. `a = c b`). -/
theorem B0 {ρ σ : ℕ} (hρ : 0 < ρ) (hσ : 0 < σ) {f a b : Pol} {n m : ℕ}
    (hf : IsWeightedHomogeneous (wt ρ σ) f n) (hn : 0 < n) (hf0 : f ≠ 0)
    (ha : IsWeightedHomogeneous (wt ρ σ) a m) (hb : IsWeightedHomogeneous (wt ρ σ) b m)
    (hb0 : b ≠ 0) (h : b * pb f a = a * pb f b) : ∃ c : ℂ, a = C c * b := by
  rw [hom_wt_iff, hom_iff_E] at hf ha hb
  simp only [E] at hf ha hb
  simp only [pb] at h
  set Dt := b * pderiv 0 a - a * pderiv 0 b
  set Dx := b * pderiv 1 a - a * pderiv 1 b
  have hE : C (ρ : ℂ) * X 0 * Dt + C (σ : ℂ) * X 1 * Dx = 0 := by
    simp only [Dt, Dx]; linear_combination b * ha - a * hb
  have hP : pderiv 1 f * Dt - pderiv 0 f * Dx = 0 := by
    simp only [Dt, Dx]; linear_combination h
  have hn' : (C ((n : ℤ) : ℂ) : Pol) * f ≠ 0 := by
    refine mul_ne_zero ?_ hf0
    rw [Ne, C_eq_zero]; exact_mod_cast hn.ne'
  have ht : C ((n : ℤ) : ℂ) * f * Dt = 0 := by
    linear_combination (-Dt) * hf + pderiv 0 f * hE + C (σ : ℂ) * X 1 * hP
  have hx : C ((n : ℤ) : ℂ) * f * Dx = 0 := by
    linear_combination (-Dx) * hf + pderiv 1 f * hE - C (ρ : ℂ) * X 0 * hP
  have ht' := (mul_eq_zero.mp ht).resolve_left hn'
  have hx' := (mul_eq_zero.mp hx).resolve_left hn'
  exact prop_of_wronskian hb0 (sub_eq_zero.mp ht') (sub_eq_zero.mp hx')

/-- **B-0, consequence.** Two Poisson-commuting nonzero homogeneous polynomials of positive weight
are constant multiples of powers of one homogeneous polynomial `R` of positive weight. -/
theorem B0_pow {ρ σ : ℕ} (hρ : 0 < ρ) (hσ : 0 < σ) {f u : Pol} {nf nu : ℕ}
    (hf : IsWeightedHomogeneous (wt ρ σ) f nf) (hnf : 0 < nf) (hf0 : f ≠ 0)
    (hu : IsWeightedHomogeneous (wt ρ σ) u nu) (hnu : 0 < nu) (hu0 : u ≠ 0)
    (h : pb f u = 0) :
    ∃ (R : Pol) (r : ℕ) (c₁ c₂ : ℂ) (m k : ℕ), IsWeightedHomogeneous (wt ρ σ) R r ∧ 0 < r ∧
      c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ 0 < m ∧ 0 < k ∧ f = C c₁ * R ^ m ∧ u = C c₂ * R ^ k := by
  classical
  let _ : StrongNormalizationMonoid Pol := UniqueFactorizationMonoid.strongNormalizationMonoid
  have hpbpow : ∀ (x : Pol) (j : ℕ), pb f (x ^ j) = C (j : ℂ) * x ^ (j - 1) * pb f x := by
    intro x j; simp only [pb, pderiv_pow]; simp only [map_natCast]; ring
  have ha : IsWeightedHomogeneous (wt ρ σ) (f ^ nu) (nf * nu) := by
    have := hf.pow nu; rwa [smul_eq_mul, mul_comm] at this
  have hb : IsWeightedHomogeneous (wt ρ σ) (u ^ nf) (nf * nu) := by
    have := hu.pow nf; rwa [smul_eq_mul] at this
  obtain ⟨c, hc⟩ := B0 hρ hσ hf hnf hf0 ha hb (pow_ne_zero _ hu0) (by
    rw [hpbpow, hpbpow, pb_self, h]; ring)
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero, zero_mul] at hc; exact pow_ne_zero _ hf0 hc
  have hCc : (C c : Pol) ≠ 0 := by rwa [Ne, C_eq_zero]
  -- normalized factors: `nu • A = nf • B`
  have hAB : nu • normalizedFactors f = nf • normalizedFactors u := by
    have := congrArg normalizedFactors hc
    rwa [normalizedFactors_pow, normalizedFactors_mul hCc (pow_ne_zero _ hu0),
      normalizedFactors_of_isUnit ((isUnit_iff_ne_zero.mpr hc0).map C), zero_add,
      normalizedFactors_pow] at this
  set A := normalizedFactors f
  set B := normalizedFactors u
  set d := Nat.gcd nu nf with hd
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ hnu
  set p' := nu / d
  set q' := nf / d
  have hnu' : nu = d * p' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left nu nf)).symm
  have hnf' : nf = d * q' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right nu nf)).symm
  have hcop : Nat.Coprime p' q' := Nat.coprime_div_gcd_div_gcd hd0
  have hp' : 0 < p' := Nat.pos_of_ne_zero (by rintro h0; rw [h0, mul_zero] at hnu'; omega)
  have hq' : 0 < q' := Nat.pos_of_ne_zero (by rintro h0; rw [h0, mul_zero] at hnf'; omega)
  have hcount : ∀ π, p' * A.count π = q' * B.count π := by
    intro π
    have := congrArg (Multiset.count π) hAB
    rw [Multiset.count_nsmul, Multiset.count_nsmul, hnu', hnf', mul_assoc, mul_assoc] at this
    exact Nat.eq_of_mul_eq_mul_left hd0 this
  have hqdvd : ∀ π, q' ∣ A.count π := fun π =>
    hcop.symm.dvd_of_dvd_mul_left ⟨_, hcount π⟩
  -- `M` with `A = q' • M`, `B = p' • M`
  let M : Multiset Pol := ∑ π ∈ A.toFinset, (A.count π / q') • ({π} : Multiset Pol)
  have hM : ∀ π, M.count π = A.count π / q' := by
    intro π
    simp only [M, Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Multiset.mem_toFinset]
    split_ifs with hπ
    · rfl
    · rw [Multiset.count_eq_zero.mpr hπ, Nat.zero_div]
  have hA : A = q' • M := by
    ext π; rw [Multiset.count_nsmul, hM, Nat.mul_div_cancel' (hqdvd π)]
  have hB : B = p' • M := by
    ext π
    rw [Multiset.count_nsmul, hM]
    obtain ⟨t, ht⟩ := hqdvd π
    have := hcount π
    rw [ht] at this ⊢
    rw [Nat.mul_div_cancel_left _ hq'] 
    have : q' * (p' * t) = q' * B.count π := by rw [← this]; ring
    exact (Nat.eq_of_mul_eq_mul_left hq' this).symm
  set R := M.prod
  have hassoc : ∀ (x : Pol) (j : ℕ), x ≠ 0 → normalizedFactors x = j • M →
      ∃ c' : ℂ, c' ≠ 0 ∧ x = C c' * R ^ j := by
    intro x j hx hxM
    obtain ⟨v, hv⟩ := prod_normalizedFactors hx
    rw [hxM, Multiset.prod_nsmul] at hv
    obtain ⟨r, hr, hrv⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp v.isUnit
    exact ⟨r, hr.ne_zero, by rw [← hv, hrv, mul_comm]⟩
  obtain ⟨c₁, hc₁, hf'⟩ := hassoc f q' hf0 hA
  obtain ⟨c₂, hc₂, hu'⟩ := hassoc u p' hu0 hB
  -- `R` is homogeneous of positive weight
  have hR0 : R ≠ 0 := by rintro h0; rw [h0, zero_pow hq'.ne', mul_zero] at hf'; exact hf0 hf'
  have hRq : HZ ρ σ (R ^ q') nf := by
    have e : R ^ q' = C c₁⁻¹ * f := by
      rw [hf', ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₁, map_one, one_mul]
    rw [e]; exact ((hom_wt_iff ρ σ).mp hf).C_mul _
  obtain ⟨j, hj⟩ : ∃ j, q' = j + 1 := ⟨q' - 1, by omega⟩
  have hER : E ρ σ R = C ((nf : ℂ) / (j + 1 : ℕ)) * R := by
    have h1 := (hom_iff_E ρ σ).mp hRq
    rw [hj, E_pow_succ] at h1
    have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have : R ^ j * (C ((j + 1 : ℕ) : ℂ) * (E ρ σ R - C ((nf : ℂ) / (j + 1 : ℕ)) * R)) = 0 := by
      rw [mul_sub, ← mul_assoc (C _) (C _), ← map_mul, mul_div_cancel₀ _ hj1]
      push_cast at h1 ⊢
      linear_combination h1
    rcases mul_eq_zero.mp this with h2 | h2
    · exact absurd h2 (pow_ne_zero j hR0)
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd (C_eq_zero.mp h3) hj1
      · exact sub_eq_zero.mp h3
  obtain ⟨r, hr⟩ := hom_of_E_eq_mul ρ σ hR0 hER
  have hrq : (q' : ℤ) * r = nf := by
    have h1 : HZ ρ σ (R ^ q') (q' • r) := hr.pow q'
    rw [nsmul_eq_mul] at h1
    exact h1.inj_right (pow_ne_zero _ hR0) hRq
  have hr0 : 0 < r := by
    have : (0 : ℤ) < q' * r := by rw [hrq]; exact_mod_cast hnf
    exact pos_of_mul_pos_right this (by positivity)
  refine ⟨R, r.toNat, c₁, c₂, q', p', ?_, by omega, hc₁, hc₂, hq', hp', hf', hu'⟩
  rw [hom_wt_iff, Int.toNat_of_nonneg hr0.le]
  exact hr

end DC1.Poisson
