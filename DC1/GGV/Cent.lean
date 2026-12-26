import DC1.GGV.Supp

/-!
# Polynomial facts used by the assembly

* `cent_mono`: the weighted-homogeneous centraliser of a monomial `μ t^p ξ^q` consists of monomials
  `t^a ξ^b` with `q a = p b` (GGV Rem. 6.1 / Lemma 6.2(6) in the form needed here);
* `coeff_shape`, `coeff_shape'`: `c t^e (ξ+βt^k)^J` has a monomial with `ξ`-exponent `0`, and
  `c ξ^e (t+βξ^k)^J` one with `t`-exponent `0`.
-/

noncomputable section

namespace DC1.GGV

open DC1.Poisson MvPolynomial

theorem mono_eq (c : ℂ) (a b : ℕ) :
    C c * tP ^ a * ξP ^ b = monomial (Finsupp.single 0 a + Finsupp.single 1 b) c := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul, mul_one, mul_one]

theorem coeff_mono (c : ℂ) (a b : ℕ) (u : Fin 2 →₀ ℕ) :
    (C c * tP ^ a * ξP ^ b).coeff u =
      if Finsupp.single 0 a + Finsupp.single 1 b = u then c else 0 := by
  rw [mono_eq]; simp only [MvPolynomial.coeff_monomial]

theorem eq_single (u : Fin 2 →₀ ℕ) : u = Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1) := by
  ext k; fin_cases k <;> simp

theorem support_mono {c : ℂ} (hc : c ≠ 0) (a b : ℕ) {u : Fin 2 →₀ ℕ}
    (hu : u ∈ (C c * tP ^ a * ξP ^ b).support) : u 0 = a ∧ u 1 = b := by
  rw [mem_support_iff] at hu; simp only [coeff_mono] at hu
  split_ifs at hu with h
  · subst h; simp
  · exact absurd rfl hu

theorem mono_mem_support {c : ℂ} (hc : c ≠ 0) (a b : ℕ) :
    Finsupp.single 0 a + Finsupp.single 1 b ∈ (C c * tP ^ a * ξP ^ b).support := by
  rw [mem_support_iff]; simp only [coeff_mono, if_pos]; exact hc

theorem X_mul_pderiv_mono (i : Fin 2) (μ : ℂ) (p q : ℕ) :
    X i * pderiv i (C μ * tP ^ p * ξP ^ q) =
      C ((if i = 0 then p else q : ℕ) : ℂ) * (C μ * tP ^ p * ξP ^ q) := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, map_mul, Derivation.leibniz, pderiv_C,
      smul_zero, add_zero, smul_eq_mul, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      Derivation.leibniz_pow, pderiv_X_self, nsmul_eq_mul]
    rcases p with _ | p
    · simp
    · simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, pow_succ, map_add, map_one, map_natCast]
      ring
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, map_mul, Derivation.leibniz,
      pderiv_C, smul_zero, add_zero, smul_eq_mul, pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      Derivation.leibniz_pow, pderiv_X_self, nsmul_eq_mul]
    rcases q with _ | q
    · simp
    · simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, pow_succ, map_add, map_one, map_natCast]
      ring

theorem cent_mono {ρ σ : ℕ} (hρ : 1 ≤ ρ) (hσ : 1 ≤ σ) {μ : ℂ} (hμ : μ ≠ 0) {p q : ℕ}
    (hpq : p ≠ 0 ∨ q ≠ 0) {g : Pol} {w : ℕ} (hg : IsWeightedHomogeneous (wt ρ σ) g w)
    (hg0 : g ≠ 0) (h : pb (C μ * tP ^ p * ξP ^ q) g = 0) :
    ∃ (c : ℂ) (a b : ℕ), c ≠ 0 ∧ g = C c * tP ^ a * ξP ^ b ∧ q * a = p * b ∧ ρ * a + σ * b = w := by
  classical
  set f := C μ * tP ^ p * ξP ^ q
  have hf0 : f ≠ 0 := by
    rw [show f = _ from mono_eq μ p q]; exact (monomial_eq_zero).not.mpr hμ
  have hid : X 0 * X 1 * pb f g =
      f * (C (q : ℂ) * (X 0 * pderiv 0 g) - C (p : ℂ) * (X 1 * pderiv 1 g)) := by
    have e0 := X_mul_pderiv_mono 0 μ p q
    have e1 := X_mul_pderiv_mono 1 μ p q
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at e0 e1
    simp only [pb]
    linear_combination (X 0 * pderiv 0 g) * e1 - (X 1 * pderiv 1 g) * e0
  rw [h, mul_zero] at hid
  have hz : C (q : ℂ) * (X 0 * pderiv 0 g) - C (p : ℂ) * (X 1 * pderiv 1 g) = 0 :=
    (mul_eq_zero.mp hid.symm).resolve_left hf0
  have hrel : ∀ u ∈ g.support, q * u 0 = p * u 1 := by
    intro u hu
    have := congrArg (coeff u) hz
    simp only [coeff_sub, coeff_C_mul, coeff_X_mul_pderiv] at this
    have hc0 : coeff u (0 : Pol) = 0 := rfl
    rw [hc0] at this
    have h2 : ((q * u 0 : ℕ) : ℂ) = ((p * u 1 : ℕ) : ℂ) := by
      push_cast
      have hu' := mem_support_iff.mp hu
      apply mul_right_cancel₀ hu'
      linear_combination this
    exact_mod_cast h2
  have hwt : ∀ u ∈ g.support, ρ * u 0 + σ * u 1 = w := by
    intro u hu
    have := hg (mem_support_iff.mp hu)
    rwa [weight_wt] at this
  have huniq : ∀ u ∈ g.support, ∀ v ∈ g.support, u = v := by
    intro u hu v hv
    have r1 := hrel u hu; have r2 := hrel v hv
    have w1 := hwt u hu; have w2 := hwt v hv
    have hpos : (0 : ℤ) < ρ * p + σ * q := by
      rcases hpq with h' | h'
      · have : (1 : ℤ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h'
        have : (1 : ℤ) ≤ ρ := by exact_mod_cast hρ
        nlinarith
      · have : (1 : ℤ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h'
        have : (1 : ℤ) ≤ σ := by exact_mod_cast hσ
        nlinarith
    have r1' : (q : ℤ) * u 0 = p * u 1 := by exact_mod_cast r1
    have r2' : (q : ℤ) * v 0 = p * v 1 := by exact_mod_cast r2
    have w1' : (ρ : ℤ) * u 0 + σ * u 1 = w := by exact_mod_cast w1
    have w2' : (ρ : ℤ) * v 0 + σ * v 1 = w := by exact_mod_cast w2
    have d0 : ((ρ : ℤ) * p + σ * q) * ((u 0 : ℤ) - v 0) = 0 := by
      linear_combination (p : ℤ) * (w1' - w2') + (σ : ℤ) * (r1' - r2')
    have d1 : ((ρ : ℤ) * p + σ * q) * ((u 1 : ℤ) - v 1) = 0 := by
      linear_combination (q : ℤ) * (w1' - w2') - (ρ : ℤ) * (r1' - r2')
    have e0 : u 0 = v 0 := by
      have := (mul_eq_zero.mp d0).resolve_left hpos.ne'; omega
    have e1 : u 1 = v 1 := by
      have := (mul_eq_zero.mp d1).resolve_left hpos.ne'; omega
    rw [eq_single u, eq_single v, e0, e1]
  obtain ⟨u, hu⟩ : ∃ u, u ∈ g.support := by
    by_contra hne; push Not at hne
    exact hg0 (by ext v; by_contra h'; exact hne v (mem_support_iff.mpr h'))
  refine ⟨g.coeff u, u 0, u 1, mem_support_iff.mp hu, ?_, hrel u hu, hwt u hu⟩
  ext v
  simp only [coeff_mono]; rw [← eq_single]
  split_ifs with h'
  · rw [h']
  · by_contra hv
    exact h' (huniq u hu v (mem_support_iff.mpr hv))

/-! ## Monomials with a vanishing exponent -/

theorem coeff_shape {c β : ℂ} (hc : c ≠ 0) (hβ : β ≠ 0) (e k J : ℕ) :
    Finsupp.single 0 (e + k * J) ∈ (C c * tP ^ e * (ξP + C β * tP ^ k) ^ J).support := by
  have h := coeff_coeff_ιQ (C c * tP ^ e * (ξP + C β * tP ^ k) ^ J) (e + k * J) 0
  rw [Finsupp.single_zero, add_zero] at h
  rw [mem_support_iff]
  intro h0
  have h1 := h.trans h0
  revert h1
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp only [map_mul, map_pow, map_add, ιQ_tP, ιQ_ξP]
  rw [show ιQ (C c) = Polynomial.C (Polynomial.C c) by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl,
    show ιQ (C β) = Polynomial.C (Polynomial.C β) by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, zero_add, mul_pow, ← pow_mul]
  rw [mul_assoc, mul_comm (Polynomial.X ^ e), mul_assoc, ← pow_add, ← mul_assoc,
    ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, if_pos (by ring)]
  exact mul_ne_zero hc (pow_ne_zero _ hβ)

theorem coeff_shape' {c β : ℂ} (hc : c ≠ 0) (hβ : β ≠ 0) (e k J : ℕ) :
    Finsupp.single 1 (e + k * J) ∈ (C c * ξP ^ e * (tP + C β * ξP ^ k) ^ J).support := by
  have e1 : C c * ξP ^ e * (tP + C β * ξP ^ k) ^ J =
      rename DC1.GGVB.sw (C c * tP ^ e * (ξP + C β * tP ^ k) ^ J) := by
    simp [DC1.GGVB.sw, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [e1, mem_support_iff, DC1.GGVB.coeff_rename_sw, Finsupp.mapDomain_single]
  have := coeff_shape hc hβ e k J
  rw [mem_support_iff] at this
  simpa [DC1.GGVB.sw] using this

end DC1.GGV
