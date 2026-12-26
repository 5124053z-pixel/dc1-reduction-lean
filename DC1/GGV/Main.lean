import DC1.GGV.One

/-!
# `ggv_C'`: the GGV reduction in `𝒞` (statement of `DC1.ggv_C`)

Route: realise `x`; GGV Thm 4.1 at `(1,1)` and `alg11` make `ℓ_{1,1}(P) = μ t^p ξ^q`, `p ≠ q`,
after a linear symplectic automorphism (`v_{1,1}` is unchanged, so minimality is kept); a Fourier
step puts the larger exponent on `ξ`. If both exponents are positive, `two_factor` gives the
subrectangular corners; otherwise `one_factor` contradicts minimality.
-/

noncomputable section

namespace DC1.GGV

open DC1.Found DC1.Poisson AlgebraicAnalysis MvPolynomial

theorem fourier_det : (0 : ℂ) * 0 - (-1) * 1 = 1 := by norm_num

theorem fourier_mono (μ : ℂ) (p q : ℕ) :
    linP 0 (-1) 1 0 (C μ * tP ^ p * ξP ^ q) = C (μ * (-1) ^ p) * tP ^ q * ξP ^ p := by
  simp [linP]; ring

theorem min_of_key {x y : CElt} (hx : x.IsMinimal) (h : y.key = x.key) : y.IsMinimal :=
  fun z => h ▸ hx z

/-- A linear symplectic step transporting `ℓ_{1,1}(P)` by `linP`, keeping minimality. -/
theorem lin_step {x : CElt} {ψ : A ≃ₐ[ℂ] A} {y : CElt} {Pt Qt : Rt} (h : Good x ψ y Pt Qt)
    (hmin : y.IsMinimal) {a b c d : ℂ} (hdet : a * d - b * c = 1) {f : Pol}
    (hf : ιP f = ℓR 1 1 Pt) : ∃ (ψ' : A ≃ₐ[ℂ] A) (y' : CElt) (Pt' Qt' : Rt),
      Good x ψ' y' Pt' Qt' ∧ y'.IsMinimal ∧ ℓR 1 1 Pt' = ιP (linP a b c d f) := by
  obtain ⟨y', Pt', Qt', κ, h', eP, -, hk⟩ :=
    good_step_key h (linA a b c d hdet) (fun z hz => vD_lin hdet hz)
  obtain ⟨-, -, hl⟩ := transport_lin hdet κ h.Pt_ne eP hf
  exact ⟨_, y', Pt', Qt', h', min_of_key hmin hk, hl⟩

theorem swap_step {x : CElt} {ψ : A ≃ₐ[ℂ] A} {y : CElt} {Pt Qt : Rt} (h : Good x ψ y Pt Qt)
    (hmin : y.IsMinimal) {μ : ℂ} (hμ : μ ≠ 0) {p q : ℕ}
    (hl : ℓR 1 1 Pt = ιP (C μ * tP ^ p * ξP ^ q)) : ∃ (ψ' : A ≃ₐ[ℂ] A) (y' : CElt) (Pt' Qt' : Rt)
      (μ' : ℂ), Good x ψ' y' Pt' Qt' ∧ y'.IsMinimal ∧ μ' ≠ 0 ∧
      ℓR 1 1 Pt' = ιP (C μ' * tP ^ q * ξP ^ p) := by
  obtain ⟨ψ', y', Pt', Qt', h', hmin', hl'⟩ := lin_step h hmin fourier_det hl.symm
  rw [fourier_mono] at hl'
  exact ⟨ψ', y', Pt', Qt', _, h', hmin', mul_ne_zero hμ (pow_ne_zero _ (by norm_num)), hl'⟩

theorem finish {x : CElt} {ψ : A ≃ₐ[ℂ] A} {y : CElt} {Pt Qt : Rt} (h : Good x ψ y Pt Qt)
    {μ : ℂ} (hμ : μ ≠ 0) {p q : ℕ} (hp : 1 ≤ p) (hpq : p < q)
    (hl : ℓR 1 1 Pt = ιP (C μ * tP ^ p * ξP ^ q)) :
    ∃ (ψ : A ≃ₐ[ℂ] A) (a b a' b' : ℕ), SubrectD (extAut ψ x.P) a b ∧
      SubrectD (extAut ψ x.Q) a' b' ∧ 0 < a ∧ a < b ∧ 0 < a' ∧ a * b' = a' * b := by
  obtain ⟨a', b', h1, h2, ha, hrel⟩ := two_factor h.real h.hP h.hQ hμ hp hpq hl
  obtain ⟨κ, eP, eQ⟩ := h.conj
  refine ⟨ψ, p, q, a', b', ?_, ?_, by omega, hpq, ha, hrel⟩
  · have := h1.conj κ⁻¹ (ιR_ne_zero' h.Pt_ne)
    rw [h.hP, eP] at this
    simpa [mul_assoc] using this
  · have := h2.conj κ⁻¹ (ιR_ne_zero' h.Qt_ne)
    rw [h.hQ, eQ] at this
    simpa [mul_assoc] using this

theorem ggv_C' (x : CElt) (hx : x.IsMinimal) :
    ∃ (ψ : A ≃ₐ[ℂ] A) (a b a' b' : ℕ), SubrectD (extAut ψ x.P) a b ∧
      SubrectD (extAut ψ x.Q) a' b' ∧ 0 < a ∧ a < b ∧ 0 < a' ∧ a * b' = a' * b := by
  obtain ⟨y0, Pt0, Qt0, h0⟩ := good_init x
  have hmin0 : y0.IsMinimal := by
    apply min_of_key hx
    obtain ⟨κ, eP, eQ⟩ := h0.conj
    rw [h0.key, CElt.key, ← vD_ιR 1 1 h0.Pt_ne, ← vD_ιR 1 1 h0.Qt_ne, h0.hP, h0.hQ, eP, eQ,
      extAut_refl, RingHom.id_apply, RingHom.id_apply, vD_conj _ _ _ x.P_ne_zero,
      vD_conj _ _ _ x.Q_ne_zero]
  obtain ⟨-, f, F, hf, hfh, hFh, hpb⟩ := thm41 le_rfl le_rfl h0.real h0.hP
  have hf0 : f ≠ 0 := by
    rintro rfl; rw [map_zero] at hf; exact ℓR_ne_zero le_rfl h0.Pt_ne hf.symm
  obtain ⟨a, b, c, d, μ, p, q, hdet, hμ, hpq, heq⟩ := alg11 hfh hf0 hFh hpb
  obtain ⟨ψ1, y1, Pt1, Qt1, h1, hmin1, hl1⟩ := lin_step h0 hmin0 hdet hf
  rw [linP, heq] at hl1
  rcases Nat.lt_or_gt_of_ne hpq with hlt | hgt
  · rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · subst hp0
      obtain ⟨ψ2, y2, Pt2, Qt2, μ2, h2, hmin2, hμ2, hl2⟩ := swap_step h1 hmin1 hμ hl1
      exact (one_factor h2 hmin2 hμ2 hlt hl2).elim
    · exact finish h1 hμ hp0 hlt hl1
  · rcases Nat.eq_zero_or_pos q with hq0 | hq0
    · subst hq0
      exact (one_factor h1 hmin1 hμ hgt hl1).elim
    · obtain ⟨ψ2, y2, Pt2, Qt2, μ2, h2, -, hμ2, hl2⟩ := swap_step h1 hmin1 hμ hl1
      exact finish h2 hμ2 hq0 hgt hl2

end DC1.GGV
