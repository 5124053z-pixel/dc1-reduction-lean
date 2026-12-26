import DC1.GGV.Cent

/-!
# States of the GGV argument

`Good x ψ y Pt Qt`: `y` is realised, `Pt, Qt ∈ ℂ(t)[∂]` represent `y.P, y.Q`, `N y = N x`, and
`y.P, y.Q` are conjugate to `ψ(x.P), ψ(x.Q)`. `good_step` applies a further automorphism and
re-realises. `pb_zero`: the leading forms of `P, Q` Poisson-commute (B-1 with the non-degeneracy
`nondeg`).
-/

noncomputable section

namespace DC1.GGV

open DC1.Found DC1.Poisson AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity MvPolynomial

structure Good (x : CElt) (ψ : A ≃ₐ[ℂ] A) (y : CElt) (Pt Qt : Rt) : Prop where
  real : y.Realised
  hP : ιR Pt = y.P
  hQ : ιR Qt = y.Q
  hN : y.N = x.N
  conj : ∃ κ : 𝒟ˣ, y.P = κ * extAut ψ x.P * (κ⁻¹ : 𝒟ˣ) ∧ y.Q = κ * extAut ψ x.Q * (κ⁻¹ : 𝒟ˣ)

theorem good_init (x : CElt) : ∃ y Pt Qt, Good x AlgEquiv.refl y Pt Qt := by
  obtain ⟨κ, Pt, Qt, hr, hP, hQ, eP, eQ⟩ := realise x
  refine ⟨_, Pt, Qt, ⟨hr, hP, hQ, form_N _ _ _, κ, ?_, ?_⟩⟩
  · rw [eP, extAut_refl]; rfl
  · rw [eQ, extAut_refl]; rfl

theorem good_step {x : CElt} {ψ : A ≃ₐ[ℂ] A} {y : CElt} {Pt Qt : Rt} (h : Good x ψ y Pt Qt)
    (φ : A ≃ₐ[ℂ] A) : ∃ (y' : CElt) (Pt' Qt' : Rt) (κ : 𝒟ˣ), Good x (ψ.trans φ) y' Pt' Qt' ∧
      ιR Pt' = κ * extAut φ (ιR Pt) * (κ⁻¹ : 𝒟ˣ) ∧ ιR Qt' = κ * extAut φ (ιR Qt) * (κ⁻¹ : 𝒟ˣ) := by
  obtain ⟨κ, Pt', Qt', hr, hP', hQ', eP, eQ⟩ := realise (y.form φ 1)
  obtain ⟨κ₀, h0P, h0Q⟩ := h.conj
  refine ⟨_, Pt', Qt', κ, ⟨hr, hP', hQ', by rw [form_N, form_N, h.hN],
    κ * Units.map (extAut φ).toMonoidHom κ₀, ?_, ?_⟩, ?_, ?_⟩
  · rw [eP, CElt.form_P, h0P, extAut_trans]; simp [mul_assoc]
  · rw [eQ, CElt.form_Q, h0Q, extAut_trans]; simp [mul_assoc]
  · rw [hP', eP, CElt.form_P, h.hP]; simp
  · rw [hQ', eQ, CElt.form_Q, h.hQ]; simp

theorem Good.Pt_ne {x : CElt} {ψ : A ≃ₐ[ℂ] A} {y : CElt} {Pt Qt : Rt} (h : Good x ψ y Pt Qt) :
    Pt ≠ 0 := by
  rintro rfl; have := h.hP; rw [map_zero] at this; exact y.P_ne_zero this.symm

theorem Good.Qt_ne {x : CElt} {ψ : A ≃ₐ[ℂ] A} {y : CElt} {Pt Qt : Rt} (h : Good x ψ y Pt Qt) :
    Qt ≠ 0 := by
  rintro rfl; have := h.hQ; rw [map_zero] at this; exact y.Q_ne_zero this.symm

theorem Good.key {x : CElt} {ψ : A ≃ₐ[ℂ] A} {y : CElt} {Pt Qt : Rt} (h : Good x ψ y Pt Qt) :
    y.key = toLex (x.N, vR 1 1 Pt + vR 1 1 Qt) := by
  rw [CElt.key, h.hN, ← h.hP, ← h.hQ, vD_ιR 1 1 h.Pt_ne, vD_ιR 1 1 h.Qt_ne]

/-- A step by an automorphism preserving `v_{1,1}` keeps the key. -/
theorem good_step_key {x : CElt} {ψ : A ≃ₐ[ℂ] A} {y : CElt} {Pt Qt : Rt} (h : Good x ψ y Pt Qt)
    (φ : A ≃ₐ[ℂ] A) (hφ : ∀ z : 𝒟, z ≠ 0 → vD 1 1 (extAut φ z) = vD 1 1 z) :
    ∃ (y' : CElt) (Pt' Qt' : Rt) (κ : 𝒟ˣ), Good x (ψ.trans φ) y' Pt' Qt' ∧
      ιR Pt' = κ * extAut φ (ιR Pt) * (κ⁻¹ : 𝒟ˣ) ∧ ιR Qt' = κ * extAut φ (ιR Qt) * (κ⁻¹ : 𝒟ˣ) ∧
      y'.key = y.key := by
  obtain ⟨y', Pt', Qt', κ, hg, eP, eQ⟩ := good_step h φ
  refine ⟨y', Pt', Qt', κ, hg, eP, eQ, ?_⟩
  rw [hg.key, h.key, ← vD_ιR 1 1 hg.Pt_ne, ← vD_ιR 1 1 hg.Qt_ne, ← vD_ιR 1 1 h.Pt_ne,
    ← vD_ιR 1 1 h.Qt_ne, eP, eQ, vD_conj _ _ _ ((map_ne_zero_iff _ (extAut_bijective φ).1).mpr
      (ιR_ne_zero' h.Pt_ne)), vD_conj _ _ _ ((map_ne_zero_iff _ (extAut_bijective φ).1).mpr
      (ιR_ne_zero' h.Qt_ne)), hφ _ (ιR_ne_zero' h.Pt_ne), hφ _ (ιR_ne_zero' h.Qt_ne)]

/-! ## B-1 consequence -/

theorem symbK_one {ρ σ : ℕ} (hρ : 1 ≤ ρ) {m : ℤ} (hm : m ≠ 0) :
    symbK ρ σ m (Polynomial.C (1 : Kt)) = 0 := by
  ext j
  rw [coeff_symbK hρ, Polynomial.coeff_C, Polynomial.coeff_zero]
  split_ifs with hj
  · subst hj
    by_cases hex : ∃ k : ℤ, (ρ : ℤ) * k + σ * (0 : ℕ) = m
    · obtain ⟨k, hk⟩ := hex
      rw [symbCoeff_of hρ hk]
      have : topC k (1 : Kt) = 0 := by
        by_contra h0
        obtain ⟨-, hd⟩ := topC_ne_zero_iff.mp h0
        have h1 : intDeg (1 : Kt) = 0 := by simp [intDeg]
        rw [h1] at hd; subst hd
        apply hm; rw [← hk]; simp
      rw [this, map_zero, zero_mul]
    · rw [symbCoeff_of_not hex]
  · by_cases hex : ∃ k : ℤ, (ρ : ℤ) * k + σ * j = m
    · obtain ⟨k, hk⟩ := hex
      rw [symbCoeff_of hρ hk, topC_zero, map_zero, zero_mul]
    · rw [symbCoeff_of_not hex]

theorem pb_zero {y : CElt} (hy : y.Realised) {Pt Qt : Rt} (hP : ιR Pt = y.P) (hQ : ιR Qt = y.Q)
    {ρ σ : ℕ} (hρ : 1 ≤ ρ) (hσ : 1 ≤ σ) {g h : Pol} (hg : ιP g = ℓR ρ σ Pt)
    (hh : ιP h = ℓR ρ σ Qt) : pb g h = 0 := by
  have hcomm : Pt * Qt - Qt * Pt = 1 := by
    apply ιR_injective; rw [map_sub, map_mul, map_mul, hP, hQ, y.comm, map_one]
  have hB := B1 (σ := σ) hρ Pt Qt
  rw [hcomm, coeffs_one', symbK_one hρ (sub_ne_zero.mpr (nondeg hy hP hQ hρ hσ))] at hB
  apply ιP_injective
  rw [ιP_pb, hg, hh, ← hB, map_zero]

/-- Polynomial leading form of `Q` (from `thm41` applied to `y.swap`). -/
theorem lead_Q {y : CElt} (hy : y.Realised) {Qt : Rt} (hQ : ιR Qt = y.Q) {ρ σ : ℕ} (hρ : 1 ≤ ρ)
    (hσ : 1 ≤ σ) : 0 < vR ρ σ Qt ∧ ∃ g : Pol, ιP g = ℓR ρ σ Qt ∧
      IsWeightedHomogeneous (wt ρ σ) g (vR ρ σ Qt).toNat ∧ g ≠ 0 := by
  have hQ0 : Qt ≠ 0 := by rintro rfl; rw [map_zero] at hQ; exact y.Q_ne_zero hQ.symm
  obtain ⟨hv, g, -, hg, hgh, -, -⟩ := thm41 hρ hσ (y.swap_realised hy) (Pt := Qt) hQ
  refine ⟨hv, g, hg, hgh, ?_⟩
  rintro rfl
  rw [map_zero] at hg
  exact ℓR_ne_zero hρ hQ0 hg.symm

end DC1.GGV
