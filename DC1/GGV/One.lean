import DC1.GGV.Box

/-!
# The one-factor case (GGV Prop 6.9, case `ℓ_{1,1}(P) = μ t^m`)

If `ℓ_{1,1}(P) = μ t^m`, a face of `T(P)` in direction `(1,k)`, `k ≥ 2`, carries
`c t^e (ξ + β t^k)^J`; the shear `∂ ↦ ∂ − β t^k` lowers `v_{1,1}(P)` strictly and does not raise
`v_{1,1}(Q)`, against minimality.
-/

noncomputable section

namespace DC1.GGV

open DC1.Found DC1.Poisson AlgebraicAnalysis MvPolynomial

theorem shP_shape (β c : ℂ) (k e J : ℕ) :
    shP β k (C c * tP ^ e * (ξP + C β * tP ^ k) ^ J) = C c * tP ^ e * ξP ^ J := by
  simp [shP]

theorem shP_shape' (β c : ℂ) (k e J : ℕ) :
    shP (-β) k (C c * tP ^ e * ξP ^ J) = C c * tP ^ e * (ξP + C β * tP ^ k) ^ J := by
  simp [shP, sub_eq_add_neg]

theorem fst_le_of_le {r : ℤ × ℤ} {k : ℕ} {V : ℤ} (h0 : 0 ≤ r.2) (hk : 1 ≤ k)
    (h : (1 : ℕ) * r.1 + (k : ℤ) * r.2 ≤ V) : r.1 + r.2 ≤ V := by
  have : (r.2 : ℤ) ≤ k * r.2 := le_mul_of_one_le_left h0 (by exact_mod_cast hk)
  push_cast at h; linarith

theorem snd_nonneg {L : Rt} {r : ℤ × ℤ} (hr : r ∈ Tset L) : 0 ≤ r.2 := by
  obtain ⟨j, -, rfl⟩ := mem_Tset.mp hr; simp

theorem one_factor {x : CElt} {ψ : A ≃ₐ[ℂ] A} {y : CElt} {Pt Qt : Rt} (h : Good x ψ y Pt Qt)
    (hmin : y.IsMinimal) {μ : ℂ} (hμ : μ ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (hl : ℓR 1 1 Pt = ιP (C μ * tP ^ m * ξP ^ 0)) : False := by
  have hy := h.real
  have hP := h.hP
  have hQ := h.hQ
  have hP0 := h.Pt_ne
  have hQ0 := h.Qt_ne
  obtain ⟨hT, -, hv⟩ := mono_pt le_rfl hμ hl
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero] at hv
  have hmax : ∀ r ∈ Tset Pt, r.1 + r.2 ≤ (m : ℤ) + ((0 : ℕ) : ℤ) := by
    intro r hr; have := Tset_le hr 1 1; simp only [Nat.cast_one, one_mul] at this; push_cast; omega
  have huniq : ∀ r ∈ Tset Pt, r.1 + r.2 = (m : ℤ) + ((0 : ℕ) : ℤ) → r = ((m : ℤ), ((0 : ℕ) : ℤ)) := by
    intro r hr hw
    exact mono_face le_rfl hμ hl hr (by simp only [Nat.cast_one, one_mul]; push_cast at hw; omega)
  have hex : ∃ r ∈ Tset Pt, ((0 : ℕ) : ℤ) < r.2 := by
    have ho := degen_ord hy hP hQ
    refine ⟨_, mem_Tset_of_coeff (j := ordR Pt)
      (Polynomial.leadingCoeff_ne_zero.mpr (coeffs_ne_zero' hP0)), ?_⟩
    simp only [Nat.cast_zero, Nat.cast_pos]; omega
  obtain ⟨ρ, σ, hρ, hρσ, hle, ⟨v, hvT, hvne, hveq⟩, -⟩ := face_step _ hT hmax huniq hex
  have hvR := vR_of_face hT hle
  obtain ⟨-, f, F, hf, hfh, hFh, hpb⟩ := thm41 hρ (by omega : 1 ≤ σ) hy hP
  obtain ⟨u0, hu0, e0⟩ := supp_pt hρ hf hT hvR.symm
  obtain ⟨u1, hu1, e1⟩ := supp_pt hρ hf hvT (by rw [hvR, hveq])
  have huv : u0 ≠ u1 := by intro e; apply hvne; rw [← e0, ← e1, e]
  obtain ⟨k, -, -, -, -, -, hσk, -⟩ := alg1k hρ hρσ hfh hFh hpb hu0 hu1 huv
  subst hσk
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> omega
    · exact hk
  have hk1 : 1 ≤ k := by omega
  have hρ0 : (0 : ℤ) < ρ := by exact_mod_cast hρ
  -- the `(1,k)`-face
  have hle1 : ∀ r ∈ Tset Pt, ((1 : ℕ) : ℤ) * r.1 + (k : ℤ) * r.2 ≤ (1 : ℕ) * (m : ℤ) + k * ((0 : ℕ) : ℤ) := by
    intro r hr
    have h1 := hle r hr
    push_cast at h1 ⊢
    have e : (ρ : ℤ) * (r.1 + k * r.2) ≤ ρ * m := by linear_combination h1
    simpa using Int.le_of_mul_le_mul_left e hρ0
  have hveq1 : ((1 : ℕ) : ℤ) * v.1 + (k : ℤ) * v.2 = (1 : ℕ) * (m : ℤ) + k * ((0 : ℕ) : ℤ) := by
    push_cast at hveq ⊢
    have e : (ρ : ℤ) * (v.1 + k * v.2) = ρ * m := by linear_combination hveq
    simpa using mul_left_cancel₀ hρ0.ne' e
  have hvR1 := vR_of_face (ρ := 1) (σ := k) hT hle1
  obtain ⟨-, f2, F2, hf2, hf2h, hF2h, hpb2⟩ := thm41 le_rfl hk1 hy hP
  obtain ⟨w0, hw0, d0⟩ := supp_pt le_rfl hf2 hT hvR1.symm
  obtain ⟨w1, hw1, d1⟩ := supp_pt le_rfl hf2 hvT (by rw [hvR1, hveq1])
  have hww : w0 ≠ w1 := by intro e; apply hvne; rw [← d0, ← d1, e]
  obtain ⟨k', c, β, e, J, -, hkk, hc, hβ, hJ, hfeq⟩ :=
    alg1k le_rfl (by omega : 1 < k) hf2h hF2h hpb2 hw0 hw1 hww
  obtain rfl : k = k' := by omega
  -- the shear
  obtain ⟨y', Pt', Qt', κ, hg', eP, eQ⟩ := good_step h (shA β k)
  obtain ⟨hP0', hvk, hlk⟩ := transport_sh β κ hP0 eP hf2
  rw [hfeq, shP_shape] at hlk
  have hPlt : vR 1 1 Pt' < m := by
    obtain ⟨r, hr, hrv⟩ := Tset_top hP0' 1 1
    have h1 := Tset_le hr 1 k
    rw [hvk, hvR1] at h1
    have h0 := snd_nonneg hr
    push_cast at h1 hrv
    rw [← hrv]
    rcases (show r.2 = 0 ∨ 1 ≤ r.2 by omega) with h2 | h2
    · rw [h2] at h1 ⊢
      rcases (show r.1 < m ∨ r.1 = m by omega) with h3 | h3
      · simpa using h3
      · exfalso
        have := mono_face le_rfl hc hlk hr (by rw [hvk, hvR1, h2, h3]; push_cast; ring)
        rw [Prod.mk.injEq] at this
        omega
    · have : (2 : ℤ) * r.2 ≤ k * r.2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk2) h0
      linarith
  -- `Q` at `(1,1)`: `ℓ_{1,1}(Q) = c₁ t^{a₁}`
  obtain ⟨-, gQ, hgQ, hgQh, hgQ0⟩ := lead_Q hy hQ le_rfl le_rfl
  obtain ⟨c1, a1, b1, hc1, rfl, hrel1, -⟩ := cent_mono le_rfl le_rfl hμ (Or.inl (by omega)) hgQh
    hgQ0 (pb_zero hy hP hQ le_rfl le_rfl hl.symm hgQ)
  obtain rfl : b1 = 0 := by
    rw [zero_mul] at hrel1
    rcases Nat.mul_eq_zero.mp hrel1.symm with h' | h'
    · omega
    · exact h'
  obtain ⟨-, hdQ, hvQ⟩ := mono_pt le_rfl hc1 hgQ.symm
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, mul_zero, add_zero] at hvQ hdQ
  -- `Q` at `(1,k)`, before and after the shear
  obtain ⟨-, gk, hgk, -, -⟩ := lead_Q hy hQ le_rfl hk1
  obtain ⟨hQ0', hvkQ, hlkQ⟩ := transport_sh β κ hQ0 eQ hgk
  obtain ⟨-, gQ', hgQ', hgQ'h, hgQ'0⟩ := lead_Q hg'.real hg'.hQ le_rfl hk1
  obtain ⟨c2, a2, b2, hc2, rfl, -, -⟩ := cent_mono le_rfl hk1 hc (Or.inr (by omega)) hgQ'h hgQ'0
    (pb_zero hg'.real hg'.hP hg'.hQ le_rfl hk1 hlk.symm hgQ')
  have hsk : shP β k gk = C c2 * tP ^ a2 * ξP ^ b2 := ιP_injective (by rw [← hlkQ, hgQ'])
  have hgk' : gk = C c2 * tP ^ a2 * (ξP + C β * tP ^ k) ^ b2 := by
    have := congrArg (shP (-β) k) hsk
    rw [← AlgHom.comp_apply, shP_comp, AlgHom.id_apply, shP_shape'] at this
    exact this
  have hs := coeff_shape hc2 hβ a2 k b2
  rw [← hgk'] at hs
  obtain ⟨-, hdk, hwk⟩ := face_of_supp le_rfl hgk hs
  simp only [Finsupp.single_eq_same, Fin.isValue, ne_eq, one_ne_zero, not_false_eq_true,
    Finsupp.single_eq_of_ne, Nat.cast_one, one_mul, Nat.cast_zero, mul_zero, add_zero] at hdk hwk
  have hQk : vR 1 k Qt = a1 := by rw [← hwk, ← hdk, hdQ]
  have hQle : vR 1 1 Qt' ≤ vR 1 1 Qt := by
    obtain ⟨r, hr, hrv⟩ := Tset_top hQ0' 1 1
    have h1 := Tset_le hr 1 k
    rw [hvkQ, hQk] at h1
    have := fst_le_of_le (snd_nonneg hr) hk1 h1
    push_cast at hrv
    rw [← hrv, ← hvQ]; simpa using this
  have hkey := hmin y'
  rw [h.key, hg'.key, Prod.Lex.toLex_le_toLex] at hkey
  rcases hkey with h1 | ⟨-, h2⟩
  · exact lt_irrefl _ h1
  · simp only at h2; rw [← hv] at h2; linarith

end DC1.GGV
