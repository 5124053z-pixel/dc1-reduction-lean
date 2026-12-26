import DC1.GGV.Step

/-!
# The two-factor case (GGV Lemma 6.7 / Prop 6.9, with `face_step` for direction `(−1,1)`)

If `ℓ_{1,1}(P) = μ t^p ξ^q` with `p, q ≥ 1`, then `T(P)` lies in the box `[0,p] × [0,q]`
(`box_of_mono`), hence `P` is subrectangular with corner `(p,q)`. `two_factor` adds `Q`.
-/

noncomputable section

namespace DC1.GGV

open DC1.Found DC1.Poisson AlgebraicAnalysis MvPolynomial

variable {ρ σ : ℕ}

theorem mono_pt (hρ : 1 ≤ ρ) {L : Rt} {μ : ℂ} (hμ : μ ≠ 0) {a b : ℕ}
    (hl : ℓR ρ σ L = ιP (C μ * tP ^ a * ξP ^ b)) :
    ((a : ℤ), (b : ℤ)) ∈ Tset L ∧ intDeg ((coeffs L).coeff b) = a ∧
      (ρ : ℤ) * a + σ * b = vR ρ σ L := by
  have := face_of_supp hρ hl.symm (mono_mem_support hμ a b)
  simpa using this

theorem mono_face (hρ : 1 ≤ ρ) {L : Rt} {μ : ℂ} (hμ : μ ≠ 0) {a b : ℕ}
    (hl : ℓR ρ σ L = ιP (C μ * tP ^ a * ξP ^ b)) {r : ℤ × ℤ} (hr : r ∈ Tset L)
    (hw : (ρ : ℤ) * r.1 + σ * r.2 = vR ρ σ L) : r = ((a : ℤ), (b : ℤ)) := by
  obtain ⟨j, hj, rfl⟩ := mem_Tset.mp hr
  have hj0 := Polynomial.mem_support_iff.mp hj
  obtain ⟨h0, hc⟩ := supp_of_face hρ hl.symm hj0 hw
  obtain ⟨e1, e2⟩ := support_mono hμ a b (mem_support_iff.mpr hc)
  simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, if_true,
    show ((1 : Fin 2) = 0) = False by decide, show ((0 : Fin 2) = 1) = False by decide, if_false,
    add_zero, zero_add] at e1 e2
  rw [Prod.mk.injEq]
  exact ⟨by rw [← e1, Int.toNat_of_nonneg h0], by rw [e2]⟩

theorem vR_of_face {L : Rt} {a b : ℤ} (hab : (a, b) ∈ Tset L)
    (hle : ∀ p ∈ Tset L, (ρ : ℤ) * p.1 + σ * p.2 ≤ ρ * a + σ * b) :
    vR ρ σ L = ρ * a + σ * b := by
  obtain ⟨p, hp, hv⟩ := Tset_top (Tset_ne_zero hab) ρ σ
  exact le_antisymm (hv ▸ hle p hp) (Tset_le hab ρ σ)

theorem supp_pt (hρ : 1 ≤ ρ) {L : Rt} {g : Pol} (hg : ιP g = ℓR ρ σ L) {r : ℤ × ℤ}
    (hr : r ∈ Tset L) (hw : (ρ : ℤ) * r.1 + σ * r.2 = vR ρ σ L) :
    ∃ u ∈ g.support, ((u 0 : ℤ), (u 1 : ℤ)) = r := by
  obtain ⟨j, hj, rfl⟩ := mem_Tset.mp hr
  obtain ⟨h0, hc⟩ := supp_of_face hρ hg (Polynomial.mem_support_iff.mp hj) hw
  refine ⟨_, mem_support_iff.mpr hc, ?_⟩
  simp [Int.toNat_of_nonneg h0]

theorem box_of_mono {y : CElt} (hy : y.Realised) {Lt : Rt} (hL : ιR Lt = y.P) {μ : ℂ}
    (hμ : μ ≠ 0) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hl : ℓR 1 1 Lt = ιP (C μ * tP ^ p * ξP ^ q)) : SubrectD (ιR Lt) p q := by
  obtain ⟨hT, -, hv⟩ := mono_pt le_rfl hμ hl
  have hmax : ∀ r ∈ Tset Lt, r.1 + r.2 ≤ (p : ℤ) + q := by
    intro r hr; have := Tset_le hr 1 1; simp only [Nat.cast_one, one_mul] at this hv; omega
  have huniq : ∀ r ∈ Tset Lt, r.1 + r.2 = (p : ℤ) + q → r = ((p : ℤ), (q : ℤ)) := by
    intro r hr hw
    exact mono_face le_rfl hμ hl hr (by simp only [Nat.cast_one, one_mul] at hv ⊢; omega)
  apply subrectD_box hT
  intro r hr
  by_contra hc
  rw [not_and_or] at hc
  rcases hc with h1 | h2
  · obtain ⟨ρ, σ, hσ, hσρ, hle, ⟨v, hvT, hvne, hveq⟩, hface⟩ :=
      face_step' _ hT hmax huniq ⟨r, hr, lt_of_not_ge h1⟩
    have hvR := vR_of_face hT hle
    obtain ⟨-, f, F, hf, hfh, hFh, hpb⟩ := thm41 (by omega : 1 ≤ ρ) hσ hy hL
    obtain ⟨u0, hu0, e0⟩ := supp_pt (by omega) hf hT hvR.symm
    obtain ⟨u1, hu1, e1⟩ := supp_pt (by omega) hf hvT (by rw [hvR, hveq])
    have huv : u0 ≠ u1 := by intro e; apply hvne; rw [← e0, ← e1, e]
    obtain ⟨k, c, β, e, J, -, -, hc, hβ, -, hfeq⟩ := alg1k' hσ hσρ hfh hFh hpb hu0 hu1 huv
    have hs := coeff_shape' hc hβ e k J
    rw [← hfeq] at hs
    obtain ⟨hT', -, hw'⟩ := face_of_supp (by omega) hf hs
    have := hface _ hT' (by rw [hw', hvR])
    simp at this
    omega
  · obtain ⟨ρ, σ, hρ, hρσ, hle, ⟨v, hvT, hvne, hveq⟩, hface⟩ :=
      face_step _ hT hmax huniq ⟨r, hr, lt_of_not_ge h2⟩
    have hvR := vR_of_face hT hle
    obtain ⟨-, f, F, hf, hfh, hFh, hpb⟩ := thm41 hρ (by omega : 1 ≤ σ) hy hL
    obtain ⟨u0, hu0, e0⟩ := supp_pt hρ hf hT hvR.symm
    obtain ⟨u1, hu1, e1⟩ := supp_pt hρ hf hvT (by rw [hvR, hveq])
    have huv : u0 ≠ u1 := by intro e; apply hvne; rw [← e0, ← e1, e]
    obtain ⟨k, c, β, e, J, -, -, hc, hβ, -, hfeq⟩ := alg1k hρ hρσ hfh hFh hpb hu0 hu1 huv
    have hs := coeff_shape hc hβ e k J
    rw [← hfeq] at hs
    obtain ⟨hT', -, hw'⟩ := face_of_supp hρ hf hs
    have := hface _ hT' (by rw [hw', hvR])
    simp at this
    omega

theorem two_factor {y : CElt} (hy : y.Realised) {Pt Qt : Rt} (hP : ιR Pt = y.P)
    (hQ : ιR Qt = y.Q) {μ : ℂ} (hμ : μ ≠ 0) {p q : ℕ} (hp : 1 ≤ p) (hpq : p < q)
    (hl : ℓR 1 1 Pt = ιP (C μ * tP ^ p * ξP ^ q)) :
    ∃ a' b' : ℕ, SubrectD (ιR Pt) p q ∧ SubrectD (ιR Qt) a' b' ∧ 0 < a' ∧ p * b' = a' * q := by
  obtain ⟨hvQ, g, hg, hgh, hg0⟩ := lead_Q hy hQ le_rfl le_rfl
  have hpb := pb_zero hy hP hQ le_rfl le_rfl hl.symm hg
  obtain ⟨c, a', b', hc, rfl, hrel, hw⟩ :=
    cent_mono le_rfl le_rfl hμ (Or.inl (by omega)) hgh hg0 hpb
  have hpos : 0 < (vR 1 1 Qt).toNat := Int.lt_toNat.mpr (by simpa using hvQ)
  have hb : 1 ≤ b' := by
    by_contra hb0
    have hb0 : b' = 0 := by omega
    rw [hb0, mul_zero] at hrel
    have : a' = 0 := by
      rcases Nat.mul_eq_zero.mp hrel with h | h
      · omega
      · exact h
    omega
  have ha : 1 ≤ a' := by
    by_contra ha0
    have ha0 : a' = 0 := by omega
    rw [ha0, mul_zero] at hrel
    have := Nat.mul_eq_zero.mp hrel.symm
    omega
  refine ⟨a', b', box_of_mono hy hP hμ hp (by omega) hl,
    box_of_mono (y.swap_realised hy) (Lt := Qt) hQ hc ha hb hg.symm, ha, ?_⟩
  rw [mul_comm a' q]; exact hrel.symm

end DC1.GGV
