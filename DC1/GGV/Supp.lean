import DC1.GGV.Degen
import DC1.GGV.Handed

/-!
# The finite support set `T(L)` and its faces

`T(L) = {(deg ℓ_j, j)}` for `L = Σ ℓ_j ∂^j`. The face of `T(L)` in direction `(ρ,σ)` is the
support of the leading form (`face_of_supp`, `supp_of_face`). A box `T ⊂ (−∞,a]×(−∞,b]` with
corner `(a,b) ∈ T` gives `v_{ρ,σ} = ρa + σb` (`vR_box`) and `SubrectD` (`subrectD_box`).
-/

noncomputable section

namespace DC1.GGV

open DC1.Found DC1.Poisson AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity MvPolynomial

variable {ρ σ : ℕ}

/-- `T(L)`. -/
def Tset (L : Rt) : Finset (ℤ × ℤ) :=
  (coeffs L).support.image (fun j => (intDeg ((coeffs L).coeff j), (j : ℤ)))

theorem mem_Tset {L : Rt} {p : ℤ × ℤ} :
    p ∈ Tset L ↔ ∃ j ∈ (coeffs L).support, p = (intDeg ((coeffs L).coeff j), (j : ℤ)) := by
  rw [Tset, Finset.mem_image]
  exact ⟨fun ⟨j, hj, e⟩ => ⟨j, hj, e.symm⟩, fun ⟨j, hj, e⟩ => ⟨j, hj, e.symm⟩⟩

theorem Tset_le {L : Rt} {p : ℤ × ℤ} (hp : p ∈ Tset L) (ρ σ : ℕ) :
    (ρ : ℤ) * p.1 + σ * p.2 ≤ vR ρ σ L := by
  obtain ⟨j, hj, rfl⟩ := mem_Tset.mp hp
  exact le_vR' hj

theorem Tset_top {L : Rt} (hL : L ≠ 0) (ρ σ : ℕ) :
    ∃ p ∈ Tset L, (ρ : ℤ) * p.1 + σ * p.2 = vR ρ σ L := by
  obtain ⟨n, hn, hv, -⟩ := exists_top (ρ := ρ) (σ := σ) hL
  exact ⟨_, mem_Tset.mpr ⟨n, hn, rfl⟩, hv⟩

theorem mem_Tset_of_coeff {L : Rt} {j : ℕ} (h : (coeffs L).coeff j ≠ 0) :
    (intDeg ((coeffs L).coeff j), (j : ℤ)) ∈ Tset L :=
  mem_Tset.mpr ⟨j, Polynomial.mem_support_iff.mpr h, rfl⟩

/-- Coefficients of a leading form, read off from a polynomial preimage. -/
theorem symb_coeff_poly (hρ : 1 ≤ ρ) {L : Rt} {g : Pol} (hg : ιP g = ℓR ρ σ L) (j : ℕ)
    (hne : (ιP g).coeff j ≠ 0) :
    ∃ k : ℤ, 0 ≤ k ∧ (coeffs L).coeff j ≠ 0 ∧ intDeg ((coeffs L).coeff j) = k ∧
      (ρ : ℤ) * k + σ * j = vR ρ σ L ∧
      (ιQ g).coeff j = Polynomial.C (lcInf ((coeffs L).coeff j)) * Polynomial.X ^ k.toNat := by
  have hc := hg ▸ hne
  rw [ℓR, coeff_symbK hρ] at hc
  by_cases hex : ∃ k : ℤ, (ρ : ℤ) * k + σ * j = vR ρ σ L
  · obtain ⟨k, hk⟩ := hex
    rw [symbCoeff_of hρ hk] at hc
    have htop : topC k ((coeffs L).coeff j) ≠ 0 := by
      intro h0; rw [h0, map_zero, zero_mul] at hc; exact hc rfl
    obtain ⟨hc0, hdeg⟩ := topC_ne_zero_iff.mp htop
    have e : (ιP g).coeff j = algebraMap ℂ Kt (topC k ((coeffs L).coeff j)) * tpow k := by
      rw [hg, ℓR, coeff_symbK hρ, symbCoeff_of hρ hk]
    rw [coeff_ιP] at e hne
    have hp : (ιQ g).coeff j ≠ 0 := by
      intro h0; rw [h0, map_zero] at hne; exact hne rfl
    obtain ⟨hk0, hpk⟩ := poly_eq_monomial hp e
    refine ⟨k, hk0, hc0, hdeg, hk, ?_⟩
    rw [hpk, ← hdeg, topC_self hc0]
  · rw [symbCoeff_of_not hex] at hc; exact absurd rfl hc

theorem face_of_supp (hρ : 1 ≤ ρ) {L : Rt} {g : Pol} (hg : ιP g = ℓR ρ σ L) {u : Fin 2 →₀ ℕ}
    (hu : u ∈ g.support) :
    ((u 0 : ℤ), (u 1 : ℤ)) ∈ Tset L ∧ intDeg ((coeffs L).coeff (u 1)) = u 0 ∧
      (ρ : ℤ) * u 0 + σ * u 1 = vR ρ σ L := by
  have hu' : u = Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1) := by
    ext k; fin_cases k <;> simp
  have hpi : ((ιQ g).coeff (u 1)).coeff (u 0) ≠ 0 := by
    rw [coeff_coeff_ιQ, ← hu']; exact mem_support_iff.mp hu
  have hne : (ιP g).coeff (u 1) ≠ 0 := by
    rw [coeff_ιP]; intro h0
    apply hpi
    rw [show (ιQ g).coeff (u 1) = 0 from IsFractionRing.injective (Polynomial ℂ) Kt
      (by rw [h0, map_zero]), Polynomial.coeff_zero]
  obtain ⟨k, hk0, hc0, hdeg, hk, hq⟩ := symb_coeff_poly hρ hg (u 1) hne
  have hku : u 0 = k.toNat := by
    by_contra hne'
    apply hpi
    rw [hq, Polynomial.coeff_C_mul_X_pow, if_neg hne']
  have hk' : (k : ℤ) = u 0 := by rw [hku, Int.toNat_of_nonneg hk0]
  refine ⟨?_, by rw [hdeg, hk'], by rw [← hk', hk]⟩
  have := mem_Tset_of_coeff hc0
  rwa [hdeg, hk'] at this

theorem supp_of_face (hρ : 1 ≤ ρ) {L : Rt} {g : Pol} (hg : ιP g = ℓR ρ σ L) {j : ℕ}
    (hj : (coeffs L).coeff j ≠ 0) (hw : (ρ : ℤ) * intDeg ((coeffs L).coeff j) + σ * j = vR ρ σ L) :
    0 ≤ intDeg ((coeffs L).coeff j) ∧
      g.coeff (Finsupp.single 0 (intDeg ((coeffs L).coeff j)).toNat + Finsupp.single 1 j) ≠ 0 := by
  have hne : (ιP g).coeff j ≠ 0 := by
    rw [hg, ℓR, coeff_symbK hρ, symbCoeff_of hρ hw, topC_self hj]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap ℂ Kt).injective).mpr (lcInf_ne_zero hj))
      (tpow_ne_zero _)
  obtain ⟨k, hk0, -, hdeg, -, hq⟩ := symb_coeff_poly hρ hg j hne
  refine ⟨hdeg ▸ hk0, ?_⟩
  rw [← coeff_coeff_ιQ, hq, hdeg, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  exact lcInf_ne_zero hj

/-! ## Boxes -/

theorem vR_box {L : Rt} {a b : ℤ} (hab : (a, b) ∈ Tset L)
    (hbox : ∀ p ∈ Tset L, p.1 ≤ a ∧ p.2 ≤ b) (ρ σ : ℕ) : vR ρ σ L = ρ * a + σ * b := by
  apply vR_eq_of
  · intro j hj
    have := hbox _ (mem_Tset.mpr ⟨j, hj, rfl⟩)
    simp only at this
    have h1 : (ρ : ℤ) * intDeg ((coeffs L).coeff j) ≤ ρ * a :=
      mul_le_mul_of_nonneg_left this.1 (by positivity)
    have h2 : (σ : ℤ) * j ≤ σ * b := mul_le_mul_of_nonneg_left this.2 (by positivity)
    linarith
  · obtain ⟨j, hj, e⟩ := mem_Tset.mp hab
    simp only [Prod.mk.injEq] at e
    exact ⟨j, hj, by rw [← e.1, ← e.2]⟩

theorem Tset_ne_zero {L : Rt} {p : ℤ × ℤ} (hp : p ∈ Tset L) : L ≠ 0 := by
  rintro rfl
  obtain ⟨j, hj, -⟩ := mem_Tset.mp hp
  rw [coeffs_zero', Polynomial.support_zero] at hj
  exact Finset.notMem_empty _ hj

theorem subrectD_box {L : Rt} {a b : ℕ} (hab : ((a : ℤ), (b : ℤ)) ∈ Tset L)
    (hbox : ∀ p ∈ Tset L, p.1 ≤ a ∧ p.2 ≤ b) : SubrectD (ιR L) a b := by
  have hL := Tset_ne_zero hab
  refine ⟨?_, ?_, 0, fun N _ => ?_⟩
  · rw [vD_ιR 0 1 hL, vR_box hab hbox]; simp
  · rw [vD_ιR 1 0 hL, vR_box hab hbox]; simp
  · rw [vD_ιR 1 N hL, vR_box hab hbox]; simp

end DC1.GGV
