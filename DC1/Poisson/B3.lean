import DC1.Poisson.Basic

/-!
# Lemma `C:lem:B3` (B-3)

Proof (differs from the paper's): we show `u ∣ f g` directly, so `h = f g / u`.
Let `p` be a prime dividing `u / gcd(u, fg)`; `p` is homogeneous. Write `u = p^k S`, `f = p^m F`,
`g = p^α G` with `p ∤ S, F, G`. `{f, u} = 0` gives `p ∣ m F {p,S} - k S {p,F}`, hence
`m v(S) = k v(F)` (`euler_trick`, an algebraic replacement of the curve argument). If `k > m + α`,
`u = {f, g}` gives `p ∣ m F {p,G} - α G {p,F}`, hence `m v(G) = α v(F)`, and then
`(k - m - α) v(f) = -m (ρ + σ) ≤ 0`, impossible. So `k ≤ m + α`, contradicting the choice of `p`.
The paper's case split through B-0 (`f = λ R^m`, `u = λ' R^n`) is not needed.
-/

noncomputable section

namespace DC1.Poisson

open MvPolynomial

/-- **B-3.** `f, g` homogeneous, `v(f) > 0`, `u = {f, g} ≠ 0`, `{f, u} = 0` ⇒ there is a homogeneous
`h` of weight `ρ + σ` with `{f, h} = f`. -/
theorem B3 {ρ σ : ℕ} (hρ : 0 < ρ) (hσ : 0 < σ) {f g : Pol} {nf ng : ℕ}
    (hf : IsWeightedHomogeneous (wt ρ σ) f nf) (hnf : 0 < nf)
    (hg : IsWeightedHomogeneous (wt ρ σ) g ng)
    (hu0 : pb f g ≠ 0) (hfu : pb f (pb f g) = 0) :
    ∃ h : Pol, IsWeightedHomogeneous (wt ρ σ) h (ρ + σ) ∧ pb f h = f := by
  classical
  rw [hom_wt_iff] at hf hg
  have hf0 : f ≠ 0 := by rintro rfl; apply hu0; simp [pb]
  have hg0 : g ≠ 0 := by rintro rfl; apply hu0; simp [pb]
  have hu : HZ ρ σ (pb f g) (nf + ng - ρ - σ) := hom_pb ρ σ hf hg
  have hfg : HZ ρ σ (f * g) (nf + ng) := hf.mul hg
  have hdiv : pb f g ∣ f * g := by
    obtain ⟨a', b', c', hrel, hca, hcb⟩ :=
      UniqueFactorizationMonoid.exists_reduced_factors' (f * g) (pb f g) hu0
    by_cases hbu : IsUnit b'
    · obtain ⟨v, hv⟩ := hbu
      refine ⟨↑v⁻¹ * a', ?_⟩
      rw [← hca, ← hcb, ← hv, mul_assoc, ← mul_assoc (v : Pol), Units.mul_inv, one_mul]
    exfalso
    have hb'0 : b' ≠ 0 := by rintro rfl; apply hu0; rw [← hcb, mul_zero]
    obtain ⟨p, hpirr, hpb⟩ := WfDvdMonoid.exists_irreducible_factor hbu hb'0
    have hp : Prime p := hpirr.prime
    have hp0 := hp.ne_zero
    have hpu : p ∣ pb f g := hpb.trans ⟨c', by rw [← hcb, mul_comm]⟩
    have hpa : ¬ p ∣ a' := fun h => hp.not_isUnit (hrel h hpb)
    obtain ⟨P, hP⟩ := hom_of_prime_dvd ρ σ hp hu0 hu hpu
    obtain ⟨k, S, hpS, hkS⟩ := WfDvdMonoid.max_power_factor hu0 hpirr
    obtain ⟨m, F, hpF, hmF⟩ := WfDvdMonoid.max_power_factor hf0 hpirr
    obtain ⟨α, G, hpG, hαG⟩ := WfDvdMonoid.max_power_factor hg0 hpirr
    have hpow : ∀ j : ℕ, HZ ρ σ (p ^ j) (j * P) := fun j => by
      have := hP.pow j; simpa [nsmul_eq_mul] using this
    have hS : HZ ρ σ S (nf + ng - ρ - σ - k * P) :=
      hom_quot ρ σ (pow_ne_zero _ hp0) (hpow k) (by rw [← hkS]; exact hu)
    have hF : HZ ρ σ F (nf - m * P) :=
      hom_quot ρ σ (pow_ne_zero _ hp0) (hpow m) (by rw [← hmF]; exact hf)
    have hG : HZ ρ σ G (ng - α * P) :=
      hom_quot ρ σ (pow_ne_zero _ hp0) (hpow α) (by rw [← hαG]; exact hg)
    -- `{f, u} = 0`
    have B2 : p * pb F S + C (k : ℂ) * S * pb F p + C (m : ℂ) * F * pb p S = 0 := by
      have e := pb_pow_mul p F S m k
      rw [← hmF, ← hkS, hfu, mul_zero] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ hp0)
    have et1 := euler_trick ρ σ hp hP hF hS hpF hpS (m : ℤ) (k : ℤ) ⟨-(pb F S), by
      push_cast; rw [pb_anti F p] at B2; linear_combination B2⟩
    -- `k ≤ m + α`
    have hkle : k ≤ m + α := by
      by_contra hlt
      push Not at hlt
      have Br : p * pb F G + C (α : ℂ) * G * pb F p + C (m : ℂ) * F * pb p G =
          p ^ (k + 1 - (m + α)) * S := by
        have e := pb_pow_mul p F G m α
        rw [← hmF, ← hαG, hkS] at e
        have : p ^ (m + α + 1) * (p ^ (k + 1 - (m + α)) * S) =
            p ^ (m + α + 1) * (p * pb F G + C (α : ℂ) * G * pb F p + C (m : ℂ) * F * pb p G) := by
          rw [← e, ← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
          congr 2
          omega
        exact (mul_left_cancel₀ (pow_ne_zero _ hp0) this).symm
      have hdvdBr : p ∣ C (m : ℂ) * F * pb p G - C (α : ℂ) * G * pb p F := by
        have : p ∣ p ^ (k + 1 - (m + α)) * S :=
          dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) S
        rw [← Br, pb_anti F p] at this
        obtain ⟨z, hz⟩ := this
        exact ⟨z - pb F G, by linear_combination hz⟩
      have et2 := euler_trick ρ σ hp hP hF hG hpF hpG (m : ℤ) (α : ℤ) (by push_cast; exact hdvdBr)
      have key : ((k : ℤ) - m - α) * nf = -(m * (ρ + σ)) := by linear_combination et2 - et1
      have h1 : (1 : ℤ) ≤ k - m - α := by omega
      have h2 : (1 : ℤ) ≤ nf := by exact_mod_cast hnf
      have h3 : (1 : ℤ) * 1 ≤ ((k : ℤ) - m - α) * nf := mul_le_mul h1 h2 (by norm_num) (by omega)
      have h4 : (0 : ℤ) ≤ m * (ρ + σ) := by positivity
      linarith
    -- contradiction with the choice of `p`
    have hfg' : f * g = p ^ (m + α) * (F * G) := by rw [hmF, hαG]; ring
    obtain ⟨c'', hc''⟩ := hp.pow_dvd_of_dvd_mul_right _ hpa
      (by rw [hca, hfg']; exact dvd_mul_right _ _)
    have e1 : p ^ k * S = p ^ k * (p ^ (m + α - k) * c'' * b') := by
      have e3 : p ^ (m + α) = p ^ k * p ^ (m + α - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hkle]
      rw [← hkS, ← hcb, hc'', e3]
      ring
    have hS' := mul_left_cancel₀ (pow_ne_zero k hp0) e1
    exact hpS (hS' ▸ dvd_mul_of_dvd_right hpb _)
  obtain ⟨h, hh⟩ := hdiv
  refine ⟨h, ?_, ?_⟩
  · rw [hom_wt_iff]
    have := hom_quot ρ σ hu0 hu (by rw [← hh]; exact hfg)
    have e : ((ρ + σ : ℕ) : ℤ) = (nf + ng) - (nf + ng - ρ - σ) := by push_cast; ring
    rw [e]; exact this
  · have e1 : pb f (f * g) = f * pb f g := by rw [pb_mul_right, pb_self, zero_mul, zero_add]
    have e2 : pb f (pb f g * h) = pb f g * pb f h := by rw [pb_mul_right, hfu, zero_mul, zero_add]
    rw [hh, e2] at e1
    exact mul_left_cancel₀ hu0 (by rw [e1, mul_comm])

end DC1.Poisson
