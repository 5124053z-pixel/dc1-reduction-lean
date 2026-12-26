import DC1.Reduction.K3
import DC1.Common.Denom

/-!
# Realisation (Lemma `C:lem:real`)

Proof (paper l. 524): a common left denominator `d` with `d I ⊂ A`; the right ideal
`K = (d I) ℂ(t)[∂]` is principal, `K = g ℂ(t)[∂]` with `g` monic of minimal order (right division);
`κ = g⁻¹ d`. A polynomial in `κ I` comes from `1 ∈ κ I ℂ(t)[∂]` and right polynomial
denominators in `ℂ(t)[∂]` (`exists_right_poly`).
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial

theorem Mq_mul_poly {v : ℂ[X]} {f : Kt} (hf : f ∈ Mq v) (w : ℂ[X]) :
    f * algebraMap ℂ[X] Kt (v * w) ∈ Mq 1 := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
  by_cases hv : v = 0
  · subst hv; simp
  have hv' : algebraMap ℂ[X] Kt v ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] Kt)).2 hv
  have : r • (algebraMap ℂ[X] Kt v)⁻¹ * algebraMap ℂ[X] Kt (v * w) =
      (r * w) • (algebraMap ℂ[X] Kt 1)⁻¹ := by
    simp only [Algebra.smul_def, map_mul, map_one, inv_one, mul_one]
    field_simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- Operators with polynomial coefficients come from `A`. -/
theorem bd_one_jA {L : Rt} (h : Bd 1 L) : ∃ c : A, L = Found.jA c := by
  rw [← normalForm_coeffs L, Polynomial.as_sum_support (coeffs L)]
  change ∃ c, (normalFormAddEquiv oreD) _ = _
  rw [map_sum]
  have hmem : ∀ k ∈ (coeffs L).support,
      normalForm oreD (Polynomial.monomial k ((coeffs L).coeff k)) ∈ Found.jA.range := by
    intro k _
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (h k)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← hr, map_one, inv_one, Algebra.smul_def, mul_one,
      Polynomial.C_mul_X_pow_eq_monomial, normalForm_monomial]
    refine ⟨aeval tA r * dA ^ k, ?_⟩
    rw [map_mul, map_pow, Found.jA_aeval, Found.jA_dA]; rfl
  obtain ⟨c, hc⟩ := Subring.sum_mem _ hmem
  exact ⟨c, hc.symm⟩

theorem oreD_iter_poly (m : ℕ) (p : ℂ[X]) :
    ((⇑oreD)^[m]) (algebraMap ℂ[X] Kt p) = algebraMap ℂ[X] Kt (derivative^[m] p) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Found.oreD_algebraMap_poly, ih]

/-- Right polynomial denominators in `ℂ(t)[∂]`. -/
theorem exists_right_poly (r : Rt) :
    ∃ s : ℂ[X], s ≠ 0 ∧ ∃ c : A, r * ncR (algebraMap ℂ[X] Kt s) = Found.jA c := by
  obtain ⟨v, hv, hb⟩ := exists_bd r
  refine ⟨v ^ (ordR r + 1), pow_ne_zero _ hv, bd_one_jA (fun n => ?_)⟩
  rw [coeffs_mul, coeffs_ncR, ← Polynomial.monomial_zero_left, OreDivision.rightMul_monomial,
    rmm_coeff]
  apply Submodule.sum_mem
  intro i hi
  split_ifs with hc
  · have hi' : i ≤ ordR r := Polynomial.le_natDegree_of_mem_supp i hi
    rw [oreD_iter_poly]
    obtain ⟨w, hw⟩ : v ∣ derivative^[i + 0 - n] (v ^ (ordR r + 1)) :=
      (dvd_pow_self v (by omega : ordR r + 1 - (i + 0 - n) ≠ 0)).trans
        (pow_sub_dvd_iterate_derivative_pow v _ _)
    rw [hw, nsmul_eq_mul, mul_left_comm, ← map_natCast (algebraMap ℂ[X] Kt), ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Mq_mul_poly (hb i) w)
  · exact zero_mem _

theorem mem_formI_refl {x : CElt} {κ : 𝒟ˣ} {w : 𝒟} :
    w ∈ (x.form AlgEquiv.refl κ).I ↔ ∃ z ∈ x.I, (κ : 𝒟) * z = w := by
  rw [← SetLike.mem_coe, CElt.form_I, extAut_refl]; rfl

theorem I_mul_mem {x : CElt} {z : 𝒟} (hz : z ∈ x.I) (c : A) : z * ιA c ∈ x.I := by
  have := x.I.smul_mem (MulOpposite.op c) hz
  rwa [smul_eq_mul_ιA] at this

theorem ncR_poly_inv_mul (s : ℂ[X]) (hs : s ≠ 0) :
    ncR (algebraMap ℂ[X] Kt s) * ncR (algebraMap ℂ[X] Kt s)⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] Kt)).2 hs),
    map_one]

/-- Lemma `C:lem:real`: every element of `𝒞` has a realised conjugate. -/
theorem exists_realised (x : CElt) : ∃ κ : 𝒟ˣ, (x.form AlgEquiv.refl κ).Realised := by
  classical
  obtain ⟨d, hd, hdI⟩ := exists_left_denom_of_fg x.I x.frac.1
  let S : Set Rt := {L | ∃ a : A, L = Found.jA a ∧ ∃ z ∈ x.I, ιA a = ιA d * z}
  let K : Submodule Rtᵐᵒᵖ Rt := Submodule.span Rtᵐᵒᵖ S
  have hK : ∀ L ∈ K, ∃ s : ℂ[X], s ≠ 0 ∧ ∃ a : A,
      L * ncR (algebraMap ℂ[X] Kt s) = Found.jA a ∧ ∃ z ∈ x.I, ιA a = ιA d * z := by
    intro L hL
    induction hL using Submodule.span_induction with
    | mem L hL =>
      obtain ⟨a, rfl, z, hz, ha⟩ := hL
      exact ⟨1, one_ne_zero, a, by rw [map_one, map_one, mul_one], z, hz, ha⟩
    | zero => exact ⟨1, one_ne_zero, 0, by simp, 0, zero_mem _, by simp⟩
    | add L M _ _ hL hM =>
      obtain ⟨s1, hs1, a1, e1, z1, hz1, h1⟩ := hL
      obtain ⟨s2, hs2, a2, e2, z2, hz2, h2⟩ := hM
      refine ⟨s1 * s2, mul_ne_zero hs1 hs2, a1 * aeval tA s2 + a2 * aeval tA s1, ?_,
        z1 * ιA (aeval tA s2) + z2 * ιA (aeval tA s1),
        add_mem (I_mul_mem hz1 _) (I_mul_mem hz2 _), ?_⟩
      · rw [add_mul, map_mul, map_mul, ← mul_assoc, e1,
          show ncR (algebraMap ℂ[X] Kt s1) * ncR (algebraMap ℂ[X] Kt s2) =
            ncR (algebraMap ℂ[X] Kt s2) * ncR (algebraMap ℂ[X] Kt s1) by
              rw [← map_mul, ← map_mul, mul_comm, map_mul, map_mul],
          ← mul_assoc, e2, map_add, map_mul, map_mul, Found.jA_aeval, Found.jA_aeval]
      · rw [map_add, map_mul, map_mul, h1, h2, mul_add, mul_assoc, mul_assoc]
    | smul y L _ hL =>
      obtain ⟨s, hs, a, e, z, hz, h⟩ := hL
      obtain ⟨s', hs', c, ec⟩ := exists_right_poly y.unop
      obtain ⟨s'', hs'', c', ec'⟩ :=
        exists_right_poly (ncR (algebraMap ℂ[X] Kt s)⁻¹ * Found.jA c)
      refine ⟨s' * s'', mul_ne_zero hs' hs'', a * c', ?_, z * ιA c', I_mul_mem hz _, ?_⟩
      · have hL : L = Found.jA a * ncR (algebraMap ℂ[X] Kt s)⁻¹ := by
          rw [← e, mul_assoc, ncR_poly_inv_mul s hs, mul_one]
        rw [← MulOpposite.op_unop y, op_smul_eq_mul, map_mul, map_mul,
          ← mul_assoc, mul_assoc L, ec, hL, mul_assoc, mul_assoc, ← mul_assoc _ (Found.jA c), ec',
          map_mul]
      · rw [map_mul, h, mul_assoc]
  -- a nonzero element of `K`
  obtain ⟨z₀, hz₀, hz₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot x.frac.2
  obtain ⟨a₀, ha₀⟩ := hdI z₀ hz₀
  have hd' : ιA d ≠ 0 := DC1.ιA_ne_zero hd
  have ha₀0 : a₀ ≠ 0 := by
    rintro rfl; rw [map_zero] at ha₀; exact mul_ne_zero hd' hz₀0 ha₀
  have hex : ∃ n, ∃ g ∈ K, g ≠ 0 ∧ ordR g = n :=
    ⟨_, Found.jA a₀, Submodule.subset_span ⟨a₀, rfl, z₀, hz₀, ha₀.symm⟩,
      Found.jA_ne_zero ha₀0, rfl⟩
  obtain ⟨g, hgK, hg0, hgn⟩ := Nat.find_spec hex
  have hmin : ∀ g' ∈ K, g' ≠ 0 → Nat.find hex ≤ ordR g' :=
    fun g' hg' hg'0 => Nat.find_min' hex ⟨g', hg', hg'0, rfl⟩
  -- normalise to a monic generator
  have hl : lead g ≠ 0 := lead_ne_zero hg0
  have hli : ncR (lead g)⁻¹ ≠ 0 := fun e => (inv_ne_zero hl) (ncR_injective (by rw [e, map_zero]))
  set g₁ := g * ncR (lead g)⁻¹
  have hg₁K : g₁ ∈ K := by
    have := K.smul_mem (MulOpposite.op (ncR (lead g)⁻¹)) hgK
    rwa [op_smul_eq_mul] at this
  have hg₁0 : g₁ ≠ 0 := mulR_ne_zero hg0 hli
  have hg₁o : ordR g₁ = Nat.find hex := by
    rw [ordR_mul hg0 hli, ordR_ncR, add_zero, hgn]
  have hmon : (coeffs g₁).Monic := by
    show lead g₁ = 1
    rw [lead_mul hg0 hli, lead_ncR (inv_ne_zero hl), mul_inv_cancel₀ hl]
  have hdiv : ∀ L ∈ K, ∃ u : Rt, L = g₁ * u := by
    intro L hL
    obtain ⟨q, r, hqr, hr⟩ := OreDivision.right_division_exists oreD (coeffs g₁) (coeffs L) hmon
    have hL' : L = g₁ * normalForm oreD q + normalForm oreD r := by
      apply (normalFormAddEquiv oreD).symm.injective
      change coeffs L = coeffs (g₁ * normalForm oreD q + normalForm oreD r)
      rw [coeffs_add, coeffs_mul, coeffs_normalForm, coeffs_normalForm, hqr]
    have hrK : normalForm oreD r ∈ K := by
      have h1 := K.smul_mem (MulOpposite.op (normalForm oreD q)) hg₁K
      rw [op_smul_eq_mul] at h1
      have := K.sub_mem hL h1
      rwa [hL', add_sub_cancel_left] at this
    have hr0 : normalForm oreD r = 0 := by
      by_contra hne
      have := hmin _ hrK hne
      rw [ordR, coeffs_normalForm] at this
      rcases hr with rfl | hlt
      · exact hne (by rw [normalForm_zero])
      · have : ordR g₁ = (coeffs g₁).natDegree := rfl
        omega
    exact ⟨normalForm oreD q, by rw [hL', hr0, add_zero]⟩
  have hιg : ιR g₁ ≠ 0 := ιR_ne_zero hg₁0
  let κ : 𝒟ˣ := Units.mk0 ((ιR g₁)⁻¹ * ιA d) (mul_ne_zero (inv_ne_zero hιg) hd')
  have hκz : ∀ z ∈ x.I, ∀ a : A, ιA d * z = ιA a → ∀ u : Rt, Found.jA a = g₁ * u →
      (κ : 𝒟) * z = ιR u := by
    intro z _ a ha u hu
    show (ιR g₁)⁻¹ * ιA d * z = ιR u
    rw [mul_assoc, ha, ← Found.ιR_jA, hu, show ιR (g₁ * u) = ιR g₁ * ιR u from map_mul _ _ _,
      inv_mul_cancel_left₀ hιg]
  refine ⟨κ, fun w hw => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := mem_formI_refl.1 hw
    obtain ⟨a, ha⟩ := hdI z hz
    obtain ⟨u, hu⟩ := hdiv _ (Submodule.subset_span ⟨a, rfl, z, hz, ha.symm⟩)
    exact ⟨u, (hκz z hz a ha u hu).symm⟩
  · obtain ⟨s, hs, a, e, z, hz, h⟩ := hK g₁ hg₁K
    refine ⟨s, hs, mem_formI_refl.2 ⟨z, hz, ?_⟩⟩
    exact hκz z hz a h.symm _ e.symm

end DC1
