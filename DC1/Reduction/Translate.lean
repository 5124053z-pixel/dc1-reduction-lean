import DC1.Reduction.Ore
import DC1.Common.Fourier
import DC1.Found.Basic

/-!
# The translation `t ↦ t + r` on `ℂ(t)` and `ℂ(t)[∂]`

`extAut (translate r) (ιR L) = ιR (transR r L)`, and `transR r` acts on coefficients by
`f(t) ↦ f(t + r)`.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial

/-- `p(t) ↦ p(t + r)` on `ℂ(t)`. -/
def transK (r : ℂ) : Kt ≃+* Kt :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.algEquivAevalXAddC r).toRingEquiv

theorem transK_algebraMap (r : ℂ) (p : ℂ[X]) :
    transK r (algebraMap ℂ[X] Kt p) = algebraMap ℂ[X] Kt (p.comp (X + C r)) := by
  rw [transK, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

theorem dKt_transK (r : ℂ) (f : Kt) : dKt (transK r f) = transK r (dKt f) := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) f
  have hd : ∀ u : ℂ[X], derivative (u.comp (X + C r)) = (derivative u).comp (X + C r) := by
    intro u; rw [derivative_comp]; simp
  rw [map_div₀, Derivation.leibniz_div, Derivation.leibniz_div, transK_algebraMap,
    transK_algebraMap, dKt_algMap, dKt_algMap, dKt_algMap, dKt_algMap, hd, hd]
  simp only [smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀, transK_algebraMap]

/-- `t ↦ t + r` on `ℂ(t)[∂]`. -/
def transR (r : ℂ) : Rt →+* Rt :=
  oreLift oreD ⟨ncR.comp (transK r).toRingHom, normalVariable oreD, fun b => by
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [normalVariable_mul_coefficient]
    congr 2
    exact dKt_transK r b⟩

theorem transR_normalForm (r : ℂ) (p : Kt[X]) :
    transR r (normalForm oreD p) = normalForm oreD (p.map (transK r : Kt →+* Kt)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [normalForm_add, map_add, hp, hq, Polynomial.map_add, normalForm_add]
  | monomial n c =>
    rw [normalForm_monomial, map_mul, map_pow, transR, oreLift_coefficient, oreLift_variable,
      Polynomial.map_monomial, normalForm_monomial]
    rfl

theorem coeffs_transR (r : ℂ) (L : Rt) :
    coeffs (transR r L) = (coeffs L).map (transK r : Kt →+* Kt) := by
  conv_lhs => rw [← normalForm_coeffs L]
  rw [transR_normalForm, coeffs_normalForm]

theorem transK_injective (r : ℂ) : Function.Injective (transK r : Kt →+* Kt) :=
  (transK r).injective

theorem coeff_transR (r : ℂ) (L : Rt) (j : ℕ) :
    (coeffs (transR r L)).coeff j = transK r ((coeffs L).coeff j) := by
  rw [coeffs_transR, Polynomial.coeff_map]; rfl

theorem extAut_translate_ratToD (r : ℂ) (c : Kt) :
    extAut (translate r) (ratToD c) = ratToD (transK r c) := by
  have : (extAut (translate r)).comp ratToD = ratToD.comp (transK r : Kt →+* Kt) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors ℂ[X])
    ext p
    · simp only [RingHom.comp_apply, Found.ratToD_algebraMap, RingHom.coe_coe, transK_algebraMap]
      simp only [polyToD, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        extAut_ιA]
      rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_comp]
      simp [translate_tA]
    · simp only [RingHom.comp_apply, Found.ratToD_algebraMap, RingHom.coe_coe, transK_algebraMap]
      simp only [polyToD, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        extAut_ιA]
      rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_comp]
      simp [translate_tA]
  exact congrArg (fun f : Kt →+* 𝒟 => f c) this

theorem extAut_translate_ιR (r : ℂ) (L : Rt) :
    extAut (translate r) (ιR L) = ιR (transR r L) := by
  induction L using Found.Rt_induction with
  | hadd L M hL hM => rw [map_add, map_add, hL, hM, map_add, map_add]
  | hmono n c =>
    have hd : transR r dR = dR := by rw [dR, transR, oreLift_variable]
    rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_mul, map_pow, map_pow, hd, ιR_dR,
      extAut_ιA, translate_dA, ιR_ncR, extAut_translate_ratToD]
    simp only [transR, oreLift_coefficient, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, ιR_ncR]

theorem transR_ne_zero (r : ℂ) {L : Rt} (h : L ≠ 0) : transR r L ≠ 0 := by
  intro e
  apply coeffs_ne_zero h
  have := congrArg coeffs e
  rw [coeffs_transR] at this
  have h0 : coeffs (0 : Rt) = 0 := by
    rw [← coeffs_normalForm 0, normalForm_zero]
  rw [h0] at this
  exact (Polynomial.map_eq_zero_iff (transK_injective r)).1 this

theorem ordR_transR (r : ℂ) (L : Rt) : ordR (transR r L) = ordR L := by
  rw [ordR, ordR, coeffs_transR, Polynomial.natDegree_map_eq_of_injective (transK_injective r)]

theorem lead_transR (r : ℂ) (L : Rt) : lead (transR r L) = transK r (lead L) := by
  rw [lead, lead, coeffs_transR, Polynomial.leadingCoeff_map_of_injective (transK_injective r)]
  rfl

theorem intDeg_div_poly {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    intDeg (algebraMap ℂ[X] Kt p / algebraMap ℂ[X] Kt q) = (p.natDegree : ℤ) - q.natDegree := by
  have inj := IsFractionRing.injective ℂ[X] (RatFunc ℂ)
  rw [intDeg, map_div₀, AlgEquiv.commutes, AlgEquiv.commutes, RatFunc.intDegree_div
    ((map_ne_zero_iff _ inj).2 hp) ((map_ne_zero_iff _ inj).2 hq), RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial]

theorem intDeg_transK (r : ℂ) (f : Kt) : intDeg (transK r f) = intDeg f := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) f
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  by_cases hp : p = 0
  · simp [hp]
  have hc : ∀ u : ℂ[X], u ≠ 0 → u.comp (X + C r) ≠ 0 ∧ (u.comp (X + C r)).natDegree = u.natDegree := by
    intro u hu
    have hd : (u.comp (X + C r)).natDegree = u.natDegree := by
      rw [natDegree_comp, natDegree_X_add_C, mul_one]
    refine ⟨fun h => hu ?_, hd⟩
    have := congrArg (fun v => v.comp (X - C r)) h
    simpa [comp_assoc] using this
  rw [map_div₀, transK_algebraMap, transK_algebraMap, intDeg_div_poly (hc p hp).1 (hc q hq0).1,
    intDeg_div_poly hp hq0, (hc p hp).2, (hc q hq0).2]

theorem subrect_transR (r : ℂ) {L : Rt} {a b : ℕ} (h : Subrect L a b) :
    Subrect (transR r L) a b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [ordR_transR, h1], ?_, ?_, ?_⟩
  · rw [coeff_transR]
    exact fun e => h2 ((transK r).injective (by rw [e, map_zero]))
  · rw [coeff_transR, intDeg_transK, h3]
  · intro j hj
    rw [coeff_transR] at hj ⊢
    rw [intDeg_transK]
    exact h4 j (fun e => hj (by rw [e, map_zero]))

theorem transR_ncR (r : ℂ) (c : Kt) : transR r (ncR c) = ncR (transK r c) := by
  rw [transR, oreLift_coefficient]; rfl

theorem mem_form_I {x : CElt} {ψ : A ≃ₐ[ℂ] A} {κ : 𝒟ˣ} {w : 𝒟} :
    w ∈ (x.form ψ κ).I ↔ ∃ z ∈ x.I, (κ : 𝒟) * extAut ψ z = w := by
  rw [← SetLike.mem_coe, CElt.form_I]; rfl

theorem realised_translate (r : ℂ) {x : CElt} (h : x.Realised) :
    (x.form (translate r) 1).Realised := by
  obtain ⟨h1, p, hp, hpI⟩ := h
  refine ⟨fun w hw => ?_, p.comp (X + C r), ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := mem_form_I.1 hw
    obtain ⟨L, rfl⟩ := h1 z hz
    exact ⟨transR r L, by rw [Units.val_one, one_mul, extAut_translate_ιR]⟩
  · intro e
    have := congrArg (fun v => v.comp (X - C r)) e
    exact hp (by simpa [comp_assoc] using this)
  · refine mem_form_I.2 ⟨_, hpI, ?_⟩
    rw [Units.val_one, one_mul, extAut_translate_ιR, transR_ncR, transK_algebraMap]

end DC1
