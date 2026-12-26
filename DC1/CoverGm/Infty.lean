import DC1.CoverGm.Local

/-!
# The structure at `∞`: `σ : ξ ↦ ξ⁻¹` and the twisted field `Finf F`
-/

namespace DC1.CoverGmAux

open Polynomial FunctionField IsDedekindDomain WithZero

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem transcendental_X_inv : Transcendental ℂ (RatFunc.X⁻¹ : RatFunc ℂ) := by
  intro h; exact RatFunc.transcendental_X (by simpa using h.inv)

theorem aeval_X_inv_injective :
    Function.Injective (aeval (RatFunc.X⁻¹ : RatFunc ℂ) : ℂ[X] →ₐ[ℂ] RatFunc ℂ) :=
  (transcendental_iff_injective).1 transcendental_X_inv

/-- `σ : ℂ(X) → ℂ(X)`, `X ↦ X⁻¹`. -/
noncomputable def sigma : RatFunc ℂ →ₐ[ℂ] RatFunc ℂ :=
  RatFunc.liftAlgHom (aeval RatFunc.X⁻¹)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ aeval_X_inv_injective)

theorem sigma_algebraMap (p : ℂ[X]) :
    sigma (algebraMap ℂ[X] (RatFunc ℂ) p) = aeval RatFunc.X⁻¹ p := by
  have := RatFunc.liftAlgHom_apply_div (aeval (RatFunc.X⁻¹ : RatFunc ℂ))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ aeval_X_inv_injective) p 1
  simpa [sigma] using this

theorem aeval_ratFuncX (p : ℂ[X]) :
    aeval (RatFunc.X : RatFunc ℂ) p = algebraMap ℂ[X] (RatFunc ℂ) p := by
  rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

theorem sigma_X : sigma RatFunc.X = RatFunc.X⁻¹ := by
  rw [← RatFunc.algebraMap_X, sigma_algebraMap, aeval_X, RatFunc.algebraMap_X]

theorem sigma_sigma (k : RatFunc ℂ) : sigma (sigma k) = k := by
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) k
  rw [map_div₀, map_div₀, sigma_algebraMap, sigma_algebraMap, ← aeval_algHom_apply,
    ← aeval_algHom_apply, map_inv₀, sigma_X, inv_inv, aeval_ratFuncX, aeval_ratFuncX]

/-- A rational function which is a polynomial in `X` and a polynomial in `X⁻¹` is constant. -/
theorem eq_C_of_poly_both (a b : ℂ[X])
    (h : algebraMap ℂ[X] (RatFunc ℂ) a = aeval RatFunc.X⁻¹ b) : ∃ c : ℂ, a = C c := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, by simp⟩
  have h1 := RatFunc.inftyValuation.polynomial ℂ ha
  have h2 : RatFunc.inftyValuation ℂ (aeval RatFunc.X⁻¹ b) ≤ 1 := by
    rw [aeval_eq_sum_range]
    refine Valuation.map_sum_le _ (fun j _ => ?_)
    rw [Algebra.smul_def, map_mul, map_pow]
    have hX : RatFunc.inftyValuation ℂ (RatFunc.X⁻¹) = exp (-1) := by
      rw [← one_div]; exact RatFunc.inftyValuation.X_inv ℂ
    have hc : RatFunc.inftyValuation ℂ (algebraMap ℂ (RatFunc ℂ) (b.coeff j)) ≤ 1 := by
      rcases eq_or_ne (b.coeff j) 0 with h0 | h0
      · simp [h0]
      · rw [RatFunc.algebraMap_eq_C, RatFunc.inftyValuation.C ℂ h0]
    calc _ ≤ 1 * 1 := mul_le_mul' hc (by rw [hX, ← exp_nsmul, ← exp_zero, exp_le_exp]; simp)
      _ = 1 := one_mul 1
  rw [h] at h1
  rw [RatFunc.inftyValuation_apply, h1, ← exp_zero, exp_le_exp] at h2
  exact ⟨a.coeff 0, eq_C_of_natDegree_eq_zero (by omega)⟩

theorem sigma_injective : Function.Injective sigma :=
  Function.LeftInverse.injective sigma_sigma

/-- `σ` as a ring automorphism. -/
noncomputable def sigmaEquiv : RatFunc ℂ ≃+* RatFunc ℂ :=
  (AlgEquiv.ofAlgHom sigma sigma (AlgHom.ext fun k => sigma_sigma k)
    (AlgHom.ext fun k => sigma_sigma k)).toRingEquiv

section Finf

variable (F : Type*) [Field F] [Algebra ℂ F] [Algebra ℂ[X] F] [IsScalarTower ℂ ℂ[X] F]
  [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ[X] (RatFunc ℂ) F] [FunctionField ℂ F]

theorem algebraMap_ratFunc_const (c : ℂ) :
    algebraMap (RatFunc ℂ) F (algebraMap ℂ (RatFunc ℂ) c) = algebraMap ℂ F c := by
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ), ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

instance instTowerCKF : IsScalarTower ℂ (RatFunc ℂ) F :=
  IsScalarTower.of_algebraMap_eq fun c => (algebraMap_ratFunc_const F c).symm

/-- `F` with the structure of `ℂ(X)`-algebra twisted by `σ`. -/
def Finf : Type _ := F

namespace Finf

noncomputable instance : Field (Finf F) := inferInstanceAs (Field F)

noncomputable instance : Algebra (RatFunc ℂ) (Finf F) :=
  ((algebraMap (RatFunc ℂ) F).comp sigma.toRingHom).toAlgebra

noncomputable instance : Algebra ℂ[X] (Finf F) :=
  ((algebraMap (RatFunc ℂ) (Finf F)).comp (algebraMap ℂ[X] (RatFunc ℂ))).toAlgebra

instance : IsScalarTower ℂ[X] (RatFunc ℂ) (Finf F) := IsScalarTower.of_algebraMap_eq fun _ => rfl

noncomputable instance : Algebra ℂ (Finf F) := inferInstanceAs (Algebra ℂ F)

theorem algebraMap_ratFunc (k : RatFunc ℂ) :
    algebraMap (RatFunc ℂ) (Finf F) k = (algebraMap (RatFunc ℂ) F (sigma k) : F) := rfl

theorem algebraMap_poly (p : ℂ[X]) :
    algebraMap ℂ[X] (Finf F) p = (aeval (algebraMap (RatFunc ℂ) F RatFunc.X⁻¹) p : F) := by
  change algebraMap (RatFunc ℂ) F (sigma (algebraMap ℂ[X] (RatFunc ℂ) p)) = _
  rw [sigma_algebraMap]
  exact (aeval_algebraMap_apply F _ p).symm

theorem algebraMap_const (c : ℂ) : algebraMap ℂ (Finf F) c = (algebraMap ℂ F c : F) := rfl

instance : IsScalarTower ℂ ℂ[X] (Finf F) := IsScalarTower.of_algebraMap_eq fun c => by
  rw [algebraMap_const, algebraMap_poly]
  simp
  rfl

/-- The identity `F → Finf F`. -/
def toFinf : F → Finf F := id

instance : FunctionField ℂ (Finf F) := by
  let b := Module.finBasis (RatFunc ℂ) F
  let f : (Fin (Module.finrank (RatFunc ℂ) F) → RatFunc ℂ) →ₗ[RatFunc ℂ] Finf F :=
    { toFun := fun c => ∑ i, algebraMap (RatFunc ℂ) (Finf F) (c i) * toFinf F (b i)
      map_add' := fun c d => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun k c => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
          Finset.mul_sum, mul_assoc] }
  refine Module.Finite.of_surjective f fun y => ?_
  refine ⟨fun i => sigma (b.repr y i), ?_⟩
  change ∑ i, algebraMap (RatFunc ℂ) F (sigma (sigma (b.repr y i))) * b i = (y : F)
  simp only [sigma_sigma, ← Algebra.smul_def]
  exact b.sum_repr y

end Finf

end Finf

section Gen

/-- A `ℤ`-derivation killing `ℂ` is a `ℂ`-derivation. -/
def toCDer {L : Type*} [Field L] [Algebra ℂ L] (D : Derivation ℤ L L)
    (hc : ∀ c : ℂ, D (algebraMap ℂ L c) = 0) : Derivation ℂ L L :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, Derivation.leibniz, hc, smul_zero, add_zero, RingHom.id_apply,
          smul_eq_mul, Algebra.smul_def] }
    (fun a b => D.leibniz a b)

theorem D_aeval {L : Type*} [Field L] [Algebra ℂ L] (D : Derivation ℤ L L)
    (hc : ∀ c : ℂ, D (algebraMap ℂ L c) = 0) (z : L) (p : ℂ[X]) :
    D (aeval z p) = aeval z (derivative p) * D z := by
  exact (toCDer D hc).map_aeval p z

/-- An element integral over a ring of `v`-bounded coefficients is `v`-bounded. -/
theorem val_le_of_monic_root {L : Type*} [Field L] (v : Valuation L ℤᵐ⁰) (p : L[X])
    (hp : p.Monic) (y : L) (hy : p.eval y = 0) (γ : ℤᵐ⁰) (hγ : 1 ≤ γ)
    (hc : ∀ i, v (p.coeff i) ≤ γ) : v y ≤ γ := by
  by_contra h
  push Not at h
  set n := p.natDegree
  have hy0 : v y ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hγ.trans h.le))
  have h1 : 1 ≤ v y := hγ.trans h.le
  rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at hy
  have hyn : y ^ n = -∑ i ∈ Finset.range n, p.coeff i * y ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hy
  have hlt : v (∑ i ∈ Finset.range n, p.coeff i * y ^ i) < v y ^ n := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ hy0) (fun i hi => ?_)
    rw [map_mul, map_pow]
    have hi' : i + 1 ≤ n := Finset.mem_range.1 hi
    calc v (p.coeff i) * v y ^ i ≤ γ * v y ^ i := mul_le_mul_left (hc i) _
      _ < v y * v y ^ i := mul_lt_mul_of_pos_right h (pow_pos (lt_of_lt_of_le zero_lt_one h1) _)
      _ = v y ^ (i + 1) := (pow_succ' _ _).symm
      _ ≤ v y ^ n := pow_le_pow_right₀ h1 hi'
  rw [← map_pow, hyn, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

theorem val_aeval_le {L : Type*} [Field L] [Algebra ℂ L] (v : Valuation L ℤᵐ⁰)
    (hc : ∀ c : ℂ, v (algebraMap ℂ L c) ≤ 1) (z : L) (γ : ℤᵐ⁰) (hγ : 1 ≤ γ) (hz : v z ≤ γ)
    (p : ℂ[X]) : v (aeval z p) ≤ γ ^ p.natDegree := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ (fun j hj => ?_)
  rw [Algebra.smul_def, map_mul, map_pow]
  calc v (algebraMap ℂ L (p.coeff j)) * v z ^ j ≤ 1 * γ ^ j :=
        mul_le_mul' (hc _) (pow_le_pow_left₀ zero_le hz j)
    _ ≤ γ ^ p.natDegree := by
        rw [one_mul]; exact pow_le_pow_right₀ hγ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

end Gen

section Inf

variable {F : Type*} [Field F] [Algebra ℂ F] [Algebra ℂ[X] F] [IsScalarTower ℂ ℂ[X] F]
  [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ[X] (RatFunc ℂ) F] [FunctionField ℂ F]

theorem algebraMap_X_inv :
    algebraMap (RatFunc ℂ) F RatFunc.X⁻¹ = (algebraMap ℂ[X] F X)⁻¹ := by
  rw [map_inv₀, ← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply]

/-- The derivation `-D` on `Finf F` (it satisfies `(-D)(ξ⁻¹) = ξ⁻¹`). -/
def Dinf (D : Derivation ℤ F F) : Derivation ℤ (Finf F) (Finf F) := -D

theorem Dinf_apply (D : Derivation ℤ F F) (x : Finf F) : Dinf D x = -(D (x : F)) := rfl

theorem hDinf (D : Derivation ℤ F F)
    (hD : ∀ p : ℂ[X], D (algebraMap ℂ[X] F p) = algebraMap ℂ[X] F (X * derivative p)) (p : ℂ[X]) :
    Dinf D (algebraMap ℂ[X] (Finf F) p) = algebraMap ℂ[X] (Finf F) (X * derivative p) := by
  rw [Dinf_apply, Finf.algebraMap_poly, Finf.algebraMap_poly, algebraMap_X_inv]
  have hc : ∀ c : ℂ, D (algebraMap ℂ F c) = 0 := D_const D hD
  have hξ0 : algebraMap ℂ[X] F X ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) F]
    simp [RatFunc.algebraMap_X, RatFunc.X_ne_zero]
  rw [D_aeval D hc, Derivation.leibniz_inv, D_xi D hD, map_mul, aeval_X, smul_eq_mul]
  field_simp

theorem sigmaEquiv_apply (k : RatFunc ℂ) : sigmaEquiv k = sigma k := rfl

/-- An element integral over `ℂ[ξ]` and over `ℂ[ξ⁻¹]` is a constant. -/
theorem eq_const_of_isIntegral_both (y : F) (h1 : IsIntegral ℂ[X] y)
    (h2 : IsIntegral ℂ[X] (Finf.toFinf F y)) : ∃ c : ℂ, y = algebraMap ℂ F c := by
  set g := minpoly (RatFunc ℂ) y with hgdef
  have hg := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc ℂ) h1
  have hg' := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc ℂ) h2
  have hyK : IsIntegral (RatFunc ℂ) y := h1.tower_top
  have hrel : minpoly (RatFunc ℂ) (Finf.toFinf F y) = g.map (sigmaEquiv : RatFunc ℂ →+* RatFunc ℂ) := by
    symm
    apply minpoly.eq_of_irreducible_of_monic
    · have hirr := minpoly.irreducible hyK
      exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv sigmaEquiv).toMulEquiv).2 hirr
    · rw [aeval_def, eval₂_map]
      have hcomp : (algebraMap (RatFunc ℂ) (Finf F)).comp (sigmaEquiv : RatFunc ℂ →+* RatFunc ℂ) =
          algebraMap (RatFunc ℂ) F := by
        ext k; simp [Finf.algebraMap_ratFunc, sigmaEquiv_apply, sigma_sigma]; rfl
      rw [hcomp]
      exact minpoly.aeval (RatFunc ℂ) y
    · exact (minpoly.monic hyK).map _
  have hcoef : ∀ i, ∃ c : ℂ, g.coeff i = algebraMap ℂ (RatFunc ℂ) c := by
    intro i
    have ha : g.coeff i = algebraMap ℂ[X] (RatFunc ℂ) ((minpoly ℂ[X] y).coeff i) := by
      rw [hgdef, hg, coeff_map]
    have hb : sigma (g.coeff i) =
        algebraMap ℂ[X] (RatFunc ℂ) ((minpoly ℂ[X] (Finf.toFinf F y)).coeff i) := by
      rw [← coeff_map, ← hg', hrel, coeff_map]; rfl
    have : g.coeff i = aeval RatFunc.X⁻¹ ((minpoly ℂ[X] (Finf.toFinf F y)).coeff i) := by
      rw [← sigma_algebraMap, ← hb, sigma_sigma]
    obtain ⟨c, hc⟩ := eq_C_of_poly_both _ _ (ha.symm.trans this)
    exact ⟨c, by rw [ha, hc, IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ)]; rfl⟩
  have hlift : g ∈ Polynomial.lifts (algebraMap ℂ (RatFunc ℂ)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨c, hc⟩ := hcoef n
    exact ⟨c, hc.symm⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (minpoly.monic hyK)
  have hqy : aeval y q = 0 := by
    rw [← Polynomial.aeval_map_algebraMap (RatFunc ℂ), hq]
    exact minpoly.aeval _ _
  have hyC : IsIntegral ℂ y := ⟨q, hqm, by rwa [← aeval_def]⟩
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hyC)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one ℂ y hdeg
  exact ⟨c, hc.symm⟩

end Inf

end DC1.CoverGmAux
