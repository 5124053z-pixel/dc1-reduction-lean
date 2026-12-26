import DC1.H1C.Build

/-!
# Rotation about a point `c`, and the pull-back along `z = (x - c)^{-e}`

* `rotC l c` : `x - c ↦ l (x - c)`, `∂ ↦ l⁻¹ ∂` on `ℂ(x)[∂]`; `RotInvAt l c L ↔ rotC l c L = L`.
* `uK c = x - c`, `zK c e = (x - c)^{-e}`, `dKt (zK c e) ≠ 0`.
* `rotC ζ c ∘ zPull (zK c e) = zPull (zK c e)` for `ζ^e = 1`.
-/

noncomputable section

namespace DC1.H1C

open DC1 AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open DC1.H1B DC1.Found
open scoped nonZeroDivisors

local notation "ι" => algebraMap ℂ[X] Kt

/-- `x - c`. -/
def uK (c : ℂ) : Kt := ι (X - C c)

/-- `z = (x - c)^{-e}`. -/
def zK (c : ℂ) (e : ℕ) : Kt := (uK c ^ e)⁻¹

theorem uK_ne_zero (c : ℂ) : uK c ≠ 0 := Found.algebraMap_ne_zero (X_sub_C_ne_zero c)

theorem dKt_uK (c : ℂ) : dKt (uK c) = 1 := by
  rw [uK, dKt_poly, derivative_X_sub_C, map_one]

theorem dKt_zK (c : ℂ) (e : ℕ) :
    dKt (zK c e) = -((e : Kt) * uK c ^ (e - 1)) / (uK c ^ e) ^ 2 := by
  rw [zK, Derivation.leibniz_inv, Derivation.leibniz_pow, dKt_uK]
  simp only [smul_eq_mul, nsmul_eq_mul, mul_one]
  have hu := uK_ne_zero c
  field_simp

theorem dKt_zK_ne_zero (c : ℂ) {e : ℕ} (he : 0 < e) : dKt (zK c e) ≠ 0 := by
  rw [dKt_zK]
  have hu := uK_ne_zero c
  have he' : (e : Kt) ≠ 0 := by exact_mod_cast he.ne'
  exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero he' (pow_ne_zero _ hu)))
    (pow_ne_zero _ (pow_ne_zero _ hu))

/-- `z / z' = -(x - c)/e`. -/
theorem zK_div_dKt (c : ℂ) {e : ℕ} (he : 0 < e) :
    zK c e * (dKt (zK c e))⁻¹ = -(uK c / e) := by
  rw [dKt_zK, zK]
  have hu := uK_ne_zero c
  have he' : (e : Kt) ≠ 0 := by exact_mod_cast he.ne'
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  field_simp
  ring

/-! ## Affine substitutions -/

theorem dKt_affK (l β : ℂ) (hl : l ≠ 0) (f : Kt) :
    dKt (affK l β hl f) = algebraMap ℂ Kt l * affK l β hl (dKt f) := by
  have hd : dKt (algebraMap ℂ Kt l * ι X + algebraMap ℂ Kt β) = algebraMap ℂ Kt l := by
    rw [map_add, Derivation.leibniz, dKt_const, dKt_const, dKt_poly, derivative_X, map_one,
      smul_zero, add_zero, smul_eq_mul, mul_one, add_zero]
  have hz1 : dKt (algebraMap ℂ Kt l * ι X + algebraMap ℂ Kt β) ≠ 0 := by
    rw [hd]; exact (_root_.map_ne_zero _).2 hl
  have hcomp : (affK l β hl : Kt →ₐ[ℂ] Kt) =
      compK (algebraMap ℂ Kt l * ι X + algebraMap ℂ Kt β) hz1 := by
    apply Kt_algHom_ext
    rw [compK_X]
    show affK l β hl (ι X) = _
    rw [affK_algebraMap]
    simp [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt]
  have h1 : ∀ g : Kt, affK l β hl g = compK _ hz1 g :=
    fun g => congrArg (fun φ : Kt →ₐ[ℂ] Kt => φ g) hcomp
  rw [h1, h1, dKt_compK, hd, mul_comm]

/-- `x - c ↦ l (x - c)`. -/
abbrev affC (l c : ℂ) (hl : l ≠ 0) : Kt ≃ₐ[ℂ] Kt := affK l (c - l * c) hl

theorem affC_uK (l c : ℂ) (hl : l ≠ 0) : affC l c hl (uK c) = algebraMap ℂ Kt l * uK c := by
  rw [uK, affC, affK_algebraMap]
  simp only [sub_comp, X_comp, C_comp]
  rw [show C l * X + C (c - l * c) - C c = C l * (X - C c) by rw [C_sub, C_mul]; ring, map_mul,
    IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_eq]

theorem affC_zK (l c : ℂ) (hl : l ≠ 0) {e : ℕ} (hle : l ^ e = 1) :
    affC l c hl (zK c e) = zK c e := by
  rw [zK, map_inv₀, map_pow, affC_uK, mul_pow, ← map_pow, hle, map_one, one_mul]

/-- `x - c ↦ l (x - c)`, `∂ ↦ l⁻¹ ∂`. -/
def rotC (l c : ℂ) (hl : l ≠ 0) : Rt →+* Rt :=
  oreLift oreD ⟨ncR.comp (affC l c hl).toRingEquiv.toRingHom, ncR (algebraMap ℂ Kt l⁻¹) * dR,
    fun f => by
    show ncR (algebraMap ℂ Kt l⁻¹) * dR * ncR (affC l c hl f) =
      ncR (affC l c hl f) * (ncR (algebraMap ℂ Kt l⁻¹) * dR) + ncR (affC l c hl (oreD f))
    rw [mul_assoc, dR, normalVariable_mul_coefficient, mul_add, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, ← map_mul, mul_comm (algebraMap ℂ Kt l⁻¹), ← dR]
    congr 2
    change algebraMap ℂ Kt l⁻¹ * dKt (affC l c hl f) = affC l c hl (dKt f)
    rw [dKt_affK, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hl, map_one, one_mul]⟩

theorem rotC_ncR (l c : ℂ) (hl : l ≠ 0) (f : Kt) : rotC l c hl (ncR f) = ncR (affC l c hl f) := by
  rw [rotC, oreLift_coefficient]; rfl

theorem rotC_dR (l c : ℂ) (hl : l ≠ 0) : rotC l c hl dR = ncR (algebraMap ℂ Kt l⁻¹) * dR := by
  rw [rotC]; exact oreLift_variable oreD _

theorem coeff_rotC (l c : ℂ) (hl : l ≠ 0) (L : Rt) (j : ℕ) :
    (coeffs (rotC l c hl L)).coeff j =
      algebraMap ℂ Kt (l⁻¹ ^ j) * affC l c hl ((coeffs L).coeff j) := by
  induction L using Found.Rt_induction with
  | hadd L M hL hM => rw [map_add, coeffs_add'', coeffs_add'', coeff_add, coeff_add, hL, hM,
      map_add, mul_add]
  | hmono n f =>
    have e : rotC l c hl (ncR f * dR ^ n) =
        ncR (algebraMap ℂ Kt (l⁻¹ ^ n) * affC l c hl f) * dR ^ n := by
      rw [map_mul, map_pow, rotC_ncR, rotC_dR]
      have : ∀ k : ℕ, (ncR (algebraMap ℂ Kt l⁻¹) * dR) ^ k =
          ncR (algebraMap ℂ Kt (l⁻¹ ^ k)) * dR ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih, mul_assoc, ← mul_assoc (dR ^ k), ← const_comm l⁻¹ (dR ^ k),
            ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← pow_succ, mul_assoc, ← pow_succ]
      rw [this, ← mul_assoc, ← map_mul, mul_comm (affC l c hl f)]
    rw [e, coeffs_mono, coeffs_mono, coeff_monomial, coeff_monomial]
    split_ifs <;> simp_all

theorem rotC_eq_of_rotInv {l c : ℂ} (hl : l ≠ 0) {L : Rt} (h : RotInvAt l c hl L) :
    rotC l c hl L = L := by
  apply (normalFormAddEquiv oreD).symm.injective
  change coeffs _ = coeffs _
  ext j
  rw [coeff_rotC, h j, Algebra.smul_def, ← mul_assoc, ← map_mul, ← mul_pow, inv_mul_cancel₀ hl,
    one_pow, map_one, one_mul]

theorem rotC_injective (l c : ℂ) (hl : l ≠ 0) : Function.Injective (rotC l c hl) := by
  rw [injective_iff_map_eq_zero]
  intro L hL
  apply (normalFormAddEquiv oreD).symm.injective
  change coeffs L = coeffs 0
  ext j
  have := coeff_rotC l c hl L j
  rw [hL, coeffs_zero', coeff_zero] at this
  rw [coeffs_zero', coeff_zero]
  have hl' : algebraMap ℂ Kt (l⁻¹ ^ j) ≠ 0 := (_root_.map_ne_zero _).2 (pow_ne_zero _ (inv_ne_zero hl))
  have h2 := (mul_eq_zero.1 this.symm).resolve_left hl'
  exact (affC l c hl).injective (by rw [h2, map_zero])

theorem rotC_zPull (l c : ℂ) (hl : l ≠ 0) {e : ℕ} (hle : l ^ e = 1) (hz : dKt (zK c e) ≠ 0)
    (T : Rt) : rotC l c hl (zPull (zK c e) hz T) = zPull (zK c e) hz T := by
  have hcomp : ((affC l c hl : Kt →ₐ[ℂ] Kt).comp (compK (zK c e) hz)) = compK (zK c e) hz := by
    apply Kt_algHom_ext
    rw [AlgHom.comp_apply, compK_X]
    exact affC_zK l c hl hle
  have hc : ∀ g, affC l c hl (compK (zK c e) hz g) = compK (zK c e) hz g :=
    fun g => congrArg (fun φ : Kt →ₐ[ℂ] Kt => φ g) hcomp
  have hdz : affC l c hl (dKt (zK c e)) = algebraMap ℂ Kt l⁻¹ * dKt (zK c e) := by
    have := dKt_affK l (c - l * c) hl (zK c e)
    rw [show affK l (c - l * c) hl (zK c e) = zK c e from affC_zK l c hl hle] at this
    change affC l c hl (dKt (zK c e)) = _
    calc affC l c hl (dKt (zK c e))
        = algebraMap ℂ Kt l⁻¹ * (algebraMap ℂ Kt l * affC l c hl (dKt (zK c e))) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hl, map_one, one_mul]
      _ = algebraMap ℂ Kt l⁻¹ * dKt (zK c e) := by rw [← this]
  have key : (rotC l c hl).comp (zPull (zK c e) hz) = zPull (zK c e) hz := by
    apply Rt_hom_ext
    · intro f
      rw [RingHom.comp_apply, zPull_ncR, rotC_ncR, hc]
    · rw [RingHom.comp_apply, zPull_dR, map_mul, rotC_ncR, rotC_dR, ← mul_assoc, ← map_mul,
        map_inv₀, hdz]
      congr 2
      have hl0 : algebraMap ℂ Kt l ≠ 0 := (_root_.map_ne_zero _).2 hl
      rw [map_inv₀]
      field_simp
  rw [← RingHom.comp_apply, key]

end DC1.H1C
