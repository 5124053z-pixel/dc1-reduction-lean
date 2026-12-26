import Mathlib

/-!
# Extending a derivation to the fraction field

Copied from `lean-wt/common/AiryFamily/CommonDer.lean` (section `ext`), namespace renamed.
-/

namespace DC1.Der

open TrivSqZeroExt

section ext

variable {K P : Type*} [Field K] [CommRing P] [IsDomain P] [Algebra K P]
  (d : Derivation K P P)

/-- `p ↦ p + ε d p` into the dual numbers over `Frac P`. -/
noncomputable def dualHom : P →+* TrivSqZeroExt (FractionRing P) (FractionRing P) where
  toFun p := inl (algebraMap P _ p) + inr (algebraMap P _ (d p))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext <;> simp [Derivation.leibniz, Algebra.smul_def]; ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [Algebra.smul_def]

theorem dualHom_units (y : nonZeroDivisors P) : IsUnit (dualHom d (y : P)) := by
  rw [isUnit_iff_isUnit_fst]
  simp only [dualHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, fst_add, fst_inl,
    fst_inr, add_zero]
  exact (IsLocalization.map_units (FractionRing P) y)

/-- the lift of `dualHom` to the fraction field -/
noncomputable def dualLift : FractionRing P →+* TrivSqZeroExt (FractionRing P) (FractionRing P) :=
  IsLocalization.lift (M := nonZeroDivisors P) (dualHom_units d)

theorem dualLift_algebraMap (p : P) :
    dualLift d (algebraMap P _ p) = inl (algebraMap P _ p) + inr (algebraMap P _ (d p)) :=
  IsLocalization.lift_eq _ p

theorem dualLift_fst (f : FractionRing P) : (dualLift d f).fst = f := by
  have h : (fstHom (FractionRing P) (FractionRing P) (FractionRing P)).toRingHom.comp (dualLift d)
      = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors P)
    ext p
    simp [dualLift_algebraMap]
  exact congrArg (fun g : FractionRing P →+* FractionRing P => g f) h

/-- The extension of `d` to `Frac P`. -/
noncomputable def extDer : Derivation K (FractionRing P) (FractionRing P) where
  toFun f := (dualLift d f).snd
  map_add' f g := by simp
  map_smul' c f := by
    have hc : algebraMap K (FractionRing P) c = algebraMap P _ (algebraMap K P c) :=
      IsScalarTower.algebraMap_apply K P _ c
    show (dualLift d (c • f)).snd = c • (dualLift d f).snd
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, snd_mul, hc, dualLift_algebraMap,
      dualLift_fst, Derivation.map_algebraMap]
    simp
  map_one_eq_zero' := by simp
  leibniz' f g := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, snd_mul, dualLift_fst, op_smul_eq_smul,
      smul_eq_mul]

theorem extDer_algebraMap (p : P) : extDer d (algebraMap P _ p) = algebraMap P _ (d p) := by
  show (dualLift d (algebraMap P _ p)).snd = _
  simp [dualLift_algebraMap, Algebra.smul_def]

end ext

end DC1.Der
