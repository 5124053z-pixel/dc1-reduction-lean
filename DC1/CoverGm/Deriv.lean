import Mathlib

/-!
# The derivation `θ = ξ d/dξ` on a finite extension of `ℂ(ξ)`
-/

namespace DC1.CoverGmAux

open Polynomial
open scoped TensorProduct

set_option linter.style.haveILetI false

/-- `θ = X d/dX` on `ℂ[X]`. -/
noncomputable def thetaPoly : Derivation ℂ ℂ[X] ℂ[X] := (X : ℂ[X]) • Polynomial.derivative'

theorem thetaPoly_apply (p : ℂ[X]) : thetaPoly p = X * derivative p := by
  simp [thetaPoly]

/-- Existence of the derivation `θ = ξ d/dξ` on `F`. -/
theorem exists_theta (F : Type*) [Field F] [Algebra ℂ[X] F] [Algebra (RatFunc ℂ) F]
    [IsScalarTower ℂ[X] (RatFunc ℂ) F] [FiniteDimensional (RatFunc ℂ) F] :
    ∃ D : F →+ F, (∀ a b, D (a * b) = a * D b + b * D a) ∧
      ∀ p : ℂ[X], D (algebraMap ℂ[X] F p) = algebraMap ℂ[X] F (X * derivative p) := by
  letI : Algebra ℂ F := ((algebraMap ℂ[X] F).comp (algebraMap ℂ ℂ[X])).toAlgebra
  haveI : IsScalarTower ℂ ℂ[X] F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FormallyEtale ℂ[X] (RatFunc ℂ) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors ℂ[X])
  haveI : Algebra.IsSeparable (RatFunc ℂ) F := Algebra.IsSeparable.of_integral _ _
  haveI : Algebra.FormallyEtale (RatFunc ℂ) F := Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale ℂ[X] F := Algebra.FormallyEtale.comp ℂ[X] (RatFunc ℂ) F
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ ℂ[X] F
  let g : Ω[ℂ[X]⁄ℂ] →ₗ[ℂ[X]] F :=
    (Algebra.linearMap ℂ[X] F).comp thetaPoly.liftKaehlerDifferential
  let G : F ⊗[ℂ[X]] Ω[ℂ[X]⁄ℂ] →ₗ[F] F := LinearMap.liftBaseChange F g
  let L : Ω[F⁄ℂ] →ₗ[F] F := G.comp e.symm.toLinearMap
  let D : Derivation ℂ F F := L.compDer (KaehlerDifferential.D ℂ F)
  refine ⟨D.toLinearMap.toAddMonoidHom, fun a b => ?_, fun p => ?_⟩
  · simp [D, Derivation.leibniz, smul_eq_mul]
  · change L (KaehlerDifferential.D ℂ F (algebraMap ℂ[X] F p)) = _
    have h1 : e.symm (KaehlerDifferential.D ℂ F (algebraMap ℂ[X] F p)) =
        1 ⊗ₜ KaehlerDifferential.D ℂ ℂ[X] p :=
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap ℂ ℂ[X] F p
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, h1, G,
      LinearMap.liftBaseChange_tmul, one_smul, g, Derivation.liftKaehlerDifferential_comp_D,
      Algebra.linearMap_apply, thetaPoly_apply]

end DC1.CoverGmAux
