import DC1.CoverGm.Eigen
import DC1.CoverGm.Deriv

/-!
# `cover_Gm'`: proof of `DC1.H1Cover.CoverGm`

A finite extension `F/ℂ(ξ)` unramified over every point `ξ = c ≠ 0` is `ℂ(ξ)(s)`, `s^d = ξ`.
See `PLAN.md` for the route (local finiteness of `D = ξ d/dξ`, eigenvectors).
-/

namespace DC1.CoverGmAux

open Polynomial FunctionField IsDedekindDomain

set_option linter.style.haveILetI false

/-- Same type as `DC1.H1Cover.cover_Gm` (the body of `DC1.H1Cover.CoverGm`, unfolded, so that
this file does not import `DC1.H1.CoverGm`; `DC1.H1.CoverGm` may import this file and close
`cover_Gm` by `DC1.CoverGmAux.cover_Gm'`). -/
theorem cover_Gm' :
    ∀ (F : Type) [Field F] [Algebra (RatFunc ℂ) F] [Algebra ℂ[X] F]
      [IsScalarTower ℂ[X] (RatFunc ℂ) F] [FiniteDimensional (RatFunc ℂ) F],
      (∀ q : Ideal (integralClosure ℂ[X] F), q.IsPrime → q ≠ ⊥ →
          q.under ℂ[X] ≠ Ideal.span {(X : ℂ[X])} → q.ramificationIdx ℂ[X] = 1) →
      ∃ (d : ℕ) (s : F), 0 < d ∧ s ^ d = algebraMap (RatFunc ℂ) F RatFunc.X ∧
        IntermediateField.adjoin (RatFunc ℂ) {s} = ⊤ := by
  intro F _ _ _ _ _ hram
  letI : Algebra ℂ F := ((algebraMap ℂ[X] F).comp (algebraMap ℂ ℂ[X])).toAlgebra
  haveI : IsScalarTower ℂ ℂ[X] F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨D0, hL, hD0⟩ := exists_theta F
  let D : Derivation ℤ F F := Derivation.mk' D0.toIntLinearMap
    (fun a b => by simp only [AddMonoidHom.coe_toIntLinearMap, hL, smul_eq_mul])
  have hD : ∀ p : ℂ[X], D (algebraMap ℂ[X] F p) = algebraMap ℂ[X] F (X * derivative p) := hD0
  have hram' : ∀ w : HeightOneSpectrum (ringOfIntegers ℂ F),
      w.asIdeal.under ℂ[X] ≠ Ideal.span {X} → w.asIdeal.ramificationIdx ℂ[X] = 1 :=
    fun w hw => hram w.asIdeal w.isPrime w.ne_bot hw
  obtain ⟨d, s, hd, hs, hadj⟩ := exists_kummer D hD hram'
  refine ⟨d, s, hd, ?_, hadj⟩
  rw [hs, IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) F, RatFunc.algebraMap_X]

end DC1.CoverGmAux
