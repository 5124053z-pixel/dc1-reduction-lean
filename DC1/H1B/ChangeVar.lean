import DC1.H1B.Ode
import DC1.H1B.Pull
import DC1.Reduction.Translate

/-!
# Change of variables `x - g₀ = u(ξ̃)` with `z(x) = ξ̃^ℓ`

Given `η ∈ ξ ℂ[[ξ]]` with `η'(0) ≠ 0` and `η^ℓ = lser (z(x + g₀))`, the substitution
`psi η` intertwines the action of `(ξ ↦ ξ^ℓ)^* P` with that of the translate of `z^* P`
(`intertwine`), and pulls back lattices to lattices (`lattice_pullback`).
-/

noncomputable section

namespace DC1.H1B

open DC1 DC1.HalfInt DC1.H1Band AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity
  OreLocalization Polynomial
open scoped nonZeroDivisors

local notation "ι" => algebraMap ℂ[X] Kt

theorem actL_ncR (c : Kt) (u : LS) : actL (ncR c) u = lser c * u := by
  show (actM 0 (ncR c) (Cl u)) 0 = _
  rw [actM, oreLift_coefficient]
  simp [mulM, Cl]

theorem actL_dR (u : LS) : actL dR u = dLS u := by
  show (actM 0 dR (Cl u)) 0 = _
  rw [actM, dR, oreLift_variable]
  show tinv * (thetaL 0 (Cl u 0) + (((0 : ℕ) : ℂ) + 1) • Cl u 1) = tinv * thetaL 0 u
  simp [Cl]

theorem actL_add (L L' : Rt) : actL (L + L') = actL L + actL L' := by
  ext u : 1
  show (actM 0 (L + L') (Cl u)) 0 = (actM 0 L (Cl u)) 0 + (actM 0 L' (Cl u)) 0
  rw [map_add]; rfl

theorem transR_dR (g₀ : ℂ) : transR g₀ dR = dR := by
  rw [transR]; exact oreLift_variable oreD _

theorem transK_ι (g₀ : ℂ) (p : ℂ[X]) : transK g₀ (ι p) = ι (p.comp (X + C g₀)) :=
  transK_algebraMap g₀ p

theorem transK_algebraMap_C (g₀ c : ℂ) : transK g₀ (algebraMap ℂ Kt c) = algebraMap ℂ Kt c := by
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, transK_ι, Polynomial.algebraMap_eq, C_comp]

variable (g₀ : ℂ) {z : Kt} (hz : dKt z ≠ 0) {l : ℕ} (hx : dKt (ι X ^ l) ≠ 0)
  {η : LS} (hη1 : η ∈ ballLS 1) (hη0 : η ≠ 0) (hηl : η ^ l = lser (transK g₀ z))

include hηl in
theorem psi_lser_comp (c : Kt) :
    psi η hη1 hη0 (lser (compK (ι X ^ l) hx c)) = lser (transK g₀ (compK z hz c)) := by
  have key : ((psi η hη1 hη0).comp lser).comp ((compK (ι X ^ l) hx : Kt →ₐ[ℂ] Kt) : Kt →+* Kt) =
      (lser.comp (transK g₀ : Kt →+* Kt)).comp ((compK z hz : Kt →ₐ[ℂ] Kt) : Kt →+* Kt) := by
    apply IsLocalization.ringHom_ext ℂ[X]⁰
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      show psi η hη1 hη0 (lser (compK (ι X ^ l) hx (algebraMap ℂ Kt c))) =
        lser (transK g₀ (compK z hz (algebraMap ℂ Kt c)))
      rw [AlgHom.commutes, AlgHom.commutes, transK_algebraMap_C, lser_algebraMap_C, psi_C]
    · simp only [RingHom.comp_apply]
      show psi η hη1 hη0 (lser (compK (ι X ^ l) hx (ι X))) = lser (transK g₀ (compK z hz (ι X)))
      rw [compK_X, compK_X, map_pow, lser_X, map_pow, psi_X, hηl]
  exact congrArg (fun φ : Kt →+* LS => φ c) key

include hηl in
/-- `ψ ∘ (ξ ↦ ξ^ℓ)^* P = τ_{g₀}(z^* P) ∘ ψ` on `ℂ((ξ))`. -/
theorem intertwine (P : Rt) (v : LS) :
    psi η hη1 hη0 (actL (zPull (ι X ^ l) hx P) v) =
      actL (transR g₀ (zPull z hz P)) (psi η hη1 hη0 v) := by
  let S : Rt → Prop := fun P => ∀ v, psi η hη1 hη0 (actL (zPull (ι X ^ l) hx P) v) =
      actL (transR g₀ (zPull z hz P)) (psi η hη1 hη0 v)
  have hadd : ∀ P Q, S P → S Q → S (P + Q) := by
    intro P Q hP hQ v
    simp only [map_add, actL_add, LinearMap.add_apply, hP v, hQ v]
  have hmul : ∀ P Q, S P → S Q → S (P * Q) := by
    intro P Q hP hQ v
    simp only [map_mul, actL_mul, LinearMap.comp_apply]
    rw [hP, hQ]
  have hc : ∀ c, S (ncR c) := by
    intro c v
    rw [zPull_ncR, zPull_ncR, transR_ncR, actL_ncR, actL_ncR, map_mul,
      psi_lser_comp g₀ hz hx hη1 hη0 hηl]
  have hd : S dR := by
    intro v
    rw [zPull_dR, zPull_dR, map_mul, transR_ncR, transR_dR, actL_mul, actL_mul, LinearMap.comp_apply,
      LinearMap.comp_apply, actL_dR, actL_dR, actL_ncR, actL_ncR, map_mul, dLS_psi]
    -- `ψ(lser (ℓ x^{ℓ-1})⁻¹) = lser (z₀')⁻¹ · η'`
    have h1 : dLS η * psi η hη1 hη0 (lser (dKt (ι X ^ l))) = lser (transK g₀ (dKt z)) := by
      rw [lser_dKt, ← dLS_psi, map_pow, lser_X, map_pow, psi_X, hηl, ← dKt_transK, lser_dKt]
    have hne : lser (dKt (ι X ^ l)) ≠ 0 := (_root_.map_ne_zero lser).2 hx
    have hne' : psi η hη1 hη0 (lser (dKt (ι X ^ l))) ≠ 0 := (_root_.map_ne_zero _).2 hne
    rw [map_inv₀, map_inv₀, map_inv₀, map_inv₀, ← h1]
    have hdη : dLS η ≠ 0 := by
      intro h; rw [h, zero_mul] at h1
      exact hz (by
        have := h1.symm
        rw [map_eq_zero_iff _ lser.injective, map_eq_zero_iff _ (transK g₀).injective] at this
        exact this)
    field_simp
  have hmono : ∀ (n : ℕ) (c : Kt), S (ncR c * dR ^ n) := by
    intro n c
    refine hmul _ _ (hc c) ?_
    induction n with
    | zero =>
      rw [pow_zero, ← map_one ncR]; exact hc 1
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hd
  exact Found.Rt_induction hadd hmono P v

/-- `psi` as a `ℂ`-linear map. -/
def psiL : LS →ₗ[ℂ] LS where
  toFun := psi η hη1 hη0
  map_add' := map_add _
  map_smul' := psi_smul hη1 hη0

include hηl in
/-- Lattices at `x = g₀` pull back to lattices in `ℂ((ξ̃))`. -/
theorem lattice_pullback (hη : η.coeff 1 ≠ 0) (L : Submodule ℂ LS) (M : ℕ)
    (hlo : ballLS M ≤ L) (hhi : L ≤ ballLS (-(M : ℤ))) :
    ballLS M ≤ L.comap (psiL hη1 hη0) ∧ L.comap (psiL hη1 hη0) ≤ ballLS (-(M : ℤ)) ∧
      ∀ P : Rt, (∀ u ∈ L, actL (transR g₀ (zPull z hz P)) u ∈ L) →
        ∀ u ∈ L.comap (psiL hη1 hη0), actL (zPull (ι X ^ l) hx P) u ∈ L.comap (psiL hη1 hη0) := by
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun P hP u hu => ?_⟩
  · exact hlo ((psi_mem_ballLS_iff hη1 hη0 hη M u).2 hu)
  · exact (psi_mem_ballLS_iff hη1 hη0 hη _ u).1 (hhi hu)
  · show psi η hη1 hη0 _ ∈ L
    rw [intertwine g₀ hz hx hη1 hη0 hηl]
    exact hP _ hu

end DC1.H1B
