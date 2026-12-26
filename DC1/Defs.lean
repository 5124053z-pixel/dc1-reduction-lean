import Mathlib
import AlgebraicAnalysis.Weyl.Simplicity
import AlgebraicAnalysis.Weyl.Domain
import AlgebraicAnalysis.Ore.Associativity
import AlgebraicAnalysis.Weyl.Ore.ScalarAlgebra
import DC1.Der
import AlgebraicAnalysis.Weyl.BernsteinSymbol
import AlgebraicAnalysis.Weyl.Transposition
import AlgebraicAnalysis.Ore.Noetherian

/-!
# Basic objects of `dc1_paper_C.tex`

* `A` : the first Weyl algebra over `ℂ` (`WeylAlg ℂ 1` of `algebraicAnalysis`), with
  generators `tA` (coordinate) and `dA` (momentum), `[dA, tA] = 1`.
* `𝒟` : the skew field of fractions of `A` (left Ore localisation).
* `Kt` : `ℂ(t)` (as `FractionRing ℂ[X]`), with the derivation `d/dt`;
  `Rt` : `ℂ(t)[∂]`, the Ore extension; `ιR : Rt →+* 𝒟`.

Only definitions and the proof obligations needed to make them are here.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open scoped nonZeroDivisors

/-! ## The Weyl algebra -/

/-- The first Weyl algebra `A₁(ℂ)`. -/
abbrev A : Type := AlgebraicAnalysis.Weyl.WeylAlg ℂ 1

/-- The coordinate `t`. -/
def tA : A := AlgebraicAnalysis.Weyl.generator ℂ 1 (Sum.inl 0)

/-- The momentum `∂`. -/
def dA : A := AlgebraicAnalysis.Weyl.generator ℂ 1 (Sum.inr 0)

/-- The Dixmier conjecture `DC₁`: every `ℂ`-algebra endomorphism of `A₁(ℂ)` is bijective. -/
def DixmierOne : Prop := ∀ φ : A →ₐ[ℂ] A, Function.Bijective φ

/-! ## The skew field `𝒟 = Frac A` -/

/-- The left Ore condition for `A` (proof obligation). -/
theorem A_ore (r : A) (s : A⁰) : ∃ (r' : A) (s' : A⁰), (s' : A) * r = r' * s := by
  classical
  by_cases hr : r = 0
  · exact ⟨0, 1, by simp [hr]⟩
  have hs : (s : A) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have := AlgebraicAnalysis.Weyl.BernsteinSymbol.isNoetherian_right ℂ 1
  have hore := AlgebraicAnalysis.OreRightIntersection.rightOreCondition_of_isNoetherian (R := A)
  let τ := AlgebraicAnalysis.Weyl.Transposition.transpose ℂ 1
  have hτ0 : ∀ a : A, τ a = 0 ↔ a = 0 := by
    intro a
    constructor
    · intro h
      have h2 := congrArg τ h
      simp only [τ, AlgebraicAnalysis.Weyl.Transposition.transpose_transpose] at h2
      rw [h2]
      simp [AlgebraicAnalysis.Weyl.Transposition.transpose]
    · intro h; subst h; simp [τ, AlgebraicAnalysis.Weyl.Transposition.transpose]
  obtain ⟨x, y, hxy, hne⟩ := hore (a := τ r) (b := τ (s : A))
    (fun h => hr ((hτ0 r).mp h)) (fun h => hs ((hτ0 _).mp h))
  have hx : x ≠ 0 := by rintro rfl; simp at hne
  have hτx : τ x ≠ 0 := fun h => hx ((hτ0 x).mp h)
  refine ⟨τ y, ⟨τ x, mem_nonZeroDivisors_of_ne_zero hτx⟩, ?_⟩
  have h2 := congrArg τ hxy
  simp only [τ, AlgebraicAnalysis.Weyl.Transposition.transpose_mul,
    AlgebraicAnalysis.Weyl.Transposition.transpose_transpose] at h2
  exact h2

/-! ## `A → 𝒟` is injective -/


instance : OreLocalization.OreSet A⁰ :=
  OreLocalization.oreSetOfNoZeroDivisors
    (fun r s => Classical.choose (A_ore r s))
    (fun r s => Classical.choose (Classical.choose_spec (A_ore r s)))
    (fun r s => Classical.choose_spec (Classical.choose_spec (A_ore r s)))

/-- `𝒟 = Frac A`. -/
abbrev 𝒟 : Type := OreLocalization A⁰ A

/-- `A → 𝒟`. -/
abbrev ιA : A →+* 𝒟 := OreLocalization.numeratorRingHom

theorem ιA_injective : Function.Injective ιA := by
  have h := OreLocalization.numeratorHom_inj (R := A) (S := A⁰) (by
    intro s hs y hy
    exact (mul_eq_zero.mp hy).resolve_left (nonZeroDivisors.coe_ne_zero ⟨s, hs⟩))
  exact h


/-! ## `ℂ(t)` and `ℂ(t)[∂]` -/

/-- `ℂ(t)`. -/
abbrev Kt : Type := FractionRing ℂ[X]

/-- `d/dt` on `ℂ(t)`. -/
def dKt : Derivation ℂ Kt Kt := Der.extDer (Polynomial.derivative' (R := ℂ))

/-- `d/dt` as the derivation of an Ore extension. -/
def oreD : OreDivisionDerivation Kt where
  toFun := dKt
  map_zero' := dKt.map_zero
  map_add' := dKt.map_add
  leibniz' a b := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

/-- `ℂ(t)[∂]`. -/
abbrev Rt : Type := NormalOre oreD

/-- The coefficient-left normal form `Σ_j ℓ_j ∂^j` of an element of `ℂ(t)[∂]`. -/
def coeffs (L : Rt) : Kt[X] := (normalFormAddEquiv oreD).symm L

/-- `ℂ(t) ≃ RatFunc ℂ`. -/
def toRat : Kt ≃ₐ[ℂ[X]] RatFunc ℂ := FractionRing.algEquiv ℂ[X] (RatFunc ℂ)

/-- Degree at `t = ∞` of a rational function (`deg num - deg den`). -/
def intDeg (f : Kt) : ℤ := (toRat f).intDegree

/-- The coefficient of `t^n` in the Laurent expansion at `t = 0`. -/
def coeff0 (f : Kt) (n : ℤ) : ℂ := ((toRat f : RatFunc ℂ) : LaurentSeries ℂ).coeff n

/-! ## Embedding `ℂ(t)[∂]` into `𝒟` -/

/-- `ℂ[t] → 𝒟`. -/
def polyToD : ℂ[X] →+* 𝒟 := (ιA.comp (Polynomial.aeval tA).toRingHom)

namespace DefsAux

/-! ## The Weyl relation and `ℂ[t] → A` -/

theorem dA_tA : dA * tA = tA * dA + 1 := by
  have h := AlgebraicAnalysis.Weyl.freeWeylGenerator_commutator (k := ℂ)
    (Matrix.J (Fin 1) ℂ) (Sum.inr 0) (Sum.inl 0)
  simp [ringCommutator, Matrix.J, Matrix.fromBlocks] at h
  change dA * tA - tA * dA = 1 at h
  rw [← h]; abel

/-- The commutator with `dA`. -/
theorem dA_aeval (p : ℂ[X]) :
    dA * aeval tA p = aeval tA p * dA + aeval tA (derivative p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp [Algebra.commutes]
  | add p q hp hq =>
    simp only [map_add, mul_add, add_mul, hp, hq]; abel
  | monomial n a h =>
    have e : (C a * X ^ (n + 1) : ℂ[X]) = C a * X ^ n * X := by ring
    have e2 : derivative (C a * X ^ n * X) = derivative (C a * X ^ n) * X + C a * X ^ n := by
      rw [derivative_mul, derivative_X, mul_one]
    rw [e, map_mul, ← mul_assoc, h, e2]
    simp only [map_add, map_mul, aeval_X]
    rw [add_mul, mul_assoc, dA_tA]
    noncomm_ring

theorem aeval_tA_ne_zero {p : ℂ[X]} (hp : p ≠ 0) : aeval tA p ≠ 0 := by
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  by_cases hn : n = 0
  · subst hn
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at hp ⊢
    rw [aeval_C]
    intro hc
    have : p.coeff 0 = 0 := (algebraMap ℂ A).injective (by simpa using hc)
    exact hp (by simp [this])
  · intro h0
    have hd : (derivative p).natDegree < n := h ▸ Polynomial.natDegree_derivative_lt (h ▸ hn)
    have hd0 : derivative p ≠ 0 := by
      intro hd0
      have := Polynomial.derivative_eq_zero.mp hd0
      omega
    apply ih _ hd hd0 rfl
    have := dA_aeval p
    rw [h0, mul_zero, zero_mul, zero_add] at this
    exact this.symm

end DefsAux

open DefsAux in
theorem polyToD_ne_zero (p : ℂ[X]⁰) : polyToD p ≠ 0 := by
  intro h
  apply aeval_tA_ne_zero (nonZeroDivisors.coe_ne_zero p)
  apply ιA_injective
  rw [map_zero]
  exact h

/-- `ℂ(t) → 𝒟`. -/
def ratToD : Kt →+* 𝒟 :=
  OreLocalization.universalHom polyToD
    { toFun := fun s => Units.mk0 (polyToD s) (polyToD_ne_zero s)
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
    (fun _ => rfl)

namespace DefsAux


/-- The ring structure of `𝒟` coming from its division ring structure; used as a local
instance with high priority to avoid an instance diamond of `OreLocalization.instAdd`. -/
@[reducible] def ringD : Ring 𝒟 := DivisionRing.toRing

section
attribute [local instance 10000] ringD

/-! ## `ratToD` and the relation `[∂, c] = c'` -/

theorem ratToD_algebraMap (p : ℂ[X]) : ratToD (algebraMap ℂ[X] Kt p) = polyToD p := by
  have : algebraMap ℂ[X] Kt p = OreLocalization.numeratorHom p := rfl
  rw [this]; exact OreLocalization.universalHom_commutes _ _ _

theorem oreD_apply (c : Kt) : oreD c = dKt c := rfl

theorem oreD_algebraMap_poly (p : ℂ[X]) :
    oreD (algebraMap ℂ[X] Kt p) = algebraMap ℂ[X] Kt (derivative p) := by
  rw [oreD_apply, dKt, Der.extDer_algebraMap]
  rfl

theorem oreD_algebraMap (c : ℂ) : oreD (algebraMap ℂ Kt c) = 0 := dKt.map_algebraMap c

/-- The commutator with `∂` on `𝒟`. -/
def dD (x : 𝒟) : 𝒟 := ιA dA * x - x * ιA dA

theorem dD_mul (x y : 𝒟) : dD (x * y) = dD x * y + x * dD y := by
  unfold dD; noncomm_ring

theorem dD_polyToD (p : ℂ[X]) : dD (polyToD p) = polyToD (derivative p) := by
  have h := congrArg ιA (dA_aeval p)
  simp only [map_mul, map_add] at h
  change ιA dA * ιA (aeval tA p) - ιA (aeval tA p) * ιA dA = ιA (aeval tA (derivative p))
  rw [h]; abel

theorem ratToD_relation_aux (c : Kt) :
    ιA dA * ratToD c = ratToD c * ιA dA + ratToD (oreD c) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) c
  set c := algebraMap ℂ[X] Kt a / algebraMap ℂ[X] Kt b
  have hb' : algebraMap ℂ[X] Kt b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hcb : c * algebraMap ℂ[X] Kt b = algebraMap ℂ[X] Kt a := div_mul_cancel₀ _ hb'
  have h1 := congrArg dD (congrArg ratToD hcb)
  have h2 := congrArg ratToD (congrArg oreD hcb)
  rw [map_mul, dD_mul, ratToD_algebraMap, ratToD_algebraMap, dD_polyToD, dD_polyToD] at h1
  rw [OreDivisionDerivation.leibniz, map_add, map_mul, map_mul, oreD_algebraMap_poly,
    oreD_algebraMap_poly] at h2
  simp only [ratToD_algebraMap] at h2
  have hPb : polyToD b ≠ 0 := polyToD_ne_zero ⟨b, hb⟩
  have h3 : dD (ratToD c) * polyToD b = ratToD (oreD c) * polyToD b := by
    have := h1.trans h2.symm
    rw [add_comm (ratToD c * _)] at this
    exact add_right_cancel this
  have h4 := mul_right_cancel₀ hPb h3
  unfold dD at h4
  rw [← h4]; abel

end

end DefsAux

theorem ratToD_relation (c : Kt) :
    ιA dA * ratToD c = ratToD c * ιA dA + ratToD (oreD c) := by
  exact DefsAux.ratToD_relation_aux c

/-- `ℂ(t)[∂] → 𝒟`. -/
def ιR : Rt →+* 𝒟 := oreLift oreD ⟨ratToD, ιA dA, ratToD_relation⟩

/-! ## The action of `ℂ(t)[∂]` on `ℂ(t)` -/

/-- `ℂ(t) → End ℂ(t)` by multiplication. -/
def mulOp : Kt →+* Module.End ℂ Kt where
  toFun c := LinearMap.mulLeft ℂ c
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [add_mul]

theorem mulOp_relation (c : Kt) :
    (dKt.toLinearMap : Module.End ℂ Kt) * mulOp c = mulOp c * dKt.toLinearMap + mulOp (oreD c) := by
  ext f
  simp [mulOp, oreD, Derivation.leibniz, smul_eq_mul]
  ring

/-- The action of `ℂ(t)[∂]` on `ℂ(t)`. -/
def act : Rt →+* Module.End ℂ Kt := oreLift oreD ⟨mulOp, dKt.toLinearMap, mulOp_relation⟩

end DC1
