import DC1.Found.Gen
import AlgebraicAnalysis.Weyl.BernsteinSymbol
import AlgebraicAnalysis.Weyl.Transposition
import AlgebraicAnalysis.Ore.Noetherian

/-!
# Foundations: proofs of the obligations of `DC1/Defs.lean` and the first part of
`DC1/Found/API.lean`

Primed names have statements identical to the corresponding fixed (`sorry`) theorems.
-/

noncomputable section

namespace DC1.Found

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open scoped nonZeroDivisors

/-- The ring structure of `𝒟` coming from its division ring structure; used as a local
instance with high priority to avoid an instance diamond of `OreLocalization.instAdd`. -/
@[reducible] def ringD : Ring 𝒟 := DivisionRing.toRing

attribute [local instance 10000] ringD

/-! ## The left Ore condition for `A` -/

theorem _root_.DC1.A_ore' (r : A) (s : A⁰) : ∃ (r' : A) (s' : A⁰), (s' : A) * r = r' * s := by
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

theorem _root_.DC1.ιA_injective' : Function.Injective ιA := by
  have h := OreLocalization.numeratorHom_inj (R := A) (S := A⁰) (by
    intro s hs y hy
    exact (mul_eq_zero.mp hy).resolve_left (nonZeroDivisors.coe_ne_zero ⟨s, hs⟩))
  exact h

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

theorem _root_.DC1.polyToD_ne_zero' (p : ℂ[X]⁰) : polyToD p ≠ 0 := by
  intro h
  apply aeval_tA_ne_zero (nonZeroDivisors.coe_ne_zero p)
  apply ιA_injective'
  rw [map_zero]
  exact h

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

theorem _root_.DC1.ratToD_relation' (c : Kt) :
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
  have hPb : polyToD b ≠ 0 := polyToD_ne_zero' ⟨b, hb⟩
  have h3 : dD (ratToD c) * polyToD b = ratToD (oreD c) * polyToD b := by
    have := h1.trans h2.symm
    rw [add_comm (ratToD c * _)] at this
    exact add_right_cancel this
  have h4 := mul_right_cancel₀ hPb h3
  unfold dD at h4
  rw [← h4]; abel

/-! ## `ιR` on generators -/

theorem _root_.DC1.ιR_tR' : ιR tR = ιA tA := by
  simp [ιR, tR, ratToD_algebraMap, polyToD]

theorem _root_.DC1.ιR_dR' : ιR dR = ιA dA := by
  simp [ιR, dR]

theorem ιR_coeff (c : Kt) : ιR (normalCoefficient oreD c) = ratToD c := by
  simp [ιR]

/-! ## The map `A → ℂ(t)[∂]` -/

/-- The scalar algebra structure on `ℂ(t)[∂]` (local). -/
@[reducible] def RtAlgebra : Algebra ℂ Rt :=
  AlgebraicAnalysis.Weyl.Ore.ScalarAlgebra.normalOreAlgebra oreD oreD_algebraMap

attribute [local instance] RtAlgebra

theorem dR_tR : dR * tR = tR * dR + 1 := by
  have h := normalVariable_mul_coefficient oreD (algebraMap ℂ[X] Kt Polynomial.X)
  rw [oreD_algebraMap_poly, derivative_X, map_one, map_one] at h
  exact h

/-- Generator images. -/
def zR : AlgebraicAnalysis.Weyl.PhaseVar 1 → Rt := Sum.elim (fun _ => tR) (fun _ => dR)

theorem zR_comm (i j : AlgebraicAnalysis.Weyl.PhaseVar 1) :
    ringCommutator (zR i) (zR j) = algebraMap ℂ Rt (Matrix.J (Fin 1) ℂ i j) := by
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [ringCommutator, Matrix.J, Matrix.fromBlocks, zR, dR_tR]

/-- `A → ℂ(t)[∂]`, `t ↦ t`, `∂ ↦ ∂`. -/
def jAlg : A →ₐ[ℂ] Rt :=
  AlgebraicAnalysis.Weyl.Universal.freeWeylLift (Matrix.J (Fin 1) ℂ) zR zR_comm

/-- `A → ℂ(t)[∂]` as a ring map. -/
def jA : A →+* Rt := jAlg.toRingHom

theorem jA_tA : jA tA = tR := by
  simp [jA, jAlg, tA, zR]

theorem jA_dA : jA dA = dR := by
  simp [jA, jAlg, dA, zR]

theorem jA_algebraMap (c : ℂ) : jA (algebraMap ℂ A c) = normalCoefficient oreD (algebraMap ℂ Kt c) := by
  simp [jA, AlgebraicAnalysis.Weyl.Ore.ScalarAlgebra.normalOreAlgebra_algebraMap]

theorem jA_aeval (p : ℂ[X]) : jA (aeval tA p) = normalCoefficient oreD (algebraMap ℂ[X] Kt p) := by
  have : jA.comp (aeval tA).toRingHom = (normalCoefficient oreD).comp (algebraMap ℂ[X] Kt) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [jA_algebraMap, IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt]
    · simp [jA_tA, tR]
  exact congrArg (fun f : ℂ[X] →+* Rt => f p) this

theorem ιR_jA (a : A) : ιR (jA a) = ιA a := by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ _ a
  induction w using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, jA_algebraMap, ιR_coeff, IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt,
      ratToD_algebraMap]
    simp [polyToD]
  | grade1 i =>
    rcases i with i | i <;> fin_cases i
    · exact (congrArg ιR jA_tA).trans ιR_tR'
    · exact (congrArg ιR jA_dA).trans ιR_dR'
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy, map_mul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]

/-! ## Clearing denominators; injectivity of `ιR` -/

theorem Rt_induction {P : Rt → Prop} (hadd : ∀ L M, P L → P M → P (L + M))
    (hmono : ∀ (n : ℕ) (c : Kt), P (normalCoefficient oreD c * dR ^ n)) (L : Rt) : P L := by
  obtain ⟨p, rfl⟩ := normalForm_surjective oreD L
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [normalForm_add]; exact hadd _ _ hp hq
  | monomial n c => rw [normalForm_monomial]; exact hmono n c

theorem algebraMap_ne_zero {q : ℂ[X]} (hq : q ≠ 0) : algebraMap ℂ[X] Kt q ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] Kt)).mpr hq

theorem exists_clear (L : Rt) : ∃ q : ℂ[X], q ≠ 0 ∧ ∃ a : A,
    normalCoefficient oreD (algebraMap ℂ[X] Kt q) * L = jA a := by
  refine Rt_induction (P := fun L => ∃ q : ℂ[X], q ≠ 0 ∧ ∃ a : A,
    normalCoefficient oreD (algebraMap ℂ[X] Kt q) * L = jA a) ?_ ?_ L
  · rintro L M ⟨q1, hq1, a1, h1⟩ ⟨q2, hq2, a2, h2⟩
    refine ⟨q1 * q2, mul_ne_zero hq1 hq2, aeval tA q2 * a1 + aeval tA q1 * a2, ?_⟩
    rw [map_add, map_mul jA, map_mul jA, jA_aeval, jA_aeval, ← h1, ← h2, map_mul, map_mul, mul_add,
      ← mul_assoc, ← mul_assoc, ← map_mul (normalCoefficient oreD) (algebraMap ℂ[X] Kt q2),
      mul_comm (algebraMap ℂ[X] Kt q2), map_mul]
  · intro n c
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) c
    have hb' := algebraMap_ne_zero (nonZeroDivisors.ne_zero hb)
    refine ⟨b, nonZeroDivisors.ne_zero hb, aeval tA a * dA ^ n, ?_⟩
    rw [map_mul, map_pow, jA_aeval, jA_dA, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hb']

theorem ιR_ne_zero' {L : Rt} (hL : L ≠ 0) : ιR L ≠ 0 := by
  obtain ⟨q, hq, a, h⟩ := exists_clear L
  have hqK := algebraMap_ne_zero hq
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    apply hL
    have := congrArg (normalCoefficient oreD (algebraMap ℂ[X] Kt q)⁻¹ * ·) h
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hqK, map_one, one_mul, mul_zero] at this
    exact this
  intro h0
  apply ha
  apply ιA_injective'
  rw [← ιR_jA, ← h, map_mul, h0, mul_zero, map_zero]

theorem _root_.DC1.ιR_injective' : Function.Injective ιR :=
  (injective_iff_map_eq_zero ιR).mpr fun L h => by
    by_contra hL; exact ιR_ne_zero' hL h

theorem Rt_mul_ne_zero {L M : Rt} (hL : L ≠ 0) (hM : M ≠ 0) : L * M ≠ 0 := by
  intro h
  have := congrArg ιR h
  rw [map_mul, map_zero] at this
  exact mul_ne_zero (ιR_ne_zero' hL) (ιR_ne_zero' hM) this

theorem jA_ne_zero {a : A} (ha : a ≠ 0) : jA a ≠ 0 := fun h =>
  ha (ιA_injective' (by rw [← ιR_jA, h, map_zero, map_zero]))

theorem ιA_ne_zero {a : A} (ha : a ≠ 0) : ιA a ≠ 0 := fun h =>
  ha (ιA_injective' (by rw [h, map_zero]))

theorem _root_.DC1.exists_rep' (x : 𝒟) : ∃ L M : Rt, IsRep x L M := by
  induction x using OreLocalization.ind with
  | _ r s =>
  have hs : (s : A) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  refine ⟨jA r, jA s, jA_ne_zero hs, ?_⟩
  rw [ιR_jA, ιR_jA]
  have h1 : ιA (s : A) * (r /ₒ s) = ιA r := OreLocalization.mul_cancel
  rw [← h1, inv_mul_cancel_left₀ (ιA_ne_zero hs)]

/-- Left common multiples in `ℂ(t)[∂]`. -/
theorem Rt_ore {L N : Rt} (hL : L ≠ 0) (hN : N ≠ 0) :
    ∃ U V : Rt, U ≠ 0 ∧ V ≠ 0 ∧ U * L = V * N := by
  obtain ⟨V, U, hU, h⟩ := exists_rep' (ιR L * (ιR N)⁻¹)
  have hUL : ιR U * ιR L = ιR V * ιR N := by
    have e : ιR L = (ιR U)⁻¹ * ιR V * ιR N := by
      rw [← h, inv_mul_cancel_right₀ (ιR_ne_zero' hN)]
    rw [e, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (ιR_ne_zero' hU), one_mul]
  have hV : V ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hUL
    exact mul_ne_zero (ιR_ne_zero' hU) (ιR_ne_zero' hL) hUL
  exact ⟨U, V, hU, hV, ιR_injective' (by rw [map_mul, map_mul, hUL])⟩

/-! ## Extension of multiplicative functions to `𝒟` -/

theorem _root_.DC1.IsRep.mul_eqF {x : 𝒟} {L M : Rt} (h : IsRep x L M) : ιR M * x = ιR L := by
  rw [h.2, mul_inv_cancel_left₀ (ιR_ne_zero' h.1)]

section extend

variable (f : Rt → ℤ) (hf : ∀ L M : Rt, L ≠ 0 → M ≠ 0 → f (L * M) = f L + f M)
include hf

theorem rep_value_eq {x : 𝒟} {L M L0 M0 : Rt} (h : IsRep x L M) (hL : L ≠ 0)
    (h0 : IsRep x L0 M0) : f L0 - f M0 = f L - f M := by
  have hx : x ≠ 0 := by
    rw [h.2]; exact mul_ne_zero (inv_ne_zero (ιR_ne_zero' h.1)) (ιR_ne_zero' hL)
  have hL0 : L0 ≠ 0 := by rintro rfl; apply hx; rw [h0.2, map_zero, mul_zero]
  obtain ⟨U, V, hU, hV, hUV⟩ := Rt_ore h.1 h0.1
  have key : V * L0 = U * L := by
    apply ιR_injective'
    rw [map_mul, map_mul, ← h0.mul_eqF, ← h.mul_eqF, ← mul_assoc, ← mul_assoc, ← map_mul,
      ← map_mul, hUV]
  have k1 := hf V L0 hV hL0
  have k2 := hf U L hU hL
  have k3 := hf U M hU h.1
  have k4 := hf V M0 hV h0.1
  rw [key] at k1; rw [hUV] at k3
  omega

theorem extendD_eq {x : 𝒟} {L M : Rt} (h : IsRep x L M) (hL : L ≠ 0) :
    extendD f x = f L - f M := by
  have hex : ∃ L M, IsRep x L M := ⟨L, M, h⟩
  unfold extendD
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact rep_value_eq f hf h hL (Classical.choose_spec (Classical.choose_spec hex))

theorem extendD_mul {x y : 𝒟} (hx : x ≠ 0) (hy : y ≠ 0) :
    extendD f (x * y) = extendD f x + extendD f y := by
  obtain ⟨L, M, hxr⟩ := exists_rep' x
  obtain ⟨K, N, hyr⟩ := exists_rep' y
  have hL : L ≠ 0 := by rintro rfl; apply hx; rw [hxr.2, map_zero, mul_zero]
  have hK : K ≠ 0 := by rintro rfl; apply hy; rw [hyr.2, map_zero, mul_zero]
  obtain ⟨U, V, hU, hV, hUV⟩ := Rt_ore hL hyr.1
  have hrep : IsRep (x * y) (V * K) (U * M) := by
    refine ⟨Rt_mul_ne_zero hU hxr.1, ?_⟩
    rw [eq_inv_mul_iff_mul_eq₀ (ιR_ne_zero' (Rt_mul_ne_zero hU hxr.1)), map_mul, map_mul,
      mul_assoc, ← mul_assoc (ιR M), hxr.mul_eqF, ← mul_assoc, ← map_mul, hUV, map_mul,
      mul_assoc, hyr.mul_eqF]
  rw [extendD_eq f hf hrep (Rt_mul_ne_zero hV hK), extendD_eq f hf hxr hL,
    extendD_eq f hf hyr hK, hf V K hV hK, hf U M hU hxr.1]
  have := hf U L hU hL
  have := hf V N hV hyr.1
  rw [hUV] at *
  omega

end extend

end DC1.Found
