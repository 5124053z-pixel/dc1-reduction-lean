import DC1.Found.API
import DC1.Minimal.Valuation

/-!
# Lemma `C:lem:K3` (valuation part): `v_{ρ,σ}(L) ≥ 0` for `0 ≠ L ∈ End(J)`

Proof (a variant of the paper's, without associated graded rings):
1. `v_{ρ,σ} ≥ 0` on `A ∖ 0`: the image of `A` in `ℂ(t)[∂]` lies in the additive span `polyOps` of
   the `p(t) ∂ⁿ`, `p ∈ ℂ[t]`, whose nonzero elements have a nonzero polynomial coefficient.
2. A fractional right ideal `J` has a common left denominator: `c J ⊂ A` with `c ≠ 0`.
3. For `0 ≠ j ∈ J`, `c Lⁿ j ∈ A ∖ 0`, so `v(c) + n v(L) + v(j) ≥ 0` for all `n`; hence `v(L) ≥ 0`.

The full Lemma K3 (the leading form `ℓ_{ρ,σ}(L)` is a polynomial) is not proved here.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open scoped nonZeroDivisors

/-! ## Step 1: `v ≥ 0` on `A` -/

theorem coeffs_normalForm (p : Kt[X]) : coeffs (normalForm oreD p) = p :=
  (normalFormAddEquiv oreD).symm_apply_apply p

/-- The operators `p(t) ∂ⁿ` with `p ∈ ℂ[t]`. -/
def polyMonomials : Set Rt :=
  {L | ∃ (p : ℂ[X]) (n : ℕ), L = normalCoefficient oreD (algebraMap ℂ[X] Kt p) * dR ^ n}

/-- Operators with polynomial coefficients (as an additive span). -/
def polyOps : AddSubmonoid Rt := AddSubmonoid.closure polyMonomials

theorem coeffs_polyMonomial (p : ℂ[X]) (n : ℕ) :
    coeffs (normalCoefficient oreD (algebraMap ℂ[X] Kt p) * dR ^ n) =
      monomial n (algebraMap ℂ[X] Kt p) := by
  rw [dR, ← normalForm_monomial, coeffs_normalForm]

theorem polyOps_coeff {L : Rt} (hL : L ∈ polyOps) (j : ℕ) :
    ∃ p : ℂ[X], (coeffs L).coeff j = algebraMap ℂ[X] Kt p := by
  induction hL using AddSubmonoid.closure_induction with
  | mem L h =>
    obtain ⟨p, n, rfl⟩ := h
    rw [coeffs_polyMonomial, Polynomial.coeff_monomial]
    split_ifs
    · exact ⟨p, rfl⟩
    · exact ⟨0, by simp⟩
  | zero => exact ⟨0, by rw [show coeffs 0 = 0 from map_zero _]; simp⟩
  | add L L' _ _ h h' =>
    obtain ⟨p, hp⟩ := h; obtain ⟨p', hp'⟩ := h'
    exact ⟨p + p', by rw [coeffs_add, Polynomial.coeff_add, hp, hp', map_add]⟩

theorem intDeg_algebraMap (p : ℂ[X]) : intDeg (algebraMap ℂ[X] Kt p) = p.natDegree := by
  unfold intDeg
  rw [AlgEquiv.commutes]
  exact RatFunc.intDegree_polynomial

theorem vR_nonneg_of_polyOps (ρ σ : ℕ) {L : Rt} (hL : L ∈ polyOps) (h0 : L ≠ 0) :
    0 ≤ vR ρ σ L := by
  obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr (coeffs_ne_zero h0)
  have h := le_vR (ρ := ρ) (σ := σ) hj
  obtain ⟨p, hp⟩ := polyOps_coeff hL j
  rw [hp, intDeg_algebraMap] at h
  have : (0 : ℤ) ≤ (ρ : ℤ) * (p.natDegree : ℤ) + (σ : ℤ) * j := by positivity
  linarith

theorem polyOps_mul_mem_of_mono {M : Rt}
    (hM : ∀ p n, M * (normalCoefficient oreD (algebraMap ℂ[X] Kt p) * dR ^ n) ∈ polyOps)
    {L : Rt} (hL : L ∈ polyOps) : M * L ∈ polyOps := by
  induction hL using AddSubmonoid.closure_induction with
  | mem L h => obtain ⟨p, n, rfl⟩ := h; exact hM p n
  | zero => rw [mul_zero]; exact zero_mem _
  | add L L' _ _ h h' => rw [mul_add]; exact add_mem h h'

theorem mono_mem (p : ℂ[X]) (n : ℕ) :
    normalCoefficient oreD (algebraMap ℂ[X] Kt p) * dR ^ n ∈ polyOps :=
  AddSubmonoid.subset_closure ⟨p, n, rfl⟩

theorem one_mem_polyOps : (1 : Rt) ∈ polyOps := by
  have := mono_mem 1 0
  rwa [map_one, map_one, pow_zero, one_mul] at this

theorem coeff_mul_polyOps (q : ℂ[X]) {L : Rt} (hL : L ∈ polyOps) :
    normalCoefficient oreD (algebraMap ℂ[X] Kt q) * L ∈ polyOps := by
  refine polyOps_mul_mem_of_mono (fun p n => ?_) hL
  rw [← mul_assoc, ← map_mul, ← map_mul]
  exact mono_mem _ _

theorem tR_mul_polyOps {L : Rt} (hL : L ∈ polyOps) : tR * L ∈ polyOps :=
  coeff_mul_polyOps Polynomial.X hL

theorem oreD_algebraMap (p : ℂ[X]) :
    oreD (algebraMap ℂ[X] Kt p) = algebraMap ℂ[X] Kt (Polynomial.derivative p) := by
  show dKt (algebraMap ℂ[X] Kt p) = _
  rw [dKt, Der.extDer_algebraMap]
  rfl

theorem dR_mul_polyOps {L : Rt} (hL : L ∈ polyOps) : dR * L ∈ polyOps := by
  refine polyOps_mul_mem_of_mono (fun p n => ?_) hL
  rw [← mul_assoc, dR, normalVariable_mul_coefficient, add_mul, mul_assoc, ← pow_succ',
    oreD_algebraMap]
  exact add_mem (mono_mem _ _) (mono_mem _ _)

theorem ιR_normalCoefficient (b : Kt) : ιR (normalCoefficient oreD b) = ratToD b := by
  unfold ιR; exact oreLift_coefficient _ _ _

theorem ratToD_algebraMap (p : ℂ[X]) : ratToD (algebraMap ℂ[X] Kt p) = polyToD p := by
  unfold ratToD
  exact OreLocalization.universalHom_commutes _ _ _

theorem ιA_algebraMap (c : ℂ) :
    ιA (algebraMap ℂ A c) =
      ιR (normalCoefficient oreD (algebraMap ℂ[X] Kt (Polynomial.C c))) := by
  rw [ιR_normalCoefficient, ratToD_algebraMap]
  simp [polyToD]

/-- The image of `A` in `𝒟` lies in `ιR (polyOps)`. -/
theorem ιA_mem_polyOps (a : A) : ∃ L ∈ polyOps, ιA a = ιR L := by
  suffices h : ∀ f : FreeAlgebra ℂ (AlgebraicAnalysis.Weyl.PhaseVar 1),
      ∀ L ∈ polyOps, ∃ L' ∈ polyOps,
        ιA (RingQuot.mkAlgHom ℂ (AlgebraicAnalysis.Weyl.freeWeylRelation
          (Matrix.J (Fin 1) ℂ)) f) * ιR L = ιR L' by
    obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ _ a
    obtain ⟨L', h1, h2⟩ := h f 1 one_mem_polyOps
    exact ⟨L', h1, by rw [← h2, map_one, mul_one]⟩
  intro f
  induction f using FreeAlgebra.induction with
  | grade0 c =>
    intro L hL
    refine ⟨_, coeff_mul_polyOps (Polynomial.C c) hL, ?_⟩
    rw [AlgHom.commutes, ιA_algebraMap, map_mul]
  | grade1 i =>
    intro L hL
    rcases i with i | i
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      refine ⟨_, tR_mul_polyOps hL, ?_⟩
      rw [map_mul, ιR_tR]; rfl
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      refine ⟨_, dR_mul_polyOps hL, ?_⟩
      rw [map_mul, ιR_dR]; rfl
  | mul a b ha hb =>
    intro L hL
    obtain ⟨L1, h1, e1⟩ := hb L hL
    obtain ⟨L2, h2, e2⟩ := ha L1 h1
    refine ⟨L2, h2, ?_⟩
    rw [map_mul, map_mul, mul_assoc, e1, e2]
  | add a b ha hb =>
    intro L hL
    obtain ⟨L1, h1, e1⟩ := ha L hL
    obtain ⟨L2, h2, e2⟩ := hb L hL
    refine ⟨L1 + L2, add_mem h1 h2, ?_⟩
    rw [map_add, map_add, map_add, ← e1, ← e2]
    exact add_mul _ _ _

/-- `v_{ρ,σ} ≥ 0` on `A ∖ 0`. -/
theorem vD_ιA_nonneg (ρ σ : ℕ) {a : A} (ha : a ≠ 0) : 0 ≤ vD ρ σ (ιA a) := by
  obtain ⟨L, hL, e⟩ := ιA_mem_polyOps a
  have hL0 : L ≠ 0 := by
    rintro rfl
    apply ha; apply ιA_injective; rw [e, map_zero, map_zero]
  rw [e, vD_ιR ρ σ hL0]
  exact vR_nonneg_of_polyOps ρ σ hL hL0

/-! ## Step 2: common left denominators -/

theorem exists_frac (z : 𝒟) : ∃ u w : A, u ≠ 0 ∧ z = (ιA u)⁻¹ * ιA w := by
  induction z using OreLocalization.ind with
  | _ r s =>
    refine ⟨s, r, nonZeroDivisors.ne_zero s.2, ?_⟩
    have h1 : ((s : A) /ₒ (1 : A⁰)) * ((1 : A) /ₒ s) = 1 := OreLocalization.mul_inv s 1
    have h2 : ((1 : A) /ₒ s) = (ιA s)⁻¹ := (eq_inv_of_mul_eq_one_right h1)
    have h3 : (r /ₒ s : 𝒟) = ((1 : A) /ₒ s) * (r /ₒ (1 : A⁰)) := by
      rw [OreLocalization.one_div_mul, one_mul]
    rw [h3, h2]; rfl

theorem exists_common_denom (T : Finset 𝒟) :
    ∃ c : 𝒟, c ≠ 0 ∧ ∀ g ∈ T, c * g ∈ Set.range ιA := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert g T _ ih =>
    obtain ⟨c, hc, hT⟩ := ih
    obtain ⟨s, r, -, hg⟩ := exists_frac g
    obtain ⟨u, w, hu, e⟩ := exists_frac (c * (ιA s)⁻¹)
    have hu' : ιA u ≠ 0 := by
      intro h; apply hu; apply ιA_injective; rw [h, map_zero]
    refine ⟨ιA u * c, mul_ne_zero hu' hc, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · refine ⟨w * r, ?_⟩
      rw [hg, map_mul, mul_assoc, ← mul_assoc c, e, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ hu', one_mul]
    · obtain ⟨a, ha⟩ := hT x hx
      exact ⟨u * a, by rw [map_mul, ha, mul_assoc]⟩

theorem IsFracIdeal.exists_denom {I : Submodule Aᵐᵒᵖ 𝒟} (hI : IsFracIdeal I) :
    ∃ c : 𝒟, c ≠ 0 ∧ ∀ x ∈ I, c * x ∈ Set.range ιA := by
  obtain ⟨T, hT⟩ := hI.1
  obtain ⟨c, hc, hcT⟩ := exists_common_denom T
  refine ⟨c, hc, fun x hx => ?_⟩
  rw [← hT] at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hcT x h
  | zero => exact ⟨0, by rw [map_zero, mul_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb]; exact (mul_add c x y).symm⟩
  | smul a x _ hx =>
    obtain ⟨b, hb⟩ := hx
    refine ⟨b * MulOpposite.unop a, ?_⟩
    rw [show a = MulOpposite.op (MulOpposite.unop a) from rfl, op_smul_def, map_mul, hb,
      mul_assoc]
    rfl

/-! ## Step 3: Lemma K3 (valuation part) -/

theorem vD_pow (ρ σ : ℕ) {x : 𝒟} (hx : x ≠ 0) (n : ℕ) : vD ρ σ (x ^ n) = n * vD ρ σ x := by
  induction n with
  | zero => rw [pow_zero, vD_one]; simp
  | succ n ih =>
    rw [pow_succ, vD_mul ρ σ (pow_ne_zero n hx) hx, ih]; push_cast; ring

/-- **Lemma K3** (`C:lem:K3`), valuation part: `v_{ρ,σ}(L) ≥ 0` for `0 ≠ L ∈ End(J)`, `J` a
fractional right ideal (all `ρ, σ ∈ ℕ`). -/
theorem K3_vD_nonneg (ρ σ : ℕ) {I : Submodule Aᵐᵒᵖ 𝒟} (hI : IsFracIdeal I) {L : 𝒟}
    (hL : L ∈ EndI I) (hL0 : L ≠ 0) : 0 ≤ vD ρ σ L := by
  obtain ⟨c, hc, hcI⟩ := hI.exists_denom
  obtain ⟨j, hj, hj0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI.2
  have hmem : ∀ n : ℕ, L ^ n * j ∈ I := by
    intro n
    induction n with
    | zero => rwa [pow_zero, one_mul]
    | succ n ih => rw [pow_succ', mul_assoc]; exact hL _ ih
  have hbd : ∀ n : ℕ, 0 ≤ vD ρ σ c + n * vD ρ σ L + vD ρ σ j := by
    intro n
    have hne : c * (L ^ n * j) ≠ 0 := mul_ne_zero hc (mul_ne_zero (pow_ne_zero n hL0) hj0)
    obtain ⟨a, ha⟩ := hcI _ (hmem n)
    have ha0 : a ≠ 0 := by rintro rfl; apply hne; rw [← ha, map_zero]
    have := vD_ιA_nonneg ρ σ ha0
    rw [ha, vD_mul ρ σ hc (mul_ne_zero (pow_ne_zero n hL0) hj0),
      vD_mul ρ σ (pow_ne_zero n hL0) hj0, vD_pow ρ σ hL0] at this
    linarith
  by_contra hneg
  push Not at hneg
  have h := hbd (vD ρ σ c + vD ρ σ j).toNat.succ
  have h1 : ((vD ρ σ c + vD ρ σ j).toNat.succ : ℤ) * vD ρ σ L ≤
      -((vD ρ σ c + vD ρ σ j).toNat.succ : ℤ) := by
    have : vD ρ σ L ≤ -1 := by omega
    nlinarith
  have h2 : vD ρ σ c + vD ρ σ j ≤ ((vD ρ σ c + vD ρ σ j).toNat : ℤ) := Int.self_le_toNat _
  push_cast at h1 h
  linarith

end DC1
