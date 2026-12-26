import DC1.Reduction.Forms

/-!
# Local definitions and small facts for the reduction

* `ord0 f` : order at `t = 0` of `f ∈ ℂ(t)`;
* `lead L` : leading coefficient `ℓ_{ord L}` of `L ∈ ℂ(t)[∂]`;
* `SubrectD z a b` : subrectangularity with corner `(a,b)`, stated intrinsically through `vD`
  (`v_{0,1} = b`, `v_{1,0} = a`, `v_{1,N} = a + N b` for large `N`);
* `ncR h` : `h ∈ ℂ(t)` as an element of `ℂ(t)[∂]`; `hUnit h` : it as a unit of `𝒟`.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open scoped nonZeroDivisors

/-- The Laurent expansion at `t = 0` (the coercion `RatFunc ℂ → LaurentSeries ℂ`). -/
def toLS : RatFunc ℂ →+* LaurentSeries ℂ where
  toFun f := (f : LaurentSeries ℂ)
  map_one' := by simp
  map_mul' f g := by simp
  map_zero' := by simp
  map_add' f g := by simp

theorem toLS_C (c : ℂ) : toLS (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C c)) = HahnSeries.C c := by
  have := RatFunc.coe_coe (F := ℂ) (Polynomial.C c)
  simp only [toLS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  erw [← this]
  rw [Polynomial.coe_C]
  exact PowerSeries.coe_C c

theorem toLS_X : toLS RatFunc.X = HahnSeries.single 1 1 := RatFunc.coe_X

/-- The order at `t = 0` of a rational function (`0` for `f = 0`). -/
def ord0 (f : Kt) : ℤ := (toLS (toRat f)).order

/-- The leading coefficient `ℓ_{ord L}` of `L ∈ ℂ(t)[∂]`. -/
def lead (L : Rt) : Kt := (coeffs L).leadingCoeff

/-- Subrectangular with corner `(a, b)`, intrinsically on `𝒟`. -/
def SubrectD (z : 𝒟) (a b : ℕ) : Prop :=
  vD 0 1 z = b ∧ vD 1 0 z = a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, vD 1 N z = a + N * b

/-- `ℂ(t) → ℂ(t)[∂]`. -/
abbrev ncR : Kt →+* Rt := normalCoefficient oreD

theorem coeffs_ncR (h : Kt) : coeffs (ncR h) = Polynomial.C h := by
  apply (normalFormAddEquiv oreD).injective
  rw [coeffs, AddEquiv.apply_symm_apply]
  exact (normalForm_C oreD h).symm

theorem coeffs_normalForm (p : Kt[X]) : coeffs (normalForm oreD p) = p :=
  (normalFormAddEquiv oreD).symm_apply_apply p

theorem normalForm_coeffs (L : Rt) : normalForm oreD (coeffs L) = L :=
  (normalFormAddEquiv oreD).apply_symm_apply L

theorem ncR_injective : Function.Injective ncR := by
  intro h k e
  have := congrArg coeffs e
  rw [coeffs_ncR, coeffs_ncR] at this
  exact Polynomial.C_injective this

theorem ιR_ncR (h : Kt) : ιR (ncR h) = ratToD h := by
  simp [ιR, ncR]

theorem ιR_ne_zero {L : Rt} (h : L ≠ 0) : ιR L ≠ 0 := by
  intro e; exact h (ιR_injective (by rw [e, map_zero]))

/-- `h ≠ 0` in `ℂ(t)` as a unit of `𝒟`. -/
def hUnit (h : Kt) (hh : h ≠ 0) : 𝒟ˣ :=
  Units.mk0 (ιR (ncR h)) (ιR_ne_zero (fun e => hh (ncR_injective (by rw [e, map_zero]))))

theorem hUnit_val (h : Kt) (hh : h ≠ 0) : ((hUnit h hh : 𝒟ˣ) : 𝒟) = ιR (ncR h) := rfl

theorem hUnit_inv_val (h : Kt) (hh : h ≠ 0) :
    (((hUnit h hh)⁻¹ : 𝒟ˣ) : 𝒟) = ιR (ncR h⁻¹) := by
  rw [Units.val_inv_eq_inv_val, hUnit_val, eq_comm, ← mul_eq_one_iff_eq_inv₀ (by
    exact ((hUnit h hh).ne_zero)), ← map_mul, ← map_mul, inv_mul_cancel₀ hh, map_one, map_one]

/-! ## Generators of a realised element lie in `ℂ(t)[∂]` (Lemma `C:lem:real`, last sentence) -/

theorem endI_mem_range {x : CElt} (hx : x.Realised) {L : 𝒟} (hL : L ∈ EndI x.I) :
    ∃ M : Rt, ιR M = L := by
  obtain ⟨hI, p, hp, hpI⟩ := hx
  set s : Kt := algebraMap ℂ[X] Kt p
  have hs : s ≠ 0 := by
    simpa [s] using (IsFractionRing.injective ℂ[X] Kt).ne hp
  obtain ⟨M, hM⟩ := hI _ (hL _ hpI)
  refine ⟨M * ncR s⁻¹, ?_⟩
  rw [map_mul, hM, mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel₀ hs, map_one,
    map_one, mul_one]

theorem CElt.P_ne_zero (x : CElt) : x.P ≠ 0 := by
  intro h; have := x.comm; rw [h, zero_mul, mul_zero, sub_self] at this; exact zero_ne_one this

theorem CElt.Q_ne_zero (x : CElt) : x.Q ≠ 0 := by
  intro h; have := x.comm; rw [h, zero_mul, mul_zero, sub_self] at this; exact zero_ne_one this

/-! ## `vD` and conjugation -/

theorem vD_one (ρ σ : ℕ) : vD ρ σ (1 : 𝒟) = 0 := by
  have := vD_mul ρ σ (one_ne_zero (α := 𝒟)) (one_ne_zero (α := 𝒟))
  rw [mul_one] at this; omega

theorem vD_conj (ρ σ : ℕ) (κ : 𝒟ˣ) {z : 𝒟} (hz : z ≠ 0) :
    vD ρ σ ((κ : 𝒟) * z * (κ⁻¹ : 𝒟ˣ)) = vD ρ σ z := by
  have h1 : vD ρ σ (κ : 𝒟) + vD ρ σ ((κ⁻¹ : 𝒟ˣ) : 𝒟) = 0 := by
    rw [← vD_mul ρ σ κ.ne_zero (κ⁻¹).ne_zero, Units.mul_inv, vD_one]
  rw [vD_mul ρ σ (mul_ne_zero κ.ne_zero hz) (κ⁻¹).ne_zero, vD_mul ρ σ κ.ne_zero hz]
  omega

theorem SubrectD.conj {z : 𝒟} {a b : ℕ} (h : SubrectD z a b) (κ : 𝒟ˣ) (hz : z ≠ 0) :
    SubrectD ((κ : 𝒟) * z * (κ⁻¹ : 𝒟ˣ)) a b := by
  obtain ⟨h1, h2, N₀, h3⟩ := h
  refine ⟨by rw [vD_conj _ _ κ hz, h1], by rw [vD_conj _ _ κ hz, h2], N₀, fun N hN => ?_⟩
  rw [vD_conj _ _ κ hz, h3 N hN]

theorem SubrectD.form {z : 𝒟} {a b : ℕ} (h : SubrectD z a b) (κ : 𝒟ˣ) (hz : z ≠ 0) :
    SubrectD (formAlg AlgEquiv.refl κ z) a b := by
  rw [formAlg_apply, extAut_refl]; exact h.conj κ hz

/-- `Subrect` is the intrinsic `SubrectD` (Lemma `C:lem:ops`(1) for corners). -/
theorem coeffs_ne_zero' {L : Rt} (h : L ≠ 0) : coeffs L ≠ 0 := by
  intro e; apply h
  rw [← normalForm_coeffs L, e, normalForm_zero]

theorem vR_eq_sup' (ρ σ : ℕ) {L : Rt} (hL : L ≠ 0) :
    vR ρ σ L = (coeffs L).support.sup' (Polynomial.support_nonempty.2 (coeffs_ne_zero' hL))
      (fun j => (ρ : ℤ) * intDeg ((coeffs L).coeff j) + (σ : ℤ) * j) := by
  rw [vR]
  have := Finset.coe_sup' (Polynomial.support_nonempty.2 (coeffs_ne_zero' hL))
    (fun j => (ρ : ℤ) * intDeg ((coeffs L).coeff j) + (σ : ℤ) * j)
  rw [← WithBot.unbotD_coe 0 ((coeffs L).support.sup' _ _), this]
  rfl

theorem subrect_iff_subrectD {L : Rt} (hL : L ≠ 0) (a b : ℕ) :
    Subrect L a b ↔ SubrectD (ιR L) a b := by
  have hne := Polynomial.support_nonempty.2 (coeffs_ne_zero' hL)
  have hle : ∀ j ∈ (coeffs L).support, j ≤ ordR L := fun j hj =>
    Polynomial.le_natDegree_of_mem_supp j hj
  have htop : ordR L ∈ (coeffs L).support :=
    Polynomial.natDegree_mem_support_of_nonzero (coeffs_ne_zero' hL)
  have hmem : ∀ j, j ∈ (coeffs L).support ↔ (coeffs L).coeff j ≠ 0 := fun j =>
    Polynomial.mem_support_iff
  have v01 : vR 0 1 L = ordR L := by
    rw [vR_eq_sup' 0 1 hL]
    apply le_antisymm
    · apply Finset.sup'_le; intro j hj; simpa using hle j hj
    · exact Finset.le_sup'_of_le _ htop (by simp)
  simp only [SubrectD, vD_ιR _ _ hL]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by rw [v01, h1], ?_, 0, fun N _ => ?_⟩
    · rw [vR_eq_sup' 1 0 hL]
      apply le_antisymm
      · apply Finset.sup'_le; intro j hj; simpa using h4 j ((hmem j).1 hj)
      · exact Finset.le_sup'_of_le _ ((hmem b).2 h2) (by simp [h3])
    · rw [vR_eq_sup' 1 N hL]
      apply le_antisymm
      · apply Finset.sup'_le; intro j hj
        have e1 := h4 j ((hmem j).1 hj)
        have e2 : (j : ℤ) ≤ b := by exact_mod_cast h1 ▸ hle j hj
        have : (N : ℤ) * j ≤ N * b := mul_le_mul_of_nonneg_left e2 (by positivity)
        simp only [Nat.cast_one, one_mul]; push_cast; linarith
      · exact Finset.le_sup'_of_le _ ((hmem b).2 h2) (by simp [h3])
  · rintro ⟨h1, h2, N₀, h3⟩
    have hb : ordR L = b := by rw [v01] at h1; exact_mod_cast h1
    have hall : ∀ j ∈ (coeffs L).support, intDeg ((coeffs L).coeff j) ≤ a := by
      intro j hj
      have := Finset.le_sup' (f := fun j => ((1 : ℕ) : ℤ) * intDeg ((coeffs L).coeff j) +
          ((0 : ℕ) : ℤ) * j) hj
      rw [← vR_eq_sup' 1 0 hL, h2] at this
      simpa using this
    set N := max N₀ 1
    have hN := h3 N (le_max_left _ _)
    rw [vR_eq_sup' 1 N hL] at hN
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hne
      (fun j => ((1 : ℕ) : ℤ) * intDeg ((coeffs L).coeff j) + ((N : ℕ) : ℤ) * j)
    rw [hN] at hjeq
    simp only [Nat.cast_one, one_mul] at hjeq
    have hjb : j ≤ b := hb ▸ hle j hj
    have hda := hall j hj
    have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast le_max_right N₀ 1
    have hjb' : j = b := by
      by_contra hne'
      have : (j : ℤ) + 1 ≤ b := by exact_mod_cast (show j + 1 ≤ b by omega)
      have : (N : ℤ) * (j + 1) ≤ N * b := mul_le_mul_of_nonneg_left this (by positivity)
      nlinarith
    subst hjb'
    refine ⟨hb, (hmem j).1 hj, by linarith, fun i hi => hall i ((hmem i).2 hi)⟩

/-! ## Lowest shifts -/

theorem hasLowestShift_unique {L : Rt} {s s' : ℤ} (h : HasLowestShift L s)
    (h' : HasLowestShift L s') : s = s' := by
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · exact absurd (h'.2 s hlt) h.1
  · exact heq
  · exact absurd (h.2 s' hgt) h'.1

theorem lowShift_of_has {L : Rt} {s : ℤ} (h : HasLowestShift L s) : lowShift L = s := by
  have hex : ∃ s, HasLowestShift L s := ⟨s, h⟩
  rw [lowShift, dif_pos hex]
  exact hasLowestShift_unique (Classical.choose_spec hex) h

theorem lowShift_one : lowShift (1 : Rt) = 0 := by
  have := lowShift_mul (1 : Rt) 1 one_ne_zero one_ne_zero
  rw [mul_one] at this; omega

theorem ν0D_ιR {L : Rt} (hL : L ≠ 0) : ν0D (ιR L) = lowShift L := by
  have hrep : IsRep (ιR L) L 1 := ⟨one_ne_zero, by rw [map_one, inv_one, one_mul]⟩
  rw [ν0D_eq hrep hL, lowShift_one, sub_zero]

/-! ## `ord0` -/

theorem ord0_ne_zero {f : Kt} (hf : f ≠ 0) : toLS (toRat f) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ toLS.injective]
  simpa using hf

theorem ord0_mul {f g : Kt} (hf : f ≠ 0) (hg : g ≠ 0) : ord0 (f * g) = ord0 f + ord0 g := by
  rw [ord0, ord0, ord0, map_mul, map_mul, HahnSeries.order_mul (ord0_ne_zero hf) (ord0_ne_zero hg)]

theorem ord0_pow {f : Kt} (hf : f ≠ 0) (n : ℕ) : ord0 (f ^ n) = n * ord0 f := by
  induction n with
  | zero =>
    rw [pow_zero, ord0, map_one, map_one, HahnSeries.order_one]; simp
  | succ n ih =>
    rw [pow_succ, ord0_mul (pow_ne_zero _ hf) hf, ih]; push_cast; ring

theorem ord0_C (c : ℂ) : ord0 (algebraMap ℂ[X] Kt (Polynomial.C c)) = 0 := by
  rw [ord0, AlgEquiv.commutes, toLS_C, HahnSeries.order_C]

theorem ord0_X : ord0 (algebraMap ℂ[X] Kt Polynomial.X) = 1 := by
  rw [ord0, AlgEquiv.commutes, RatFunc.algebraMap_X, toLS_X]
  exact HahnSeries.order_single one_ne_zero

theorem ord0_monomial (c : ℂ) (hc : c ≠ 0) (a : ℕ) :
    ord0 (algebraMap ℂ[X] Kt (Polynomial.C c * Polynomial.X ^ a)) = a := by
  have hX : algebraMap ℂ[X] Kt Polynomial.X ≠ 0 := by
    simpa using (IsFractionRing.injective ℂ[X] Kt).ne Polynomial.X_ne_zero
  have hC : algebraMap ℂ[X] Kt (Polynomial.C c) ≠ 0 := by
    simpa using (IsFractionRing.injective ℂ[X] Kt).ne (Polynomial.C_ne_zero.2 hc)
  rw [map_mul, map_pow, ord0_mul hC (pow_ne_zero _ hX), ord0_pow hX, ord0_C c, ord0_X]
  simp

end DC1
