import DC1.Reduction.Root
import DC1.H1.Rot

/-!
# Pull-back of differential operators along a rational function

For `z ∈ ℂ(x)` with `z' ≠ 0`:
* `compK z : ℂ(x) → ℂ(x)`, `f ↦ f ∘ z` (`z` is transcendental over `ℂ`), with the chain rule
  `dKt_compK : (f ∘ z)' = (f' ∘ z) · z'`;
* `zPull z : ℂ(z)[∂_z] → ℂ(x)[∂_x]`, `f ↦ f ∘ z`, `∂_z ↦ (z')⁻¹ ∂_x` (a ring map), injective;
* `rotR l : ℂ(x)[∂] → ℂ(x)[∂]`, `x ↦ l x`, `∂ ↦ l⁻¹ ∂`; it fixes the pull-back along `x^ℓ` when
  `l^ℓ = 1`, and a fixed operator satisfies `ℓ_j(l x) = l^j ℓ_j(x)` (the invariance in `TwLat`).
-/

noncomputable section

namespace DC1.H1B

open DC1 AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

theorem dKt_poly (p : ℂ[X]) : dKt (ι p) = ι (derivative p) := by
  rw [dKt, Der.extDer_algebraMap]; rfl

theorem dKt_const (c : ℂ) : dKt (algebraMap ℂ Kt c) = 0 := dKt.map_algebraMap c

/-- A nonconstant rational function is transcendental over `ℂ`. -/
theorem transcendental_of_dKt {z : Kt} (hz : dKt z ≠ 0) : Transcendental ℂ z := by
  intro halg
  have hint : IsIntegral ℂ z := halg.isIntegral
  have h1 : (minpoly ℂ z).natDegree = 1 := by
    have := IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hint)
    rw [degree_eq_natDegree (minpoly.ne_zero hint)] at this
    exact_mod_cast this
  obtain ⟨c, rfl⟩ := (minpoly.natDegree_eq_one_iff).1 h1
  exact hz (dKt_const c)

/-- `f ↦ f ∘ z`. -/
def compK (z : Kt) (hz : dKt z ≠ 0) : Kt →ₐ[ℂ] Kt :=
  IsFractionRing.liftAlgHom (K := Kt) (g := aeval z)
    ((transcendental_iff_injective).1 (transcendental_of_dKt hz))

variable {z : Kt} (hz : dKt z ≠ 0)

theorem compK_algebraMap (p : ℂ[X]) : compK z hz (ι p) = aeval z p := by
  rw [compK, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl

theorem compK_X : compK z hz (ι X) = z := by rw [compK_algebraMap, aeval_X]

theorem dKt_aeval (p : ℂ[X]) : dKt (aeval z p) = aeval z (derivative p) * dKt z := by
  rw [Derivation.map_aeval, smul_eq_mul]

/-- The chain rule. -/
theorem dKt_compK (f : Kt) : dKt (compK z hz f) = compK z hz (dKt f) * dKt z := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) f
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hqK : ι q ≠ 0 := Found.algebraMap_ne_zero hq0
  have hqz : aeval z q ≠ 0 := by
    rw [← compK_algebraMap hz]; exact (_root_.map_ne_zero _).2 hqK
  have hL : dKt (aeval z p / aeval z q) = (aeval z q * (aeval z (derivative p) * dKt z) -
      aeval z p * (aeval z (derivative q) * dKt z)) / aeval z q ^ 2 := by
    rw [Derivation.leibniz_div, dKt_aeval, dKt_aeval]; simp only [smul_eq_mul]; field_simp
  have hR : compK z hz (dKt (ι p / ι q)) = (aeval z q * aeval z (derivative p) -
      aeval z p * aeval z (derivative q)) / aeval z q ^ 2 := by
    rw [Derivation.leibniz_div, dKt_poly, dKt_poly]
    simp only [smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀, compK_algebraMap]
    field_simp
  rw [map_div₀, compK_algebraMap, compK_algebraMap, hL, hR]
  field_simp

/-- `f ↦ f ∘ z`, `∂_z ↦ (z')⁻¹ ∂_x`. -/
def zPull (z : Kt) (hz : dKt z ≠ 0) : Rt →+* Rt :=
  oreLift oreD ⟨ncR.comp (compK z hz).toRingHom, ncR (dKt z)⁻¹ * dR, fun c => by
    show ncR (dKt z)⁻¹ * dR * ncR (compK z hz c) =
      ncR (compK z hz c) * (ncR (dKt z)⁻¹ * dR) + ncR (compK z hz (oreD c))
    rw [mul_assoc, dR, normalVariable_mul_coefficient, mul_add, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, ← map_mul, mul_comm (dKt z)⁻¹, ← dR]
    congr 2
    change (dKt z)⁻¹ * dKt (compK z hz c) = compK z hz (dKt c)
    rw [dKt_compK, mul_comm, mul_assoc, mul_inv_cancel₀ hz, mul_one]⟩

theorem zPull_ncR (f : Kt) : zPull z hz (ncR f) = ncR (compK z hz f) := by
  rw [zPull, oreLift_coefficient]; rfl

theorem zPull_dR : zPull z hz dR = ncR (dKt z)⁻¹ * dR := by
  rw [zPull]; exact oreLift_variable oreD _

/-! ## Ring maps out of `ℂ(x)[∂]` -/

theorem Rt_hom_ext {f g : Rt →+* Rt} (hc : ∀ c, f (ncR c) = g (ncR c)) (hd : f dR = g dR) :
    f = g := by
  refine RingHom.ext fun L => ?_
  induction L using Found.Rt_induction with
  | hadd L M hL hM => rw [map_add, map_add, hL, hM]
  | hmono n c => rw [map_mul, map_mul, map_pow, map_pow, hc, hd]

theorem coeffs_mono (b : Kt) (m : ℕ) : coeffs (ncR b * dR ^ m) = monomial m b := by
  rw [← coeffs_normalForm (monomial m b), normalForm_monomial]; rfl

theorem coeffs_add'' (L M : Rt) : coeffs (L + M) = coeffs L + coeffs M :=
  map_add (normalFormAddEquiv oreD).symm L M

/-- Constants commute in `ℂ(x)[∂]`. -/
theorem const_comm (c : ℂ) (L : Rt) :
    ncR (algebraMap ℂ Kt c) * L = L * ncR (algebraMap ℂ Kt c) := ncR_const_comm c L

/-! ## Rotation -/

theorem dKt_rotK (l : ℂ) (hl : l ≠ 0) (f : Kt) :
    dKt (rotK l hl f) = algebraMap ℂ Kt l * rotK l hl (dKt f) := by
  have hd : dKt (algebraMap ℂ Kt l * ι X) = algebraMap ℂ Kt l := by
    rw [Derivation.leibniz, dKt_const, dKt_poly, derivative_X, map_one, smul_zero, add_zero,
      smul_eq_mul, mul_one]
  have hz1 : dKt (algebraMap ℂ Kt l * ι X) ≠ 0 := by
    rw [hd]; exact (_root_.map_ne_zero _).2 hl
  have hcomp : (rotK l hl : Kt →ₐ[ℂ] Kt) = compK (algebraMap ℂ Kt l * ι X) hz1 := by
    apply Kt_algHom_ext
    rw [compK_X]; exact rotK_X l hl
  have h1 : ∀ g : Kt, rotK l hl g = compK (algebraMap ℂ Kt l * ι X) hz1 g :=
    fun g => congrArg (fun φ : Kt →ₐ[ℂ] Kt => φ g) hcomp
  rw [h1, h1, dKt_compK, hd, mul_comm]

/-- `x ↦ l x`, `∂ ↦ l⁻¹ ∂`. -/
def rotR (l : ℂ) (hl : l ≠ 0) : Rt →+* Rt :=
  oreLift oreD ⟨ncR.comp (rotK l hl).toRingEquiv.toRingHom, ncR (algebraMap ℂ Kt l⁻¹) * dR,
    fun c => by
    show ncR (algebraMap ℂ Kt l⁻¹) * dR * ncR (rotK l hl c) =
      ncR (rotK l hl c) * (ncR (algebraMap ℂ Kt l⁻¹) * dR) + ncR (rotK l hl (oreD c))
    rw [mul_assoc, dR, normalVariable_mul_coefficient, mul_add, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, ← map_mul, mul_comm (algebraMap ℂ Kt l⁻¹), ← dR]
    congr 2
    change algebraMap ℂ Kt l⁻¹ * dKt (rotK l hl c) = rotK l hl (dKt c)
    rw [dKt_rotK, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hl, map_one, one_mul]⟩

theorem rotR_ncR (l : ℂ) (hl : l ≠ 0) (f : Kt) : rotR l hl (ncR f) = ncR (rotK l hl f) := by
  rw [rotR, oreLift_coefficient]; rfl

theorem rotR_dR (l : ℂ) (hl : l ≠ 0) : rotR l hl dR = ncR (algebraMap ℂ Kt l⁻¹) * dR := by
  rw [rotR]; exact oreLift_variable oreD _

theorem coeff_rotR (l : ℂ) (hl : l ≠ 0) (L : Rt) (j : ℕ) :
    (coeffs (rotR l hl L)).coeff j = algebraMap ℂ Kt (l⁻¹ ^ j) * rotK l hl ((coeffs L).coeff j) := by
  induction L using Found.Rt_induction with
  | hadd L M hL hM => rw [map_add, coeffs_add'', coeffs_add'', coeff_add, coeff_add, hL, hM,
      map_add, mul_add]
  | hmono n c =>
    have e : rotR l hl (ncR c * dR ^ n) = ncR (algebraMap ℂ Kt (l⁻¹ ^ n) * rotK l hl c) * dR ^ n := by
      rw [map_mul, map_pow, rotR_ncR, rotR_dR]
      have : ∀ k : ℕ, (ncR (algebraMap ℂ Kt l⁻¹) * dR) ^ k = ncR (algebraMap ℂ Kt (l⁻¹ ^ k)) * dR ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih, mul_assoc, ← mul_assoc (dR ^ k), ← const_comm l⁻¹ (dR ^ k), ← mul_assoc,
            ← mul_assoc, ← map_mul, ← map_mul, ← pow_succ, mul_assoc, ← pow_succ]
      rw [this, ← mul_assoc, ← map_mul, mul_comm (rotK l hl c)]
    rw [e, coeffs_mono, coeffs_mono, coeff_monomial, coeff_monomial]
    split_ifs <;> simp_all

/-- An operator fixed by `rotR l` has the invariance of `TwLat`. -/
theorem rot_inv_of_fixed (l : ℂ) (hl : l ≠ 0) {L : Rt} (h : rotR l hl L = L) (j : ℕ) :
    rotK l hl ((coeffs L).coeff j) = l ^ j • (coeffs L).coeff j := by
  have := coeff_rotR l hl L j
  rw [h] at this
  rw [Algebra.smul_def]
  have hl' : algebraMap ℂ Kt (l ^ j) * algebraMap ℂ Kt (l⁻¹ ^ j) = 1 := by
    rw [← map_mul, ← mul_pow, mul_inv_cancel₀ hl, one_pow, map_one]
  calc rotK l hl ((coeffs L).coeff j)
      = algebraMap ℂ Kt (l ^ j) * (algebraMap ℂ Kt (l⁻¹ ^ j) * rotK l hl ((coeffs L).coeff j)) := by
        rw [← mul_assoc, hl', one_mul]
    _ = _ := by rw [← this]

/-- The pull-back along `x^ℓ` is fixed by the rotation by an `ℓ`-th root of unity. -/
theorem rotR_zPull_pow {ℓ : ℕ} (hz : dKt (ι X ^ ℓ) ≠ 0) (l : ℂ) (hl : l ≠ 0) (hlℓ : l ^ ℓ = 1)
    (T : Rt) : rotR l hl (zPull (ι X ^ ℓ) hz T) = zPull (ι X ^ ℓ) hz T := by
  have hcomp : ((rotK l hl : Kt →ₐ[ℂ] Kt).comp (compK (ι X ^ ℓ) hz)) = compK (ι X ^ ℓ) hz := by
    apply Kt_algHom_ext
    rw [AlgHom.comp_apply, compK_X]
    show rotK l hl (ι X ^ ℓ) = ι X ^ ℓ
    rw [map_pow, rotK_X, mul_pow, ← map_pow, hlℓ, map_one, one_mul]
  have key : (rotR l hl).comp (zPull (ι X ^ ℓ) hz) = zPull (ι X ^ ℓ) hz := by
    apply Rt_hom_ext
    · intro c
      rw [RingHom.comp_apply, zPull_ncR, rotR_ncR]
      congr 1
      exact congrArg (fun φ : Kt →ₐ[ℂ] Kt => φ c) hcomp
    · rw [RingHom.comp_apply, zPull_dR, map_mul, rotR_ncR, rotR_dR, ← mul_assoc, ← map_mul]
      congr 2
      rw [map_inv₀, Derivation.leibniz_pow, dKt_poly, derivative_X, map_one, nsmul_eq_mul, smul_eq_mul, mul_one,
        map_mul, map_pow, rotK_X, map_natCast]
      rcases ℓ with _ | ℓ
      · simp at hz
      · rw [Nat.add_sub_cancel, pow_succ] at *
        rw [mul_pow, ← map_pow]
        have hlℓ' : l ^ ℓ = l⁻¹ := by
          exact eq_inv_of_mul_eq_one_left hlℓ
        rw [hlℓ']
        have hX : ι X ≠ 0 := Found.algebraMap_ne_zero X_ne_zero
        have hl0 : algebraMap ℂ Kt l ≠ 0 := (_root_.map_ne_zero _).2 hl
        have hn : ((ℓ + 1 : ℕ) : Kt) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero ℓ
        rw [map_inv₀]
        field_simp
  rw [← RingHom.comp_apply, key]

/-! ## Injectivity of the pull-back -/

theorem coeffs_sum {ι' : Type*} (S : Finset ι') (F : ι' → Rt) :
    coeffs (∑ i ∈ S, F i) = ∑ i ∈ S, coeffs (F i) :=
  map_sum (normalFormAddEquiv oreD).symm F S

theorem Rt_sum (L : Rt) : L = ∑ j ∈ (coeffs L).support, ncR ((coeffs L).coeff j) * dR ^ j := by
  apply (normalFormAddEquiv oreD).symm.injective
  change coeffs L = coeffs _
  rw [coeffs_sum]
  simp only [coeffs_mono]
  exact (coeffs L).as_sum_support

theorem pow_W {u : Kt} (hu : u ≠ 0) (j : ℕ) :
    (ncR u * dR) ^ j ≠ 0 ∧ ordR ((ncR u * dR) ^ j) = j ∧ lead ((ncR u * dR) ^ j) = u ^ j := by
  have hu' : ncR u ≠ 0 := fun e => hu (ncR_injective (by rw [e, map_zero]))
  have hW : ncR u * dR ≠ 0 := mulR_ne_zero hu' dR_ne_zero
  have oW : ordR (ncR u * dR) = 1 := by rw [ordR_mul hu' dR_ne_zero, ordR_ncR, ordR_dR]
  have lW : lead (ncR u * dR) = u := by rw [lead_mul hu' dR_ne_zero, lead_ncR hu, lead_dR, mul_one]
  induction j with
  | zero =>
    refine ⟨one_ne_zero, ?_, ?_⟩
    · rw [pow_zero, ← map_one ncR, ordR_ncR]
    · rw [pow_zero, pow_zero, ← map_one ncR, lead_ncR one_ne_zero]
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨by rw [pow_succ]; exact mulR_ne_zero h1 hW, ?_, ?_⟩
    · rw [pow_succ, ordR_mul h1 hW, h2, oW]
    · rw [pow_succ, lead_mul h1 hW, h3, lW, pow_succ]

theorem zPull_injective : Function.Injective (zPull z hz) := by
  rw [injective_iff_map_eq_zero]
  intro L hL
  by_contra hL0
  set n := ordR L
  set u := (dKt z)⁻¹
  have hu : u ≠ 0 := inv_ne_zero hz
  have hsum := congrArg (zPull z hz) (Rt_sum L)
  rw [hL, map_sum] at hsum
  simp only [map_mul, map_pow, zPull_ncR, zPull_dR] at hsum
  have hc := congrArg (fun M : Rt => (coeffs M).coeff n) hsum
  simp only [coeffs_zero', Polynomial.coeff_zero, coeffs_sum, Polynomial.finset_sum_coeff] at hc
  have hn : n ∈ (coeffs L).support :=
    Polynomial.natDegree_mem_support_of_nonzero (coeffs_ne_zero hL0)
  rw [Finset.sum_eq_single n] at hc
  · have hf : (coeffs L).coeff n ≠ 0 := Polynomial.mem_support_iff.1 hn
    have hf' : compK z hz ((coeffs L).coeff n) ≠ 0 := (_root_.map_ne_zero _).2 hf
    have hf'' : ncR (compK z hz ((coeffs L).coeff n)) ≠ 0 :=
      fun e => hf' (ncR_injective (by rw [e, map_zero]))
    obtain ⟨h1, h2, h3⟩ := pow_W hu n
    have hl := lead_mul hf'' h1
    rw [lead_ncR hf', h3] at hl
    have ho := ordR_mul hf'' h1
    rw [ordR_ncR, h2, zero_add] at ho
    have : (coeffs (ncR (compK z hz ((coeffs L).coeff n)) * (ncR u * dR) ^ n)).coeff n =
        compK z hz ((coeffs L).coeff n) * u ^ n := by
      rw [← hl, lead, Polynomial.leadingCoeff]
      congr 1
      exact ho.symm
    rw [this] at hc
    exact mul_ne_zero hf' (pow_ne_zero _ hu) hc.symm
  · intro j hj hjn
    have hjle : j ≤ n := Polynomial.le_natDegree_of_mem_supp j hj
    by_cases hf : (coeffs L).coeff j = 0
    · rw [hf, map_zero, map_zero, zero_mul, coeffs_zero', Polynomial.coeff_zero]
    have hf' : compK z hz ((coeffs L).coeff j) ≠ 0 := (_root_.map_ne_zero _).2 hf
    have hf'' : ncR (compK z hz ((coeffs L).coeff j)) ≠ 0 :=
      fun e => hf' (ncR_injective (by rw [e, map_zero]))
    obtain ⟨h1, h2, _⟩ := pow_W hu j
    have ho := ordR_mul hf'' h1
    rw [ordR_ncR, h2, zero_add] at ho
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    show ordR (ncR (compK z hz ((coeffs L).coeff j)) * (ncR u * dR) ^ j) < n
    omega
  · intro h; exact absurd hn h

end DC1.H1B
