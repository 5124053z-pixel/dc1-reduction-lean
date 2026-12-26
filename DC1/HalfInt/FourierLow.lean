import DC1.HalfInt.FourierV

/-!
# F2: transport of the lowest shift at `0` to the lowest `y`-shift at `∞`

For `a ∈ A` with PBW expansion `Σ c_{ij} t^i ∂^j`:
* `lowShift (a) ≤ i - j` and `lowShiftInf (a) ≤ j - i` for every monomial of the expansion
  (coefficient extraction);
* `𝓕(a) = Σ c_{ij} (-∂)^i x^j`, whose terms have shift `j - i` at `0` and `y`-shift `i - j` at `∞`,
  so `lowShift (𝓕 a) ≥ min (j - i)` and `lowShiftInf (𝓕 a) ≥ min (i - j)`.
Hence `lowShiftInf (𝓕 a) ≥ lowShift a` and `lowShift (𝓕 a) ≥ lowShiftInf a`; around the cycle
`𝓕⁴ = id` all are equalities. Both functions are multiplicative, so they extend to `𝒟`, are
invariant under conjugation, and `ν∞(𝓕 z) = ν₀(z)` on `𝒟 \ {0}`.
-/

noncomputable section

namespace DC1.HalfInt

open DC1 AlgebraicAnalysis AlgebraicAnalysis.Weyl AlgebraicAnalysis.OreAssociativity
  OreLocalization Polynomial
open scoped nonZeroDivisors

/-! ## Shifts of the terms of `𝓕(a)` -/

theorem jA_Fterm' (c : ℂ) (i j : ℕ) :
    Found.jA (c • ((-dA) ^ i * tA ^ j)) =
      (normalCoefficient oreD (algebraMap ℂ[X] Kt (monomial 0 (c * (-1) ^ i))) * dR ^ i) *
        (normalCoefficient oreD (algebraMap ℂ[X] Kt (monomial j 1)) * dR ^ 0) := by
  rw [jA_Fterm, monomial_zero_left, X_pow_eq_monomial]

theorem Fterm_ne {c : ℂ} (hc : c ≠ 0) (i : ℕ) : c * (-1) ^ i ≠ 0 :=
  mul_ne_zero hc (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))

theorem mono_ne_zero' {c : ℂ} (hc : c ≠ 0) (i n : ℕ) :
    normalCoefficient oreD (algebraMap ℂ[X] Kt (monomial i c)) * dR ^ n ≠ 0 :=
  mono_ne_zero (Found.algebraMap_ne_zero (by rwa [Ne, monomial_eq_zero_iff])) n

theorem Fterm_has0 {c : ℂ} (hc : c ≠ 0) (i j : ℕ) :
    HasLowestShift (Found.jA (c • ((-dA) ^ i * tA ^ j))) ((j : ℤ) - i) := by
  rw [jA_Fterm']
  have h1 := hasLowestShift_mono (Fterm_ne hc i) 0 i
  have h2 := hasLowestShift_mono one_ne_zero j 0
  have hm := lowShift_mul' _ _ (mono_ne_zero' (Fterm_ne hc i) 0 i) (mono_ne_zero' one_ne_zero j 0)
  rw [lowShift_of_has h1, lowShift_of_has h2] at hm
  have := Found.lowShift_spec (Found.Rt_mul_ne_zero (mono_ne_zero' (Fterm_ne hc i) 0 i)
    (mono_ne_zero' one_ne_zero j 0))
  rw [hm] at this
  convert this using 1; push_cast; ring

theorem Fterm_hasInf {c : ℂ} (hc : c ≠ 0) (i j : ℕ) :
    HasLowestShiftInf (Found.jA (c • ((-dA) ^ i * tA ^ j))) ((i : ℤ) - j) := by
  rw [jA_Fterm']
  have h1 := hasLowestShiftInf_mono (Fterm_ne hc i) 0 i
  have h2 := hasLowestShiftInf_mono one_ne_zero j 0
  have hm := lowShiftInf_mul _ _ (mono_ne_zero' (Fterm_ne hc i) 0 i)
    (mono_ne_zero' one_ne_zero j 0)
  rw [lowShiftInf_eq h1, lowShiftInf_eq h2] at hm
  have := lowShiftInf_spec (Found.Rt_mul_ne_zero (mono_ne_zero' (Fterm_ne hc i) 0 i)
    (mono_ne_zero' one_ne_zero j 0))
  rw [hm] at this
  convert this using 1; push_cast; ring

theorem jA_fourierX_expand (a : A) :
    Found.jA (fourierX a) = ∑ m ∈ (pbw.repr a).support,
      Found.jA (pbw.repr a m • ((-dA) ^ ie m * tA ^ je m)) := by
  conv_lhs => rw [expand a]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, map_mul, map_pow, map_pow, fourierX_tA, fourierX_dA]

theorem le_lowShift_F {a : A} (ha : a ≠ 0) {s₀ : ℤ}
    (h : ∀ m ∈ (pbw.repr a).support, s₀ ≤ (je m : ℤ) - ie m) :
    s₀ ≤ lowShift (Found.jA (fourierX a)) := by
  have hFa : fourierX a ≠ 0 := (map_ne_zero_iff _ fourierX.injective).2 ha
  apply le_lowShift_of_vanish0 (Found.jA_ne_zero hFa)
  rw [jA_fourierX_expand]
  exact vanish0_sum _ _ fun m hm =>
    vanish0_of_has (Fterm_has0 (Finsupp.mem_support_iff.1 hm) _ _) (h m hm)

theorem le_lowShiftInf_F {a : A} (ha : a ≠ 0) {s₀ : ℤ}
    (h : ∀ m ∈ (pbw.repr a).support, s₀ ≤ (ie m : ℤ) - je m) :
    s₀ ≤ lowShiftInf (Found.jA (fourierX a)) := by
  have hFa : fourierX a ≠ 0 := (map_ne_zero_iff _ fourierX.injective).2 ha
  apply le_lowShiftInf_of_vanishInf (Found.jA_ne_zero hFa)
  rw [jA_fourierX_expand]
  exact vanishInf_sum _ _ fun m hm =>
    vanishInf_of_has (Fterm_hasInf (Finsupp.mem_support_iff.1 hm) _ _) (h m hm)

/-! ## Coefficient extraction -/

theorem coeff0_poly (q : ℂ[X]) (k : ℕ) : coeff0 (algebraMap ℂ[X] Kt q) k = q.coeff k := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, ← hp, ← hq, Found.coeff0_eq, Found.coeff0_eq, Found.coeff0_eq,
      map_add, HahnSeries.coeff_add]
  | monomial n c =>
    rw [coeff0_monomial, coeff_monomial]
    by_cases h : n = k
    · subst h; simp
    · rw [if_neg (by omega), if_neg h]

theorem ne_zero_of_mem_support {a : A} {m : PhaseVar 1 →₀ ℕ} (hm : m ∈ (pbw.repr a).support) :
    a ≠ 0 := by
  rintro rfl
  rw [map_zero, Finsupp.support_zero] at hm
  exact Finset.notMem_empty _ hm

theorem lowShift_jA_le (a : A) {m₀ : PhaseVar 1 →₀ ℕ} (hm₀ : m₀ ∈ (pbw.repr a).support) :
    lowShift (Found.jA a) ≤ (ie m₀ : ℤ) - je m₀ := by
  obtain ⟨q, hco, hqc⟩ := coeffs_jA_coeff a hm₀
  have hc0 : pbw.repr a m₀ ≠ 0 := Finsupp.mem_support_iff.1 hm₀
  have hq0 : q ≠ 0 := by
    intro h; rw [h, coeff_zero] at hqc; exact hc0 hqc.symm
  have hjA := Found.jA_ne_zero (ne_zero_of_mem_support hm₀)
  have hmem : je m₀ ∈ (coeffs (Found.jA a)).support := by
    rw [mem_support_iff, hco]; exact Found.algebraMap_ne_zero hq0
  by_contra hlt
  push Not at hlt
  have h0 := (Found.lowShift_spec hjA).2 _ hlt
  unfold shiftPoly at h0
  have := Found.desc_indep _
    (fun j => coeff0 ((coeffs (Found.jA a)).coeff j) ((ie m₀ : ℤ) - je m₀ + j)) h0 (je m₀) hmem
  rw [hco, show (ie m₀ : ℤ) - je m₀ + je m₀ = ((ie m₀ : ℕ) : ℤ) by ring, coeff0_poly, hqc] at this
  exact hc0 this

theorem lowShiftInf_jA_le (a : A) {m₀ : PhaseVar 1 →₀ ℕ} (hm₀ : m₀ ∈ (pbw.repr a).support) :
    lowShiftInf (Found.jA a) ≤ (je m₀ : ℤ) - ie m₀ := by
  obtain ⟨q, hco, hqc⟩ := coeffs_jA_coeff a hm₀
  have hc0 : pbw.repr a m₀ ≠ 0 := Finsupp.mem_support_iff.1 hm₀
  have hq0 : q ≠ 0 := by
    intro h; rw [h, coeff_zero] at hqc; exact hc0 hqc.symm
  have hjA := Found.jA_ne_zero (ne_zero_of_mem_support hm₀)
  have hmem : je m₀ ∈ (coeffs (Found.jA a)).support := by
    rw [mem_support_iff, hco]; exact Found.algebraMap_ne_zero hq0
  by_contra hlt
  push Not at hlt
  have h0 := (lowShiftInf_spec hjA).2 _ hlt
  unfold shiftPolyInf at h0
  have := Found.desc_indep _
    (fun j => coeffInf ((coeffs (Found.jA a)).coeff j) ((j : ℤ) - ((je m₀ : ℤ) - ie m₀))) h0
    (je m₀) hmem
  rw [hco, show (je m₀ : ℤ) - ((je m₀ : ℤ) - ie m₀) = ((ie m₀ : ℕ) : ℤ) by ring, coeffInf_poly,
    hqc] at this
  exact hc0 this

/-! ## The cycle -/

theorem lowShiftInf_fourierX {a : A} (ha : a ≠ 0) :
    lowShiftInf (Found.jA (fourierX a)) = lowShift (Found.jA a) := by
  have ne : ∀ {b : A}, b ≠ 0 → fourierX b ≠ 0 := fun hb =>
    (map_ne_zero_iff _ fourierX.injective).2 hb
  have k1 : ∀ {b : A}, b ≠ 0 → lowShift (Found.jA b) ≤ lowShiftInf (Found.jA (fourierX b)) :=
    fun hb => le_lowShiftInf_F hb fun m hm => lowShift_jA_le _ hm
  have k2 : ∀ {b : A}, b ≠ 0 → lowShiftInf (Found.jA b) ≤ lowShift (Found.jA (fourierX b)) :=
    fun hb => le_lowShift_F hb fun m hm => lowShiftInf_jA_le _ hm
  have h1 := k1 ha
  have h2 := k2 (ne ha)
  have h3 := k1 (ne (ne ha))
  have h4 := k2 (ne (ne (ne ha)))
  rw [fourierX_four] at h4
  omega

/-! ## Extension to `𝒟` -/

section ext

variable (f : Rt → ℤ) (hf : ∀ L M : Rt, L ≠ 0 → M ≠ 0 → f (L * M) = f L + f M)
include hf

theorem ext_one : f 1 = 0 := by
  have := hf 1 1 Found.Rt_one_ne_zero Found.Rt_one_ne_zero
  rw [mul_one] at this; omega

theorem ext_ιR {L : Rt} (hL : L ≠ 0) : extendD f (ιR L) = f L := by
  rw [Found.extendD_eq f hf (L := L) (M := 1) ⟨Found.Rt_one_ne_zero, by simp⟩ hL,
    ext_one f hf, sub_zero]

theorem ext_one' : extendD f 1 = 0 := by
  rw [← map_one ιR, ext_ιR f hf Found.Rt_one_ne_zero, ext_one f hf]

theorem ext_inv_mul {x y : 𝒟} (hx : x ≠ 0) (hy : y ≠ 0) :
    extendD f (x⁻¹ * y) = extendD f y - extendD f x := by
  have h := Found.extendD_mul f hf (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx, ext_one' f hf] at h
  rw [Found.extendD_mul f hf (inv_ne_zero hx) hy]
  omega

theorem ext_conj (κ : 𝒟ˣ) {z : 𝒟} (hz : z ≠ 0) :
    extendD f ((κ : 𝒟) * z * ((κ⁻¹ : 𝒟ˣ) : 𝒟)) = extendD f z := by
  have h := Found.extendD_mul f hf κ.ne_zero (κ⁻¹).ne_zero
  rw [Units.mul_inv, ext_one' f hf] at h
  rw [Found.extendD_mul f hf (mul_ne_zero κ.ne_zero hz) (κ⁻¹).ne_zero,
    Found.extendD_mul f hf κ.ne_zero hz]
  omega

theorem ext_ιA {a : A} (ha : a ≠ 0) : extendD f (ιA a) = f (Found.jA a) := by
  rw [← Found.ιR_jA, ext_ιR f hf (Found.jA_ne_zero ha)]

end ext

theorem extendD_fourierX {z : 𝒟} (hz : z ≠ 0) :
    extendD lowShiftInf (extAut fourierX z) = extendD lowShift z := by
  obtain ⟨u, w, hu, rfl⟩ := exists_frac' z
  have hw : w ≠ 0 := by
    rintro rfl; rw [map_zero, mul_zero] at hz; exact hz rfl
  have hFu : fourierX u ≠ 0 := (map_ne_zero_iff _ fourierX.injective).2 hu
  have hFw : fourierX w ≠ 0 := (map_ne_zero_iff _ fourierX.injective).2 hw
  have hi := lowShiftInf_mul
  have h0 : ∀ L M : Rt, L ≠ 0 → M ≠ 0 → lowShift (L * M) = lowShift L + lowShift M :=
    fun L M hL hM => lowShift_mul' L M hL hM
  rw [map_mul, map_inv₀, extAut_ιA, extAut_ιA,
    ext_inv_mul _ hi (Found.ιA_ne_zero hFu) (Found.ιA_ne_zero hFw),
    ext_inv_mul _ h0 (Found.ιA_ne_zero hu) (Found.ιA_ne_zero hw),
    ext_ιA _ hi hFu, ext_ιA _ hi hFw, ext_ιA _ h0 hu, ext_ιA _ h0 hw,
    lowShiftInf_fourierX hu, lowShiftInf_fourierX hw]

/-- **F2** (Lemma `e3:lem:transport`(a) and `Ad κ`-invariance): the lowest `y`-shift at `x = ∞`
of `κ 𝓕(L) κ⁻¹` is the lowest shift of `L` at `t = 0`. -/
theorem lowShiftInf_transport (κ : 𝒟ˣ) (L L' : Rt)
    (hL' : ιR L' = κ * extAut fourierX (ιR L) * κ⁻¹) (s : ℤ) (h : HasLowestShift L s) :
    HasLowestShiftInf L' s := by
  have hL : L ≠ 0 := by
    rintro rfl
    apply h.1
    unfold shiftPoly
    rw [show coeffs (0 : Rt) = 0 from map_zero (normalFormAddEquiv oreD).symm, support_zero,
      Finset.sum_empty]
  have hz : extAut fourierX (ιR L) ≠ 0 :=
    (_root_.map_ne_zero _).2 (Found.ιR_ne_zero' hL)
  have hL'0 : L' ≠ 0 := by
    rintro rfl
    rw [map_zero] at hL'
    exact mul_ne_zero (mul_ne_zero κ.ne_zero hz) (κ⁻¹).ne_zero hL'.symm
  have key : lowShiftInf L' = s := by
    rw [← ext_ιR _ lowShiftInf_mul hL'0, hL', ext_conj _ lowShiftInf_mul κ hz,
      extendD_fourierX (Found.ιR_ne_zero' hL),
      ext_ιR _ (fun L M hL hM => lowShift_mul' L M hL hM) hL, lowShift_of_has h]
  exact key ▸ lowShiftInf_spec hL'0

end DC1.HalfInt
