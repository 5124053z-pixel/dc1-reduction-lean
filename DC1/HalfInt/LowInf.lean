import DC1.Found.Low
import DC1.H1.Defs

/-!
# The lowest `y`-shift at `x = ∞` (`y = 1/x`) and its multiplicativity

The analogue at `∞` of `DC1/Found/Low.lean`. The expansion at `∞` is the ring map
`Ψ : ℂ(x) → ℂ((y))`, `x ↦ y⁻¹` (`IsFractionRing.lift` of `p ↦ p(y⁻¹)`); `coeffInf f n` is the
coefficient of `y^{-n}` of `Ψ f` (`coeffInf_eq`), and `Ψ(f') = -y² d/dy Ψ(f)` (`Ψ_oreD`).
An operator `L` with lowest `y`-shift `s` and polynomial `P = shiftPolyInf L s` sends `g` of
`y`-order `≥ μ` to an element of `y`-order `≥ μ + s` with coefficient `P(-μ) g_μ` (`act_low_inf`).
Testing on `x^m` gives `lowShiftInf (L M) = lowShiftInf L + lowShiftInf M`.

Also: shifts of monomial operators `c t^i ∂^n` at `0` and at `∞`, and the "vanishing below `s₀`"
conditions (closed under sums) that bound the lowest shift from below.
-/

noncomputable section

namespace DC1.HalfInt

open DC1 AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open scoped nonZeroDivisors RatFunc

/-! ## The expansion `Ψ` at `∞` -/

/-- `y = 1/x`. -/
def yv : LaurentSeries ℂ := HahnSeries.single (1 : ℤ) 1

/-- `x = y⁻¹`. -/
def yinv : LaurentSeries ℂ := HahnSeries.single (-1 : ℤ) 1

theorem single_one_pow (a : ℤ) (n : ℕ) :
    (HahnSeries.single a (1 : ℂ)) ^ n = HahnSeries.single ((n : ℤ) * a) 1 := by
  rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul]

theorem C_mul_single_one (c : ℂ) (a : ℤ) :
    HahnSeries.C c * HahnSeries.single a (1 : ℂ) = HahnSeries.single a c := by
  rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

/-- `p ↦ p(y⁻¹)`. -/
def φinf : ℂ[X] →+* LaurentSeries ℂ := eval₂RingHom HahnSeries.C yinv

theorem φinf_monomial (n : ℕ) (c : ℂ) :
    φinf (monomial n c) = HahnSeries.single (-(n : ℤ)) c := by
  rw [φinf, coe_eval₂RingHom, eval₂_monomial, yinv, single_one_pow, C_mul_single_one]
  congr 1; ring

theorem φinf_coeff (p : ℂ[X]) (n : ℕ) : (φinf p).coeff (-(n : ℤ)) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, HahnSeries.coeff_add, hp, hq, coeff_add]
  | monomial m c =>
    rw [φinf_monomial, HahnSeries.coeff_single, coeff_monomial]
    by_cases h : m = n
    · subst h; simp
    · rw [if_neg (by omega), if_neg h]

theorem φinf_injective : Function.Injective φinf := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext n
  rw [← φinf_coeff, hp, coeff_zero]
  rfl

/-- The expansion at `x = ∞`, in `y = 1/x`. -/
def Ψ : Kt →+* LaurentSeries ℂ := IsFractionRing.lift φinf_injective

theorem Ψ_poly (p : ℂ[X]) : Ψ (algebraMap ℂ[X] Kt p) = φinf p :=
  IsFractionRing.lift_algebraMap _ _

theorem algebraMap_LS_eq (q : ℂ[X]) :
    algebraMap ℂ[X] (LaurentSeries ℂ) q = eval₂ HahnSeries.C yv q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n c =>
    rw [Found.Φ_monomial, eval₂_monomial, yv, single_one_pow, C_mul_single_one, mul_one]

theorem φinf_rev (p : ℂ[X]) :
    φinf p = algebraMap ℂ[X] (LaurentSeries ℂ) p.reverse *
      HahnSeries.single (-(p.natDegree : ℤ)) 1 := by
  letI : Invertible yinv :=
    ⟨yv, by rw [yv, yinv, HahnSeries.single_mul_single]; simp,
      by rw [yv, yinv, HahnSeries.single_mul_single]; simp⟩
  have h := eval₂_reverse_mul_pow HahnSeries.C yinv p
  have hinv : ⅟yinv = yv := rfl
  have hy : yinv ^ p.natDegree = HahnSeries.single (-(p.natDegree : ℤ)) 1 := by
    rw [yinv, single_one_pow]; congr 1; ring
  rw [φinf, coe_eval₂RingHom, ← h, algebraMap_LS_eq, hinv, hy]

theorem single_div_single (a b : ℤ) :
    HahnSeries.single a (1 : ℂ) / HahnSeries.single b 1 =
      (HahnSeries.single (a - b) 1 : LaurentSeries ℂ) := by
  rw [div_eq_iff (by rw [Ne, HahnSeries.single_eq_zero_iff]; exact one_ne_zero),
    HahnSeries.single_mul_single, mul_one]
  congr 1; ring

/-- **(Ψ1)** `coeffInf f n` is the coefficient of `y^{-n}` in `Ψ f`. -/
theorem coeffInf_eq (f : Kt) (n : ℤ) : coeffInf f n = (Ψ f).coeff (-n) := by
  unfold coeffInf
  set r := toRat f
  have hf : f = algebraMap ℂ[X] Kt r.num / algebraMap ℂ[X] Kt r.denom := by
    apply toRat.injective
    rw [map_div₀, AlgEquiv.commutes, AlgEquiv.commutes]
    exact (RatFunc.num_div_denom r).symm
  change (algebraMap (RatFunc ℂ) (LaurentSeries ℂ)
    (algebraMap ℂ[X] (RatFunc ℂ) r.num.reverse / algebraMap ℂ[X] (RatFunc ℂ) r.denom.reverse)).coeff
      _ = _
  rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  conv_rhs => rw [hf, map_div₀, Ψ_poly, Ψ_poly, φinf_rev, φinf_rev, mul_div_mul_comm,
    single_div_single, mul_comm, HahnSeries.coeff_single_mul, one_mul]
  congr 1; ring

theorem coeffInf_poly (p : ℂ[X]) (n : ℕ) : coeffInf (algebraMap ℂ[X] Kt p) n = p.coeff n := by
  rw [coeffInf_eq, Ψ_poly, φinf_coeff]

/-- `-y² d/dy`, the image of `d/dx`. -/
def Dinf (F : LaurentSeries ℂ) : LaurentSeries ℂ := -(HahnSeries.single (2 : ℤ) 1 * Found.Dl F)

theorem Dl_coeff (F : LaurentSeries ℂ) (k : ℤ) :
    (Found.Dl F).coeff k = ((k + 1 : ℤ) : ℂ) * F.coeff (k + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    zsmul_eq_mul]
  push_cast; ring

theorem Dinf_coeff (F : LaurentSeries ℂ) (k : ℤ) :
    (Dinf F).coeff k = -(((k - 1 : ℤ) : ℂ) * F.coeff (k - 1)) := by
  rw [Dinf, HahnSeries.coeff_neg, HahnSeries.coeff_single_mul, one_mul, Dl_coeff]
  congr 2 <;> ring_nf

theorem Dl_φinf_mul (p : ℂ[X]) (F : LaurentSeries ℂ) :
    Found.Dl (φinf p * F) = Found.Dl (φinf p) * F + φinf p * Found.Dl F := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]; abel
  | monomial n c => rw [φinf_monomial]; exact Found.Dl_single_mul _ _ _

theorem Dinf_φinf_mul (p : ℂ[X]) (F : LaurentSeries ℂ) :
    Dinf (φinf p * F) = Dinf (φinf p) * F + φinf p * Dinf F := by
  simp only [Dinf, Dl_φinf_mul]; ring

theorem Dinf_φinf (p : ℂ[X]) : Dinf (φinf p) = φinf (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, derivative_add, map_add, ← hp, ← hq]
    simp only [Dinf, map_add]; ring
  | monomial n c =>
    rw [φinf_monomial, derivative_monomial, φinf_monomial]
    ext k
    rw [Dinf_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
    rcases n with _ | n
    · by_cases h : k - 1 = 0
      · have hk : ((k - 1 : ℤ) : ℂ) = 0 := by rw [h]; simp
        rw [hk]; simp
      · rw [if_neg (by simpa using h)]; simp
    · by_cases h : k = -(n : ℤ)
      · subst h
        rw [if_pos (by push_cast; ring), if_pos (by push_cast; ring)]; push_cast; ring
      · rw [if_neg (by push_cast; omega), if_neg (by push_cast; omega)]; simp

/-- **(Ψ2)** `Ψ(f') = -y² d/dy Ψ(f)`. -/
theorem Ψ_oreD (f : Kt) : Ψ (oreD f) = Dinf (Ψ f) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb' := Found.algebraMap_ne_zero hb0
  set f := algebraMap ℂ[X] Kt a / algebraMap ℂ[X] Kt b
  have hfb : algebraMap ℂ[X] Kt b * f = algebraMap ℂ[X] Kt a := mul_div_cancel₀ _ hb'
  have h1 := congrArg (fun z => Ψ (oreD z)) hfb
  simp only [OreDivisionDerivation.leibniz, Found.oreD_algebraMap_poly, map_add, map_mul, Ψ_poly] at h1
  have h2 := congrArg (fun z => Dinf (Ψ z)) hfb
  simp only [map_mul, Ψ_poly] at h2
  rw [Dinf_φinf_mul, Dinf_φinf, Dinf_φinf] at h2
  have hB : φinf b ≠ 0 := by
    rw [← Ψ_poly]; exact (map_ne_zero_iff _ Ψ.injective).mpr hb'
  apply mul_left_cancel₀ hB
  linear_combination h1 - h2

theorem Ψ_oreD_coeff (f : Kt) (k : ℤ) :
    (Ψ (oreD f)).coeff k = -(((k - 1 : ℤ) : ℂ) * (Ψ f).coeff (k - 1)) := by
  rw [Ψ_oreD, Dinf_coeff]

/-! ## Lowest `y`-shift at `∞` -/

theorem shiftPolyInf_eq (L : Rt) (s : ℤ) :
    shiftPolyInf L s = (coeffs L).support.sum fun j =>
      C ((Ψ ((coeffs L).coeff j)).coeff (s - j)) * descPochhammer ℂ j := by
  unfold shiftPolyInf
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeffInf_eq, neg_sub]

theorem low_vanish_inf {L : Rt} {s : ℤ} (h : HasLowestShiftInf L s) (j : ℕ) (n : ℤ)
    (hn : n < s - j) : (Ψ ((coeffs L).coeff j)).coeff n = 0 := by
  by_cases hj : j ∈ (coeffs L).support
  · have h0 := h.2 (n + j) (by omega)
    rw [shiftPolyInf_eq] at h0
    have := Found.desc_indep _ (fun j' => (Ψ ((coeffs L).coeff j')).coeff (n + j - j')) h0 j hj
    simpa using this
  · rw [notMem_support_iff.mp hj, map_zero]; rfl

theorem exists_lowInf {L : Rt} (hL : L ≠ 0) : ∃ s, HasLowestShiftInf L s := by
  have hne := support_nonempty.mpr (Found.coeffs_ne_zero' hL)
  obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image _
    (fun j : ℕ => (Ψ ((coeffs L).coeff j)).order + j) hne
  refine ⟨(Ψ ((coeffs L).coeff j0)).order + j0, ?_, ?_⟩
  · intro h0
    rw [shiftPolyInf_eq] at h0
    have := Found.desc_indep _ _ h0 j0 hj0
    have hl : Ψ ((coeffs L).coeff j0) ≠ 0 :=
      (map_ne_zero_iff _ Ψ.injective).mpr (mem_support_iff.mp hj0)
    apply hl
    rw [← HahnSeries.coeff_order_eq_zero]
    simpa using this
  · intro s' hs'
    rw [shiftPolyInf_eq]
    apply Finset.sum_eq_zero
    intro j hj
    have := hmin j hj
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), C_0, zero_mul]

open Classical in
/-- The lowest `y`-shift at `∞` (`0` if there is none). -/
def lowShiftInf (L : Rt) : ℤ :=
  if h : ∃ s, HasLowestShiftInf L s then Classical.choose h else 0

theorem lowShiftInf_spec {L : Rt} (hL : L ≠ 0) : HasLowestShiftInf L (lowShiftInf L) := by
  have h := exists_lowInf hL
  unfold lowShiftInf
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem hasLowestShiftInf_unique {L : Rt} {s s' : ℤ} (h : HasLowestShiftInf L s)
    (h' : HasLowestShiftInf L s') : s = s' := by
  rcases lt_trichotomy s s' with hl | he | hl
  · exact absurd (h'.2 s hl) h.1
  · exact he
  · exact absurd (h.2 s' hl) h'.1

theorem lowShiftInf_eq {L : Rt} {s : ℤ} (h : HasLowestShiftInf L s) : lowShiftInf L = s := by
  have hL : L ≠ 0 := by
    rintro rfl
    apply h.1
    unfold shiftPolyInf
    rw [show coeffs (0 : Rt) = 0 from map_zero (normalFormAddEquiv oreD).symm, support_zero,
      Finset.sum_empty]
  exact hasLowestShiftInf_unique (lowShiftInf_spec hL) h

/-! ## The action on the lowest term -/

theorem Ψ_iter_low {g : Kt} {μ : ℤ} (hg : ∀ n < μ, (Ψ g).coeff n = 0) (j : ℕ) :
    (∀ n < μ + j, (Ψ ((oreD : Kt → Kt)^[j] g)).coeff n = 0) ∧
      (Ψ ((oreD : Kt → Kt)^[j] g)).coeff (μ + j) =
        (descPochhammer ℂ j).eval (-(μ : ℂ)) * (Ψ g).coeff μ := by
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨fun n hn => ?_, ?_⟩
    · rw [Ψ_oreD_coeff, ih.1 (n - 1) (by push_cast at hn; omega), mul_zero, neg_zero]
    · rw [Ψ_oreD_coeff, show μ + ((j + 1 : ℕ) : ℤ) - 1 = μ + j by push_cast; ring, ih.2,
        descPochhammer_succ_eval]
      push_cast; ring

theorem act_low_inf {L : Rt} {s : ℤ} (hs : HasLowestShiftInf L s) {g : Kt} {μ : ℤ}
    (hg : ∀ n < μ, (Ψ g).coeff n = 0) :
    (∀ n < μ + s, (Ψ (act L g)).coeff n = 0) ∧
      (Ψ (act L g)).coeff (μ + s) = (shiftPolyInf L s).eval (-(μ : ℂ)) * (Ψ g).coeff μ := by
  have key : ∀ j, (∀ n < μ + s,
      (Ψ ((coeffs L).coeff j) * Ψ ((oreD : Kt → Kt)^[j] g)).coeff n = 0) ∧
      (Ψ ((coeffs L).coeff j) * Ψ ((oreD : Kt → Kt)^[j] g)).coeff (μ + s) =
        (Ψ ((coeffs L).coeff j)).coeff (s - j) *
          ((descPochhammer ℂ j).eval (-(μ : ℂ)) * (Ψ g).coeff μ) := by
    intro j
    have hF : ∀ n < s - j, (Ψ ((coeffs L).coeff j)).coeff n = 0 :=
      fun n hn => low_vanish_inf hs j n hn
    have hG := Ψ_iter_low hg j
    have := Found.laurent_mul_low hF hG.1
    rw [show s - j + (μ + j) = μ + s by ring] at this
    exact ⟨this.1, by rw [this.2, hG.2]⟩
  have hsum : ∀ n, (Ψ (act L g)).coeff n = ∑ j ∈ (coeffs L).support,
      (Ψ ((coeffs L).coeff j) * Ψ ((oreD : Kt → Kt)^[j] g)).coeff n := by
    intro n
    rw [Found.act_apply, map_sum, HahnSeries.coeff_sum]
    simp only [map_mul]
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [hsum]; exact Finset.sum_eq_zero fun j _ => (key j).1 n hn
  · rw [hsum, shiftPolyInf_eq, eval_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(key j).2, eval_mul, eval_C]
    ring

/-! ## Multiplicativity -/

theorem Ψ_X_pow (m : ℕ) : Ψ (algebraMap ℂ[X] Kt (X ^ m)) = HahnSeries.single (-(m : ℤ)) 1 := by
  rw [Ψ_poly, X_pow_eq_monomial, φinf_monomial]

theorem lowShiftInf_mul (L M : Rt) (hL : L ≠ 0) (hM : M ≠ 0) :
    lowShiftInf (L * M) = lowShiftInf L + lowShiftInf M := by
  have hLM := Found.Rt_mul_ne_zero hL hM
  have h0 := lowShiftInf_spec hL
  have h1 := lowShiftInf_spec hM
  have h2 := lowShiftInf_spec hLM
  set s0 := lowShiftInf L
  set s1 := lowShiftInf M
  set s2 := lowShiftInf (L * M)
  have hp : shiftPolyInf M s1 * (shiftPolyInf L s0).comp (X + C (-(s1 : ℂ))) *
      shiftPolyInf (L * M) s2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1.1 (comp_X_add_C_ne_zero_iff.mpr h0.1)) h2.1
  obtain ⟨m, hm⟩ := Found.exists_nat_eval_ne_zero hp
  simp only [eval_mul, eval_comp, eval_add, eval_X, eval_C] at hm
  have hm1 : (shiftPolyInf M s1).eval (m : ℂ) ≠ 0 := fun h => hm (by rw [h]; ring)
  have hm2 : (shiftPolyInf L s0).eval ((m : ℂ) + -(s1 : ℂ)) ≠ 0 := fun h => hm (by rw [h]; ring)
  have hm3 : (shiftPolyInf (L * M) s2).eval (m : ℂ) ≠ 0 := fun h => hm (by rw [h]; ring)
  set g := algebraMap ℂ[X] Kt (X ^ m)
  have hg : ∀ n < -(m : ℤ), (Ψ g).coeff n = 0 := fun n hn => by
    rw [Ψ_X_pow, HahnSeries.coeff_single, if_neg (by omega)]
  have hgm : (Ψ g).coeff (-(m : ℤ)) = 1 := by rw [Ψ_X_pow, HahnSeries.coeff_single, if_pos rfl]
  have A := act_low_inf h1 hg
  have B := act_low_inf h0 A.1
  have C' := act_low_inf h2 hg
  have hact : act (L * M) g = act L (act M g) := by rw [map_mul]; rfl
  rw [hact] at C'
  rw [A.2, hgm] at B
  rw [hgm] at C'
  push_cast at B C'
  simp only [neg_neg, neg_add_rev] at B C'
  rcases lt_trichotomy s2 (s0 + s1) with h | h | h
  · exfalso
    have := B.1 (-(m : ℤ) + s2) (by omega)
    rw [C'.2] at this
    exact mul_ne_zero hm3 one_ne_zero this
  · exact h
  · exfalso
    have := C'.1 (-(m : ℤ) + s1 + s0) (by omega)
    rw [B.2] at this
    apply mul_ne_zero _ (mul_ne_zero hm1 one_ne_zero) this
    convert hm2 using 2; ring

/-! ## Monomial operators -/

theorem coeffs_mono (f : Kt) (n : ℕ) :
    coeffs (normalCoefficient oreD f * dR ^ n) = monomial n f := by
  rw [dR, ← normalForm_monomial, Found.coeffs_normalForm']

theorem coeff0_monomial (i : ℕ) (c : ℂ) (k : ℤ) :
    coeff0 (algebraMap ℂ[X] Kt (monomial i c)) k = if k = i then c else 0 := by
  rw [Found.coeff0_eq, Found.Φ_poly, Found.Φ_monomial, HahnSeries.coeff_single]; congr

theorem Ψ_monomial_coeff (i : ℕ) (c : ℂ) (k : ℤ) :
    (Ψ (algebraMap ℂ[X] Kt (monomial i c))).coeff k = if k = -(i : ℤ) then c else 0 := by
  rw [Ψ_poly, φinf_monomial, HahnSeries.coeff_single]; congr

theorem mono_desc_ne_zero {c : ℂ} (hc : c ≠ 0) (n : ℕ) : C c * descPochhammer ℂ n ≠ 0 :=
  mul_ne_zero (C_ne_zero.2 hc) (monic_descPochhammer ℂ n).ne_zero

theorem hasLowestShift_mono {c : ℂ} (hc : c ≠ 0) (i n : ℕ) :
    HasLowestShift (normalCoefficient oreD (algebraMap ℂ[X] Kt (monomial i c)) * dR ^ n)
      ((i : ℤ) - n) := by
  have hf : algebraMap ℂ[X] Kt (monomial i c) ≠ 0 :=
    Found.algebraMap_ne_zero (by rwa [Ne, monomial_eq_zero_iff])
  have key : ∀ s, shiftPoly (normalCoefficient oreD (algebraMap ℂ[X] Kt (monomial i c)) * dR ^ n) s
      = C (if s + n = i then c else 0) * descPochhammer ℂ n := by
    intro s
    unfold shiftPoly
    rw [coeffs_mono, support_monomial n hf, Finset.sum_singleton, coeff_monomial, if_pos rfl,
      coeff0_monomial]
  refine ⟨?_, fun s' hs' => ?_⟩
  · rw [key, if_pos (by ring)]; exact mono_desc_ne_zero hc n
  · rw [key, if_neg (by omega), C_0, zero_mul]

theorem hasLowestShiftInf_mono {c : ℂ} (hc : c ≠ 0) (i n : ℕ) :
    HasLowestShiftInf (normalCoefficient oreD (algebraMap ℂ[X] Kt (monomial i c)) * dR ^ n)
      ((n : ℤ) - i) := by
  have hf : algebraMap ℂ[X] Kt (monomial i c) ≠ 0 :=
    Found.algebraMap_ne_zero (by rwa [Ne, monomial_eq_zero_iff])
  have key : ∀ s, shiftPolyInf
      (normalCoefficient oreD (algebraMap ℂ[X] Kt (monomial i c)) * dR ^ n) s
      = C (if s - n = -(i : ℤ) then c else 0) * descPochhammer ℂ n := by
    intro s
    rw [shiftPolyInf_eq, coeffs_mono, support_monomial n hf, Finset.sum_singleton, coeff_monomial,
      if_pos rfl, Ψ_monomial_coeff]
  refine ⟨?_, fun s' hs' => ?_⟩
  · rw [key, if_pos (by ring)]; exact mono_desc_ne_zero hc n
  · rw [key, if_neg (by omega), C_0, zero_mul]

/-! ## Vanishing below a shift (lower bounds, closed under sums) -/

/-- All terms of `L` at `0` have shift `≥ s₀`. -/
def Vanish0 (L : Rt) (s₀ : ℤ) : Prop :=
  ∀ (j : ℕ) (n : ℤ), n < s₀ + j → coeff0 ((coeffs L).coeff j) n = 0

/-- All terms of `L` at `∞` have `y`-shift `≥ s₀`. -/
def VanishInf (L : Rt) (s₀ : ℤ) : Prop :=
  ∀ (j : ℕ) (n : ℤ), n < s₀ - j → (Ψ ((coeffs L).coeff j)).coeff n = 0

theorem coeffs_sum {ι : Type*} (S : Finset ι) (T : ι → Rt) :
    coeffs (∑ m ∈ S, T m) = ∑ m ∈ S, coeffs (T m) :=
  map_sum (normalFormAddEquiv oreD).symm _ _

theorem vanish0_sum {ι : Type*} (S : Finset ι) (T : ι → Rt) {s₀ : ℤ}
    (h : ∀ m ∈ S, Vanish0 (T m) s₀) : Vanish0 (∑ m ∈ S, T m) s₀ := by
  intro j n hn
  rw [coeffs_sum, finsetSum_coeff, Found.coeff0_eq, map_sum, HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun m hm => h m hm j n hn

theorem vanishInf_sum {ι : Type*} (S : Finset ι) (T : ι → Rt) {s₀ : ℤ}
    (h : ∀ m ∈ S, VanishInf (T m) s₀) : VanishInf (∑ m ∈ S, T m) s₀ := by
  intro j n hn
  rw [coeffs_sum, finsetSum_coeff, map_sum, HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun m hm => h m hm j n hn

theorem vanish0_of_has {T : Rt} {s s₀ : ℤ} (h : HasLowestShift T s) (hs : s₀ ≤ s) :
    Vanish0 T s₀ := fun j n hn => Found.low_vanish h j n (by omega)

theorem vanishInf_of_has {T : Rt} {s s₀ : ℤ} (h : HasLowestShiftInf T s) (hs : s₀ ≤ s) :
    VanishInf T s₀ := fun j n hn => low_vanish_inf h j n (by omega)

theorem le_lowShift_of_vanish0 {L : Rt} (hL : L ≠ 0) {s₀ : ℤ} (h : Vanish0 L s₀) :
    s₀ ≤ lowShift L := by
  by_contra hlt
  push Not at hlt
  apply (Found.lowShift_spec hL).1
  unfold shiftPoly
  exact Finset.sum_eq_zero fun j _ => by rw [h j _ (by omega), C_0, zero_mul]

theorem le_lowShiftInf_of_vanishInf {L : Rt} (hL : L ≠ 0) {s₀ : ℤ} (h : VanishInf L s₀) :
    s₀ ≤ lowShiftInf L := by
  by_contra hlt
  push Not at hlt
  apply (lowShiftInf_spec hL).1
  rw [shiftPolyInf_eq]
  exact Finset.sum_eq_zero fun j _ => by rw [h j _ (by omega), C_0, zero_mul]

end DC1.HalfInt
