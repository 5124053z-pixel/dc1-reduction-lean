import DC1.Found.VR

/-!
# Multiplicativity of the lowest shift at `t = 0`

`ℂ(t)[∂]` acts on `ℂ(t)` (`act`); through the Laurent expansion at `0` an operator `L` with
lowest shift `s` and indicial polynomial `f = shiftPoly L s` sends `g` of order `≥ μ` to an
element of order `≥ μ + s`, with coefficient `f(μ) g_μ` at `μ + s`. Applying this to `t^m`
for a suitable `m` gives `lowShift (L M) = lowShift L + lowShift M`.
-/

noncomputable section

namespace DC1.Found

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open scoped nonZeroDivisors RatFunc

/-- The Laurent expansion at `0`. -/
def Φ : Kt →+* LaurentSeries ℂ :=
  (algebraMap (RatFunc ℂ) (LaurentSeries ℂ)).comp toRat.toRingHom

theorem coeff0_eq (f : Kt) (n : ℤ) : coeff0 f n = (Φ f).coeff n := rfl

theorem Φ_injective : Function.Injective Φ :=
  (algebraMap (RatFunc ℂ) (LaurentSeries ℂ)).injective.comp toRat.injective

theorem Φ_poly (p : ℂ[X]) : Φ (algebraMap ℂ[X] Kt p) = algebraMap ℂ[X] (LaurentSeries ℂ) p := by
  simp only [Φ, RingHom.comp_apply, AlgEquiv.toRingEquiv_eq_coe, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]

theorem Φ_monomial (n : ℕ) (c : ℂ) :
    algebraMap ℂ[X] (LaurentSeries ℂ) (monomial n c) = HahnSeries.single (n : ℤ) c := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
  simp

/-- The derivative of Laurent series. -/
abbrev Dl : LaurentSeries ℂ →ₗ[ℂ] LaurentSeries ℂ := LaurentSeries.derivative ℂ

theorem Dl_single (n : ℤ) (c : ℂ) : Dl (HahnSeries.single n c) = HahnSeries.single (n - 1) (n * c) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]
  congr 1
  simp [Ring.choose_one_right]

theorem Dl_single_mul (n : ℤ) (c : ℂ) (F : LaurentSeries ℂ) :
    Dl (HahnSeries.single n c * F) = Dl (HahnSeries.single n c) * F + HahnSeries.single n c * Dl F := by
  ext m
  rw [Dl_single, HahnSeries.coeff_add, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul]
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff,
    HahnSeries.coeff_single_mul, Ring.choose_one_right, Nat.cast_one]
  rw [show m + 1 - n = m - (n - 1) by ring, show m - n + 1 = m - (n - 1) by ring]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem Dl_poly_mul (p : ℂ[X]) (F : LaurentSeries ℂ) :
    Dl (algebraMap ℂ[X] (LaurentSeries ℂ) p * F) =
      Dl (algebraMap ℂ[X] (LaurentSeries ℂ) p) * F + algebraMap ℂ[X] (LaurentSeries ℂ) p * Dl F := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]; abel
  | monomial n c => rw [Φ_monomial]; exact Dl_single_mul _ _ _

theorem Dl_poly (p : ℂ[X]) :
    Dl (algebraMap ℂ[X] (LaurentSeries ℂ) p) = algebraMap ℂ[X] (LaurentSeries ℂ) (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [Φ_monomial, Dl_single, derivative_monomial, Φ_monomial]
    rcases n with _ | n
    · simp
    · push_cast; congr 1 <;> ring_nf

theorem Φ_oreD (f : Kt) : Φ (oreD f) = Dl (Φ f) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb' := algebraMap_ne_zero hb0
  set f := algebraMap ℂ[X] Kt a / algebraMap ℂ[X] Kt b
  have hfb : algebraMap ℂ[X] Kt b * f = algebraMap ℂ[X] Kt a := mul_div_cancel₀ _ hb'
  have h1 := congrArg (fun z => Φ (oreD z)) hfb
  simp only [OreDivisionDerivation.leibniz, oreD_algebraMap_poly, map_add, map_mul, Φ_poly] at h1
  have h2 := congrArg (fun z => Dl (Φ z)) hfb
  simp only [map_mul, Φ_poly] at h2
  rw [Dl_poly_mul, Dl_poly, Dl_poly] at h2
  have hB : algebraMap ℂ[X] (LaurentSeries ℂ) b ≠ 0 := by
    rw [← Φ_poly]; exact (map_ne_zero_iff _ Φ_injective).mpr hb'
  apply mul_left_cancel₀ hB
  linear_combination h1 - h2

theorem Φ_oreD_iterate (i : ℕ) (f : Kt) : Φ ((oreD : Kt → Kt)^[i] f) = (Dl : _ → _)^[i] (Φ f) := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, Φ_oreD]

/-! ## The action on `ℂ(t)` -/

theorem act_apply (L : Rt) (g : Kt) :
    act L g = ∑ j ∈ (coeffs L).support, (coeffs L).coeff j * (oreD : Kt → Kt)^[j] g := by
  show (OreDivision.OreAmbient.eval oreD
    (⟨mulOp, dKt.toLinearMap, mulOp_relation⟩ : OreDivision.OreAmbient Kt (Module.End ℂ Kt) oreD)
    (coeffs L)) g = _
  rw [OreDivision.OreAmbient.eval, Polynomial.sum_def, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Module.End.mul_apply, Module.End.pow_apply]
  rfl

/-! ## Laurent coefficients of products -/

theorem laurent_mul_low {F G : LaurentSeries ℂ} {α β : ℤ} (hF : ∀ n < α, F.coeff n = 0)
    (hG : ∀ n < β, G.coeff n = 0) :
    (∀ n < α + β, (F * G).coeff n = 0) ∧ (F * G).coeff (α + β) = F.coeff α * G.coeff β := by
  by_cases hF0 : F = 0
  · subst hF0; simp
  by_cases hG0 : G = 0
  · subst hG0; simp
  have hα : α ≤ F.order := by
    by_contra h; push_neg at h
    exact hF0 (HahnSeries.coeff_order_eq_zero.mp (hF _ h))
  have hβ : β ≤ G.order := by
    by_contra h; push_neg at h
    exact hG0 (HahnSeries.coeff_order_eq_zero.mp (hG _ h))
  have hord := HahnSeries.order_mul hF0 hG0
  constructor
  · intro n hn; apply HahnSeries.coeff_eq_zero_of_lt_order; rw [hord]; omega
  · by_cases h : F.order = α ∧ G.order = β
    · rw [← h.1, ← h.2, HahnSeries.coeff_mul_order_add_order, HahnSeries.leadingCoeff_eq,
        HahnSeries.leadingCoeff_eq]
    · have : α + β < (F * G).order := by rw [hord]; omega
      rw [HahnSeries.coeff_eq_zero_of_lt_order this]
      rcases not_and_or.mp h with h | h
      · rw [HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_ne hα (Ne.symm h)), zero_mul]
      · rw [HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_ne hβ (Ne.symm h)), mul_zero]

/-! ## Falling factorials and shifts -/

theorem desc_indep (S : Finset ℕ) (c : ℕ → ℂ)
    (h : ∑ j ∈ S, C (c j) * descPochhammer ℂ j = 0) : ∀ j ∈ S, c j = 0 := by
  classical
  by_contra hne
  push_neg at hne
  set T := S.filter (fun j => c j ≠ 0)
  have hT : T.Nonempty := by
    obtain ⟨j, hj, hc⟩ := hne; exact ⟨j, Finset.mem_filter.mpr ⟨hj, hc⟩⟩
  have hm := Finset.mem_filter.mp (T.max'_mem hT)
  have h2 := congrArg (fun p => p.coeff (T.max' hT)) h
  simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at h2
  rw [Finset.sum_eq_single (T.max' hT)] at h2
  · have hmon := monic_descPochhammer ℂ (T.max' hT)
    rw [Monic, leadingCoeff, descPochhammer_natDegree] at hmon
    rw [hmon, mul_one] at h2
    exact hm.2 h2
  · intro j hj hjm
    by_cases hcj : c j = 0
    · simp [hcj]
    have hjT : j ∈ T := Finset.mem_filter.mpr ⟨hj, hcj⟩
    have hlt : j < T.max' hT := lt_of_le_of_ne (T.le_max' j hjT) hjm
    rw [coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree]; exact hlt), mul_zero]
  · intro h3; exact absurd hm.1 h3

theorem coeff0_zero (n : ℤ) : coeff0 0 n = 0 := by
  rw [coeff0_eq, map_zero]; rfl

theorem low_vanish {L : Rt} {s : ℤ} (h : HasLowestShift L s) (j : ℕ) (n : ℤ) (hn : n < s + j) :
    coeff0 ((coeffs L).coeff j) n = 0 := by
  by_cases hj : j ∈ (coeffs L).support
  · have h0 := h.2 (n - j) (by omega)
    unfold shiftPoly at h0
    have := desc_indep _ (fun j' => coeff0 ((coeffs L).coeff j') (n - j + j')) h0 j hj
    simpa using this
  · rw [notMem_support_iff.mp hj]; exact coeff0_zero n

theorem exists_low {L : Rt} (hL : L ≠ 0) : ∃ s, HasLowestShift L s := by
  have hne := support_nonempty.mpr (coeffs_ne_zero' hL)
  obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image _
    (fun j : ℕ => (Φ ((coeffs L).coeff j)).order - j) hne
  refine ⟨(Φ ((coeffs L).coeff j0)).order - j0, ?_, ?_⟩
  · intro h0
    have := desc_indep _ _ h0 j0 hj0
    have hl : Φ ((coeffs L).coeff j0) ≠ 0 :=
      (map_ne_zero_iff _ Φ_injective).mpr (mem_support_iff.mp hj0)
    apply hl
    rw [← HahnSeries.coeff_order_eq_zero]
    rw [coeff0_eq] at this
    simpa using this
  · intro s' hs'
    unfold shiftPoly
    apply Finset.sum_eq_zero
    intro j hj
    have := hmin j hj
    rw [coeff0_eq, HahnSeries.coeff_eq_zero_of_lt_order (by omega), C_0, zero_mul]

theorem lowShift_spec {L : Rt} (hL : L ≠ 0) : HasLowestShift L (lowShift L) := by
  have h := exists_low hL
  unfold lowShift
  rw [dif_pos h]
  exact Classical.choose_spec h

/-! ## The action of an operator on the lowest term -/

theorem smeval_desc (j : ℕ) (μ : ℤ) (c : ℂ) :
    (descPochhammer ℤ j).smeval μ • c = (descPochhammer ℂ j).eval (μ : ℂ) * c := by
  rw [← eval_eq_smeval, zsmul_eq_mul, descPochhammer_eval_cast]

theorem act_low {L : Rt} {s : ℤ} (hs : HasLowestShift L s) {g : Kt} {μ : ℤ}
    (hg : ∀ n < μ, coeff0 g n = 0) :
    (∀ n < μ + s, coeff0 (act L g) n = 0) ∧
      coeff0 (act L g) (μ + s) = (shiftPoly L s).eval (μ : ℂ) * coeff0 g μ := by
  have key : ∀ j, (∀ n < μ + s,
      (Φ ((coeffs L).coeff j) * Φ ((oreD : Kt → Kt)^[j] g)).coeff n = 0) ∧
      (Φ ((coeffs L).coeff j) * Φ ((oreD : Kt → Kt)^[j] g)).coeff (μ + s) =
        coeff0 ((coeffs L).coeff j) (s + j) * ((descPochhammer ℂ j).eval (μ : ℂ) * coeff0 g μ) := by
    intro j
    have hF : ∀ n < s + j, (Φ ((coeffs L).coeff j)).coeff n = 0 :=
      fun n hn => low_vanish hs j n hn
    have hG : ∀ n < μ - j, (Φ ((oreD : Kt → Kt)^[j] g)).coeff n = 0 := by
      intro n hn
      rw [Φ_oreD_iterate, LaurentSeries.derivative_iterate_coeff, ← coeff0_eq, hg _ (by omega),
        smul_zero]
    have := laurent_mul_low hF hG
    rw [show s + j + (μ - j) = μ + s by ring] at this
    refine ⟨this.1, ?_⟩
    rw [this.2, Φ_oreD_iterate, LaurentSeries.derivative_iterate_coeff,
      show μ - j + j = μ by ring, ← coeff0_eq, ← coeff0_eq, smeval_desc]
  have hsum : ∀ n, coeff0 (act L g) n = ∑ j ∈ (coeffs L).support,
      (Φ ((coeffs L).coeff j) * Φ ((oreD : Kt → Kt)^[j] g)).coeff n := by
    intro n
    rw [coeff0_eq, act_apply, map_sum, HahnSeries.coeff_sum]
    simp only [map_mul]
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [hsum]; exact Finset.sum_eq_zero fun j _ => (key j).1 n hn
  · rw [hsum, shiftPoly, eval_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(key j).2, eval_mul, eval_C]
    ring

/-! ## Multiplicativity -/

theorem exists_nat_eval_ne_zero {p : ℂ[X]} (hp : p ≠ 0) : ∃ m : ℕ, p.eval (m : ℂ) ≠ 0 := by
  by_contra h
  push_neg at h
  apply hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℂ)) Nat.cast_injective
  intro m; exact h m

theorem coeff0_X_pow (m : ℕ) (n : ℤ) :
    coeff0 (algebraMap ℂ[X] Kt (X ^ m)) n = if n = m then 1 else 0 := by
  rw [coeff0_eq, Φ_poly, ← monomial_one_right_eq_X_pow, Φ_monomial, HahnSeries.coeff_single]
  congr

theorem _root_.DC1.lowShift_mul' (L M : Rt) (hL : L ≠ 0) (hM : M ≠ 0) :
    lowShift (L * M) = lowShift L + lowShift M := by
  have hLM := Rt_mul_ne_zero hL hM
  have h0 := lowShift_spec hL
  have h1 := lowShift_spec hM
  have h2 := lowShift_spec hLM
  set s0 := lowShift L
  set s1 := lowShift M
  set s2 := lowShift (L * M)
  have hp : shiftPoly M s1 * (shiftPoly L s0).comp (X + C (s1 : ℂ)) * shiftPoly (L * M) s2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1.1 (comp_X_add_C_ne_zero_iff.mpr h0.1)) h2.1
  obtain ⟨m, hm⟩ := exists_nat_eval_ne_zero hp
  simp only [eval_mul, eval_comp, eval_add, eval_X, eval_C] at hm
  have hm1 : (shiftPoly M s1).eval (m : ℂ) ≠ 0 := fun h => hm (by rw [h]; ring)
  have hm2 : (shiftPoly L s0).eval ((m : ℂ) + s1) ≠ 0 := fun h => hm (by rw [h]; ring)
  have hm3 : (shiftPoly (L * M) s2).eval (m : ℂ) ≠ 0 := fun h => hm (by rw [h]; ring)
  set g := algebraMap ℂ[X] Kt (X ^ m)
  have hg : ∀ n < (m : ℤ), coeff0 g n = 0 := fun n hn => by
    rw [coeff0_X_pow, if_neg (by omega)]
  have hgm : coeff0 g m = 1 := by rw [coeff0_X_pow, if_pos rfl]
  have A := act_low h1 hg
  have B := act_low h0 A.1
  have C' := act_low h2 hg
  have hact : act (L * M) g = act L (act M g) := by rw [map_mul]; rfl
  rw [hact] at C'
  rw [A.2, hgm] at B
  rw [hgm] at C'
  push_cast at B C'
  rcases lt_trichotomy s2 (s0 + s1) with h | h | h
  · exfalso
    have := B.1 (m + s2) (by omega)
    rw [C'.2] at this
    exact mul_ne_zero hm3 one_ne_zero this
  · exact h
  · exfalso
    have := C'.1 (m + s1 + s0) (by omega)
    rw [B.2] at this
    exact mul_ne_zero hm2 (mul_ne_zero hm1 one_ne_zero) this

end DC1.Found
