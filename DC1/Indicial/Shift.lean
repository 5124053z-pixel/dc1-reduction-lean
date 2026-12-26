import DC1.Indicial.Model

/-!
# The shift formula for the action on `TV V` (node M3 of `PLAN.md`)

`cf (act N L u) p = Σ_{a ≤ n ≤ p - s₀} f_{p-n}(N + n) (cf u n)`, `f_s = shiftPoly L s`.
-/

noncomputable section

namespace DC1.Indicial

open DC1 AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `u` has no coefficients below position `a`. -/
def Ge (a : ℤ) (u : TV V) : Prop := ∀ n < a, cf u n = 0

/-- Every `ℓ_j` of `L` has order `≥ s₀ + j` at `0` (no shift below `s₀`). -/
def LowerBd (L : Rt) (s₀ : ℤ) : Prop :=
  ∀ j : ℕ, ∀ k : ℤ, k < s₀ + j → coeff0 ((coeffs L).coeff j) k = 0

/-- The polynomial `X + n`. -/
def shX (n : ℤ) : ℂ[X] := X + C (n : ℂ)

theorem aeval_shX (N : Module.End ℂ V) (n : ℤ) (v : V) :
    aeval N (shX n) v = N v + (n : ℂ) • v := by
  simp [shX]
  exact (Int.cast_smul_eq_zsmul ℂ n v).symm

theorem cf_thetaT' (N : Module.End ℂ V) (u : TV V) (n : ℤ) :
    cf (thetaT N u) n = aeval N (shX n) (cf u n) := by
  rw [aeval_shX]; rfl

/-- Cauchy product with explicit bounds. -/
theorem cf_smul_Icc (a : LS) (u : TV V) (A B p : ℤ) (ha : ∀ i < A, a.coeff i = 0)
    (hu : Ge B u) :
    cf (a • u) p = ∑ i ∈ Finset.Icc A (p - B), a.coeff i • cf u (p - i) := by
  classical
  unfold cf
  rw [HahnModule.coeff_smul]
  have hinj : Set.InjOn (fun i : ℤ => (i, p - i)) (Finset.Icc A (p - B) : Set ℤ) :=
    fun i _ j _ h => (Prod.mk.inj h).1
  rw [← Finset.sum_image (f := fun ij : ℤ × ℤ => a.coeff ij.1 •
    ((HahnModule.of ℂ).symm u).coeff ij.2) hinj]
  apply Finset.sum_subset
  · rintro ⟨i, j⟩ hij
    rw [Finset.mem_vaddAntidiagonal] at hij
    obtain ⟨hi, hj, hij⟩ := hij
    change i + j = p at hij
    rw [Finset.mem_image]
    refine ⟨i, Finset.mem_Icc.mpr ⟨?_, ?_⟩, by simp; omega⟩
    · by_contra h; exact hi (ha i (by omega))
    · by_contra h; exact hj (hu j (by omega))
  · rintro ⟨i, j⟩ h1 h2
    rw [Finset.mem_image] at h1
    obtain ⟨i', -, hi'⟩ := h1
    simp only [Prod.mk.injEq] at hi'
    obtain ⟨rfl, rfl⟩ := hi'
    rw [Finset.mem_vaddAntidiagonal] at h2
    simp only [HahnSeries.mem_support, ne_eq, not_and] at h2
    by_cases h : a.coeff i' = 0
    · simp [h]
    · have := h2 h
      by_cases h' : ((HahnModule.of ℂ).symm u).coeff (p - i') = 0
      · simp [h']
      · exact absurd (by change i' + (p - i') = p; ring) (this h')

theorem cf_tinv_smul (v : TV V) (q : ℤ) : cf (tinv • v) q = cf v (q + 1) := by
  have := HahnModule.coeff_single_smul_vadd (R := ℂ) (r := (1 : ℂ)) (x := v) (a := q + 1)
    (b := (-1 : ℤ))
  rw [one_smul] at this
  have h : (-1 : ℤ) +ᵥ (q + 1) = q := by change -1 + (q + 1) = q; ring
  rw [h] at this
  exact this

theorem cf_dT (N : Module.End ℂ V) (u : TV V) (q : ℤ) :
    cf (dT N u) q = aeval N (shX (q + 1)) (cf u (q + 1)) := by
  rw [dT, Module.End.mul_apply, mulT_apply, cf_tinv_smul, cf_thetaT']

/-- `∂^j` at position `q` is `[N + q + j]_j`. -/
theorem cf_dT_pow (N : Module.End ℂ V) (u : TV V) (j : ℕ) (q : ℤ) :
    cf ((dT N ^ j) u) q =
      aeval N ((descPochhammer ℂ j).comp (shX (q + j))) (cf u (q + j)) := by
  induction j generalizing q with
  | zero => simp [descPochhammer_zero]
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, cf_dT, ih]
    have e : q + 1 + (j : ℤ) = q + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, ← Module.End.mul_apply, ← map_mul, descPochhammer_succ_right, mul_comp, mul_comm]
    congr 3
    simp [shX]; ring

theorem ge_dT_pow (N : Module.End ℂ V) {u : TV V} {a : ℤ} (hu : Ge a u) (j : ℕ) :
    Ge (a - j) ((dT N ^ j) u) := by
  intro q hq
  rw [cf_dT_pow, hu _ (by omega), map_zero]

theorem act_apply_eq (N : Module.End ℂ V) (L : Rt) (u : TV V) :
    act N L u = ∑ j ∈ (coeffs L).support, lser ((coeffs L).coeff j) • (dT N ^ j) u := by
  have h : act N L = ∑ j ∈ (coeffs L).support, mulT (lser ((coeffs L).coeff j)) * dT N ^ j := by
    show OreDivision.OreAmbient.eval oreD _ (coeffs L) = _
    rw [OreDivision.OreAmbient.eval, Polynomial.sum_def]; rfl
  rw [h, LinearMap.sum_apply]
  rfl

/-- **The shift formula.** -/
theorem cf_act (N : Module.End ℂ V) (L : Rt) (u : TV V) (a s₀ : ℤ) (hu : Ge a u)
    (hL : LowerBd L s₀) (p : ℤ) :
    cf (act N L u) p = ∑ n ∈ Finset.Icc a (p - s₀),
      aeval N ((shiftPoly L (p - n)).comp (shX n)) (cf u n) := by
  rw [act_apply_eq]
  have hcf : ∀ (s : Finset ℕ) (F : ℕ → TV V), cf (∑ j ∈ s, F j) p = ∑ j ∈ s, cf (F j) p := by
    intro s F
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, cf_add, ih]
  rw [hcf]
  simp only [shiftPoly, Polynomial.sum_comp, map_sum,
    LinearMap.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [cf_smul_Icc (lser ((coeffs L).coeff j)) _ (s₀ + j) (a - j) p (fun i hi => hL j i hi) (ge_dT_pow N hu j)]
  apply Finset.sum_nbij' (fun i => p - i + j) (fun n => p - n + j)
  · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  · intro i _; show p - (p - i + j) + j = i; ring
  · intro i _; show p - (p - i + j) + j = i; ring
  · intro i _
    rw [cf_dT_pow]
    have e2 : p - (p - i + j) + (j : ℤ) = i := by ring
    rw [C_mul_comp, map_mul, Module.End.mul_apply, aeval_C, Module.algebraMap_end_apply,
      lser_coeff, e2]

/-! ## Consequences -/

theorem descP_indep (a : ℕ → ℂ) (n : ℕ)
    (h : ∑ j ∈ Finset.range n, C (a j) * descPochhammer ℂ j = 0) : ∀ j < n, a j = 0 := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [Finset.sum_range_succ] at h
    have hc : (∑ j ∈ Finset.range n, C (a j) * descPochhammer ℂ j).coeff n = 0 := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero (fun j hj => ?_)
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      calc (C (a j) * descPochhammer ℂ j).natDegree ≤ (descPochhammer ℂ j).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
        _ = j := descPochhammer_natDegree ℂ j
        _ < n := Finset.mem_range.mp hj
    have hn : a n = 0 := by
      have := congrArg (fun q => q.coeff n) h
      simp only [Polynomial.coeff_add, hc, zero_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_zero] at this
      have h1 : (descPochhammer ℂ n).coeff n = 1 := by
        have := (monic_descPochhammer ℂ n).leadingCoeff
        rwa [Polynomial.leadingCoeff, descPochhammer_natDegree] at this
      rwa [h1, mul_one] at this
    rw [hn, map_zero, zero_mul, add_zero] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact ih h j hj
    · rw [hj]; exact hn

theorem shiftPoly_eq_range (L : Rt) (s : ℤ) :
    shiftPoly L s = ∑ j ∈ Finset.range ((coeffs L).natDegree + 1),
      C (coeff0 ((coeffs L).coeff j) (s + j)) * descPochhammer ℂ j := by
  unfold shiftPoly
  apply Finset.sum_subset
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj))
  · intro j _ hj
    rw [Polynomial.notMem_support_iff.mp hj]
    simp [coeff0, toRat]

theorem coeff0_eq_zero_of_shiftPoly (L : Rt) (s : ℤ) (h : shiftPoly L s = 0) (j : ℕ) :
    coeff0 ((coeffs L).coeff j) (s + j) = 0 := by
  by_cases hj : j < (coeffs L).natDegree + 1
  · rw [shiftPoly_eq_range] at h
    exact descP_indep (fun j => coeff0 ((coeffs L).coeff j) (s + j)) _ h j hj
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [coeff0, toRat]

theorem HasLowestShift.lowerBd {L : Rt} {s : ℤ} (h : HasLowestShift L s) : LowerBd L s := by
  intro j k hk
  have := coeff0_eq_zero_of_shiftPoly L (k - j) (h.2 _ (by omega)) j
  rwa [sub_add_cancel] at this

theorem exists_lowerBd (L : Rt) : ∃ s₀, LowerBd L s₀ := by
  let o : ℕ → ℤ := fun j => (lser ((coeffs L).coeff j)).order - j
  refine ⟨-∑ j ∈ (coeffs L).support, |o j|, fun j k hk => ?_⟩
  by_cases hj : j ∈ (coeffs L).support
  · have h1 : |o j| ≤ ∑ j ∈ (coeffs L).support, |o j| :=
      Finset.single_le_sum (f := fun j => |o j|) (fun _ _ => abs_nonneg _) hj
    have h2 : -|o j| ≤ o j := neg_abs_le _
    rw [← lser_coeff]
    simp only [o] at h1 h2 hk
    exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  · rw [Polynomial.notMem_support_iff.mp hj]
    simp [coeff0, toRat]

theorem ge_act (N : Module.End ℂ V) {L : Rt} {s₀ a : ℤ} (hL : LowerBd L s₀) {u : TV V}
    (hu : Ge a u) : Ge (a + s₀) (act N L u) := by
  intro p hp
  rw [cf_act N L u a s₀ hu hL p, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

theorem cf_act_low (N : Module.End ℂ V) {L : Rt} {s₀ a : ℤ} (hL : LowerBd L s₀) {u : TV V}
    (hu : Ge a u) :
    cf (act N L u) (a + s₀) = aeval N ((shiftPoly L s₀).comp (shX a)) (cf u a) := by
  rw [cf_act N L u a s₀ hu hL, show a + s₀ - s₀ = a by ring, Finset.Icc_self,
    Finset.sum_singleton, show a + s₀ - a = s₀ by ring]

theorem ge_mono {a b : ℤ} (h : a ≤ b) {u : TV V} (hu : Ge b u) : Ge a u :=
  fun n hn => hu n (by omega)

theorem ge_add {a : ℤ} {u v : TV V} (hu : Ge a u) (hv : Ge a v) : Ge a (u + v) :=
  fun n hn => by rw [cf_add, hu n hn, hv n hn, add_zero]

theorem ge_smul {a : ℤ} {u : TV V} (c : ℂ) (hu : Ge a u) : Ge a (c • u) :=
  fun n hn => by rw [cf_smul, hu n hn, smul_zero]

theorem ge_zero (a : ℤ) : Ge a (0 : TV V) := fun n _ => rfl

theorem exists_low (u : TV V) (hu : u ≠ 0) : ∃ n, Ge n u ∧ cf u n ≠ 0 := by
  have h0 : (HahnModule.of ℂ).symm u ≠ 0 := fun h => hu (by
    have := congrArg (HahnModule.of ℂ) h; simpa using this)
  refine ⟨((HahnModule.of ℂ).symm u).order, fun n hn => ?_, ?_⟩
  · exact HahnSeries.coeff_eq_zero_of_lt_order hn
  · exact fun h => h0 (HahnSeries.coeff_order_eq_zero.mp h)

/-- The element `γ t^{(n)}`. -/
def sgl (n : ℤ) (γ : V) : TV V := HahnModule.of ℂ (HahnSeries.single n γ)

theorem cf_sgl (n : ℤ) (γ : V) (m : ℤ) : cf (sgl n γ) m = if m = n then γ else 0 := by
  simp [sgl, cf, HahnSeries.coeff_single]

theorem ge_sgl (n : ℤ) (γ : V) : Ge n (sgl n γ) := fun m hm => by
  rw [cf_sgl, if_neg (by omega)]

theorem shiftPoly_eq_zero_of_lt {L : Rt} {s₀ : ℤ} (hL : LowerBd L s₀) {s : ℤ} (hs : s < s₀) :
    shiftPoly L s = 0 := by
  unfold shiftPoly
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [hL j (s + j) (by omega), map_zero, zero_mul]

/-- The matrix entries: `cf (L (γ t^{(v)})) u = f_{u-v}(N + v) γ`. -/
theorem cf_act_sgl (N : Module.End ℂ V) (L : Rt) (v : ℤ) (γ : V) (u : ℤ) :
    cf (act N L (sgl v γ)) u = aeval N ((shiftPoly L (u - v)).comp (shX v)) γ := by
  obtain ⟨s₀, hL⟩ := exists_lowerBd L
  rw [cf_act N L _ v s₀ (ge_sgl v γ) hL]
  by_cases h : v ≤ u - s₀
  · rw [Finset.sum_eq_single v]
    · rw [cf_sgl, if_pos rfl]
    · intro n hn hnv; rw [cf_sgl, if_neg hnv, map_zero]
    · intro hv; exact absurd (Finset.mem_Icc.mpr ⟨le_refl _, h⟩) hv
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, shiftPoly_eq_zero_of_lt hL (by omega),
      zero_comp, map_zero, LinearMap.zero_apply]

/-! ## Naturality in `(V, N)` -/

variable {V' : Type*} [AddCommGroup V'] [Module ℂ V']

/-- Coefficientwise application of a linear map. -/
def mapT (ψ : V →ₗ[ℂ] V') : TV V →ₗ[ℂ] TV V' where
  toFun u := mkT (fun n => ψ (cf u n)) ((bddBelow_support u).mono (fun n hn => by
    simp only [Function.mem_support, ne_eq] at hn ⊢
    intro h; apply hn; rw [h, map_zero]))
  map_add' u v := by ext n; simp
  map_smul' c u := by ext n; simp

@[simp] theorem cf_mapT (ψ : V →ₗ[ℂ] V') (u : TV V) (n : ℤ) : cf (mapT ψ u) n = ψ (cf u n) :=
  rfl

theorem aeval_intertwine {N : Module.End ℂ V} {N' : Module.End ℂ V'} {ψ : V →ₗ[ℂ] V'}
    (h : ∀ v, ψ (N v) = N' (ψ v)) (q : ℂ[X]) (v : V) : ψ (aeval N q v) = aeval N' q (ψ v) := by
  induction q using Polynomial.induction_on generalizing v with
  | C c => simp [Module.algebraMap_end_apply]
  | add p q hp hq => simp [hp, hq]
  | monomial n c ih =>
    have e1 : aeval N (C c * X ^ (n + 1)) = aeval N (C c * X ^ n) * N := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    have e2 : aeval N' (C c * X ^ (n + 1)) = aeval N' (C c * X ^ n) * N' := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    rw [e1, e2, Module.End.mul_apply, Module.End.mul_apply, ih, h]

theorem act_mapT {N : Module.End ℂ V} {N' : Module.End ℂ V'} {ψ : V →ₗ[ℂ] V'}
    (h : ∀ v, ψ (N v) = N' (ψ v)) (L : Rt) (u : TV V) :
    act N' L (mapT ψ u) = mapT ψ (act N L u) := by
  obtain ⟨s₀, hL⟩ := exists_lowerBd L
  obtain ⟨a, ha⟩ := bddBelow_support u
  have hu : Ge a u := fun n hn => by
    show cf u n = 0
    by_contra h'; exact absurd (ha h') (by omega)
  have hu' : Ge a (mapT ψ u) := fun n hn => by rw [cf_mapT, hu n hn, map_zero]
  ext p
  rw [cf_act N' L _ a s₀ hu' hL, cf_mapT, cf_act N L u a s₀ hu hL, map_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [cf_mapT, aeval_intertwine h]

end DC1.Indicial
