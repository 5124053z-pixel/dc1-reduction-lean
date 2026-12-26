import DC1.Found.Basic

/-!
# Multiplicativity of `v_{ρ,σ}` on `ℂ(t)[∂]`

Write `coeffs (L M) = coeffs L * coeffs M + E` (commutative product of the coefficient
polynomials plus the derivation corrections). Every term of `E` has weight at most
`v L + v M - (ρ + σ)`; the coefficient of `∂^(n_L + n_M)` in `coeffs L * coeffs M`
(`n_L` the largest index of top weight) has weight exactly `v L + v M`.
-/

noncomputable section

namespace DC1.Found

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open scoped nonZeroDivisors

/-! ## `intDeg` -/

theorem toRat_ne_zero {f : Kt} (hf : f ≠ 0) : toRat f ≠ 0 := by
  intro h; exact hf (toRat.injective (by rw [h, map_zero]))

theorem intDeg_mul {f g : Kt} (hf : f ≠ 0) (hg : g ≠ 0) :
    intDeg (f * g) = intDeg f + intDeg g := by
  unfold intDeg; rw [map_mul]; exact RatFunc.intDegree_mul (toRat_ne_zero hf) (toRat_ne_zero hg)

theorem intDeg_neg' (f : Kt) : intDeg (-f) = intDeg f := by
  unfold intDeg; rw [map_neg]; exact RatFunc.intDegree_neg _

theorem intDeg_add_le' {f g : Kt} (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    intDeg (f + g) ≤ max (intDeg f) (intDeg g) := by
  unfold intDeg
  rw [map_add]
  refine RatFunc.intDegree_add_le (toRat_ne_zero hg) ?_
  rw [← map_add]; exact toRat_ne_zero hfg

theorem intDeg_add_of_lt {f g : Kt} (hf : f ≠ 0) (h : intDeg g < intDeg f) :
    f + g ≠ 0 ∧ intDeg (f + g) = intDeg f := by
  have hfg : f + g ≠ 0 := by
    intro h0
    have : g = -f := eq_neg_of_add_eq_zero_right h0
    rw [this, intDeg_neg'] at h; exact lt_irrefl _ h
  refine ⟨hfg, le_antisymm ?_ ?_⟩
  · by_cases hg : g = 0
    · rw [hg, add_zero]
    · exact (intDeg_add_le' hg hfg).trans (max_le le_rfl h.le)
  · by_cases hg : g = 0
    · rw [hg, add_zero]
    · have e : f = (f + g) + -g := by ring
      have h2 := intDeg_add_le' (neg_ne_zero.mpr hg) (by rw [← e]; exact hf)
      rw [← e, intDeg_neg'] at h2
      rcases le_max_iff.mp h2 with h3 | h3
      · exact h3
      · exact absurd h3 (not_le.mpr h)

theorem intDeg_frac {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    intDeg (algebraMap ℂ[X] Kt p / algebraMap ℂ[X] Kt q) = (p.natDegree : ℤ) - q.natDegree := by
  unfold intDeg
  rw [map_div₀, AlgEquiv.commutes, AlgEquiv.commutes, div_eq_mul_inv,
    RatFunc.intDegree_mul, RatFunc.intDegree_inv, RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial]
  · ring
  · exact (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hp
  · exact inv_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hq)

theorem intDeg_oreD_le {f : Kt} (hf : oreD f ≠ 0) : intDeg (oreD f) ≤ intDeg f - 1 := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb' := algebraMap_ne_zero hb0
  set f := algebraMap ℂ[X] Kt a / algebraMap ℂ[X] Kt b
  have hfb : f * algebraMap ℂ[X] Kt b = algebraMap ℂ[X] Kt a := div_mul_cancel₀ _ hb'
  have hD := congrArg oreD hfb
  rw [OreDivisionDerivation.leibniz, oreD_algebraMap_poly, oreD_algebraMap_poly] at hD
  have hDf : oreD f = algebraMap ℂ[X] Kt (derivative a * b - a * derivative b) /
      algebraMap ℂ[X] Kt (b ^ 2) := by
    rw [eq_div_iff (algebraMap_ne_zero (pow_ne_zero 2 hb0)), map_sub, map_mul, map_mul, map_pow,
      ← hD, ← hfb]
    ring
  have ha : a ≠ 0 := by
    rintro rfl
    apply hf
    simp [f]
  have hn : derivative a * b - a * derivative b ≠ 0 := by
    intro h0; apply hf; rw [hDf, h0, map_zero, zero_div]
  have hf0 : f ≠ 0 := div_ne_zero (algebraMap_ne_zero ha) hb'
  rw [hDf, intDeg_frac hn (pow_ne_zero 2 hb0), intDeg_frac ha hb0, natDegree_pow]
  have h1 : (derivative a * b - a * derivative b).natDegree ≤ a.natDegree + b.natDegree - 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · by_cases ha0 : a.natDegree = 0
      · rw [derivative_of_natDegree_zero ha0, zero_mul, natDegree_zero]; exact Nat.zero_le _
      · refine natDegree_mul_le.trans ?_
        have := natDegree_derivative_le a
        omega
    · by_cases hb0 : b.natDegree = 0
      · rw [derivative_of_natDegree_zero hb0, mul_zero, natDegree_zero]; exact Nat.zero_le _
      · refine natDegree_mul_le.trans ?_
        have := natDegree_derivative_le b
        omega
  have h2 : 1 ≤ a.natDegree + b.natDegree := by
    by_contra h3
    have ha0 : a.natDegree = 0 := by omega
    have hb0' : b.natDegree = 0 := by omega
    apply hn
    rw [derivative_of_natDegree_zero ha0, derivative_of_natDegree_zero hb0']
    ring
  omega

/-! ## The weight predicate -/

variable (ρ σ : ℕ)

/-- `f` at index `N` has weight at most `c` (or vanishes). -/
def Le (c : ℤ) (N : ℕ) (f : Kt) : Prop := f = 0 ∨ (ρ : ℤ) * intDeg f + σ * N ≤ c

variable {ρ σ}

theorem le_zero (c : ℤ) (N : ℕ) : Le ρ σ c N 0 := Or.inl rfl

theorem le_mono {c c' : ℤ} {N : ℕ} {f : Kt} (h : Le ρ σ c N f) (hc : c ≤ c') : Le ρ σ c' N f :=
  h.imp id fun h => h.trans hc

theorem le_add {c : ℤ} {N : ℕ} {f g : Kt} (hf : Le ρ σ c N f) (hg : Le ρ σ c N g) :
    Le ρ σ c N (f + g) := by
  rcases hf with rfl | hf
  · rwa [zero_add]
  rcases hg with rfl | hg
  · rw [add_zero]; exact Or.inr hf
  by_cases hfg : f + g = 0
  · exact Or.inl hfg
  by_cases hg0 : g = 0
  · rw [hg0, add_zero]; exact Or.inr hf
  right
  have hd := intDeg_add_le' hg0 hfg
  have hρ : (0 : ℤ) ≤ ρ := Int.natCast_nonneg ρ
  rcases le_total (intDeg f) (intDeg g) with h | h
  · rw [max_eq_right h] at hd
    have := mul_le_mul_of_nonneg_left hd hρ
    linarith
  · rw [max_eq_left h] at hd
    have := mul_le_mul_of_nonneg_left hd hρ
    linarith

theorem le_sum {ι : Type*} (s : Finset ι) {c : ℤ} {N : ℕ} (g : ι → Kt)
    (h : ∀ i ∈ s, Le ρ σ c N (g i)) : Le ρ σ c N (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact le_zero c N
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem le_nsmul {c : ℤ} {N : ℕ} {f : Kt} (h : Le ρ σ c N f) (n : ℕ) : Le ρ σ c N (n • f) := by
  induction n with
  | zero => rw [zero_smul]; exact le_zero c N
  | succ n ih => rw [succ_nsmul]; exact le_add ih h

theorem le_mul {a b : ℤ} {i k : ℕ} {f g : Kt} (hf : Le ρ σ a i f) (hg : Le ρ σ b k g) :
    Le ρ σ (a + b) (i + k) (f * g) := by
  rcases hf with rfl | hf
  · rw [zero_mul]; exact le_zero _ _
  rcases hg with rfl | hg
  · rw [mul_zero]; exact le_zero _ _
  by_cases hf0 : f = 0
  · rw [hf0, zero_mul]; exact le_zero _ _
  by_cases hg0 : g = 0
  · rw [hg0, mul_zero]; exact le_zero _ _
  right
  rw [intDeg_mul hf0 hg0]
  push_cast
  linarith

theorem le_oreD {c : ℤ} {N : ℕ} {f : Kt} (h : Le ρ σ c N f) : Le ρ σ (c - ρ) N (oreD f) := by
  by_cases h0 : oreD f = 0
  · exact Or.inl h0
  rcases h with rfl | h
  · exact absurd (OreDivisionDerivation.map_zero oreD) h0
  right
  have h1 := intDeg_oreD_le h0
  have hρ : (0 : ℤ) ≤ ρ := Int.natCast_nonneg ρ
  have := mul_le_mul_of_nonneg_left h1 hρ
  linarith

theorem le_iterate {c : ℤ} {N : ℕ} {f : Kt} (h : Le ρ σ c N f) (i : ℕ) :
    Le ρ σ (c - i * ρ) N ((oreD : Kt → Kt)^[i] f) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := le_oreD ih
    refine le_mono this (le_of_eq ?_)
    push_cast; ring

theorem le_index {c : ℤ} {N : ℕ} {f : Kt} (h : Le ρ σ c N f) {d : ℕ} (hd : d ≤ N) :
    Le ρ σ (c - σ * d) (N - d) f := by
  refine h.imp id fun h => ?_
  rw [Nat.cast_sub hd]
  linarith

/-- Every coefficient of `P` satisfies the bound. -/
def Bnd (c : ℤ) (P : Kt[X]) : Prop := ∀ N, Le ρ σ c N (P.coeff N)

theorem bnd_add {c : ℤ} {P Q : Kt[X]} (hP : Bnd (ρ := ρ) (σ := σ) c P)
    (hQ : Bnd (ρ := ρ) (σ := σ) c Q) : Bnd (ρ := ρ) (σ := σ) c (P + Q) := fun N => by
  rw [coeff_add]; exact le_add (hP N) (hQ N)

theorem bnd_sum {ι : Type*} (s : Finset ι) {c : ℤ} (g : ι → Kt[X])
    (h : ∀ i ∈ s, Bnd (ρ := ρ) (σ := σ) c (g i)) : Bnd (ρ := ρ) (σ := σ) c (∑ i ∈ s, g i) :=
  fun N => by
    rw [finsetSum_coeff]; exact le_sum s _ fun i hi => h i hi N

theorem bnd_nsmul {c : ℤ} {P : Kt[X]} (h : Bnd (ρ := ρ) (σ := σ) c P) (n : ℕ) :
    Bnd (ρ := ρ) (σ := σ) c (n • P) := by
  induction n with
  | zero => intro N; rw [zero_smul, coeff_zero]; exact le_zero _ _
  | succ n ih => rw [succ_nsmul]; exact bnd_add ih h

theorem bnd_monomial {c : ℤ} {N : ℕ} {f : Kt} (h : Le ρ σ c N f) :
    Bnd (ρ := ρ) (σ := σ) c (monomial N f) := fun M => by
  rw [coeff_monomial]
  split_ifs with hNM
  · subst hNM; exact h
  · exact le_zero _ _

theorem bnd_mono {c c' : ℤ} {P : Kt[X]} (h : Bnd (ρ := ρ) (σ := σ) c P) (hc : c ≤ c') :
    Bnd (ρ := ρ) (σ := σ) c' P := fun N => le_mono (h N) hc

/-! ## The product formula -/

theorem coeffs_normalForm' (p : Kt[X]) : coeffs (normalForm oreD p) = p :=
  (normalFormAddEquiv oreD).symm_apply_apply p

theorem normalForm_coeffs (L : Rt) : normalForm oreD (coeffs L) = L :=
  (normalFormAddEquiv oreD).apply_symm_apply L

/-- The ambient `ℂ(t)[∂]` itself. -/
def selfAmbient : OreDivision.OreAmbient Kt Rt oreD :=
  ⟨normalCoefficient oreD, normalVariable oreD, normalVariable_mul_coefficient oreD⟩

theorem dR_pow_mul (g : Kt) (j : ℕ) :
    dR ^ j * normalCoefficient oreD g = ∑ i ∈ Finset.range (j + 1),
      j.choose i • (normalCoefficient oreD ((oreD : Kt → Kt)^[i] g) * dR ^ (j - i)) := by
  have h := OreDivision.OreAmbient.pow_mul oreD selfAmbient g j
  rw [OreDivision.OreAmbient.expansion, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  exact h

theorem normalForm_sum {ι : Type*} (s : Finset ι) (g : ι → Kt[X]) :
    normalForm oreD (∑ i ∈ s, g i) = ∑ i ∈ s, normalForm oreD (g i) :=
  map_sum (normalFormAddHom oreD) g s

theorem normalForm_nsmul (n : ℕ) (p : Kt[X]) : normalForm oreD (n • p) = n • normalForm oreD p :=
  map_nsmul (normalFormAddHom oreD) n p

/-- Product of two monomials. -/
def monoProd (j k : ℕ) (f g : Kt) : Kt[X] :=
  ∑ i ∈ Finset.range (j + 1), j.choose i • monomial (j - i + k) (f * (oreD : Kt → Kt)^[i] g)

theorem normalForm_mono_mul (j k : ℕ) (f g : Kt) :
    normalForm oreD (monomial j f) * normalForm oreD (monomial k g) =
      normalForm oreD (monoProd j k f g) := by
  rw [monoProd, normalForm_sum]
  simp only [normalForm_nsmul, normalForm_monomial]
  rw [mul_assoc, ← mul_assoc (normalVariable oreD ^ j)]
  change normalCoefficient oreD f * (dR ^ j * normalCoefficient oreD g * dR ^ k) = _
  rw [dR_pow_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [smul_mul_assoc, mul_smul_comm, map_mul, pow_add]
  simp only [dR, mul_assoc]

theorem monoProd_eq (j k : ℕ) (f g : Kt) :
    monoProd j k f g = monomial (j + k) (f * g) + ∑ i ∈ Finset.range j,
      j.choose (i + 1) • monomial (j - (i + 1) + k) (f * (oreD : Kt → Kt)^[i + 1] g) := by
  rw [monoProd, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_smul, Nat.sub_zero, Function.iterate_zero, id_eq]
  exact add_comm _ _

theorem coeffs_mul (L M : Rt) :
    coeffs (L * M) = ∑ j ∈ (coeffs L).support, ∑ k ∈ (coeffs M).support,
      monoProd j k ((coeffs L).coeff j) ((coeffs M).coeff k) := by
  have hsum : ∀ K : Rt, K = ∑ j ∈ (coeffs K).support,
      normalForm oreD (monomial j ((coeffs K).coeff j)) := fun K => by
    rw [← normalForm_sum, ← (coeffs K).as_sum_support, normalForm_coeffs]
  calc coeffs (L * M) = coeffs ((∑ j ∈ (coeffs L).support,
        normalForm oreD (monomial j ((coeffs L).coeff j))) * ∑ k ∈ (coeffs M).support,
        normalForm oreD (monomial k ((coeffs M).coeff k))) := congrArg coeffs
          (congrArg₂ (· * ·) (hsum L) (hsum M))
    _ = _ := by
      rw [Finset.sum_mul_sum]
      simp only [normalForm_mono_mul]
      simp only [← normalForm_sum]
      exact coeffs_normalForm' _

/-! ## `vR` -/

theorem coeffs_ne_zero' {L : Rt} (hL : L ≠ 0) : coeffs L ≠ 0 := by
  intro h; apply hL
  rw [← normalForm_coeffs L, h, normalForm_zero]

theorem vR_eq_of {L : Rt} {c : ℤ}
    (hle : ∀ j ∈ (coeffs L).support, (ρ : ℤ) * intDeg ((coeffs L).coeff j) + σ * j ≤ c)
    (hex : ∃ j ∈ (coeffs L).support, (ρ : ℤ) * intDeg ((coeffs L).coeff j) + σ * j = c) :
    vR ρ σ L = c := by
  unfold vR
  have : ((coeffs L).support.sup fun j =>
      (((ρ : ℤ) * intDeg ((coeffs L).coeff j) + (σ : ℤ) * j : ℤ) : WithBot ℤ)) = (c : WithBot ℤ) := by
    apply le_antisymm
    · exact Finset.sup_le fun j hj => WithBot.coe_le_coe.mpr (hle j hj)
    · obtain ⟨j, hj, he⟩ := hex
      rw [← he]
      exact Finset.le_sup (f := fun j =>
        (((ρ : ℤ) * intDeg ((coeffs L).coeff j) + (σ : ℤ) * j : ℤ) : WithBot ℤ)) hj
  rw [this]; rfl

theorem le_vR' {L : Rt} {j : ℕ} (hj : j ∈ (coeffs L).support) :
    (ρ : ℤ) * intDeg ((coeffs L).coeff j) + σ * j ≤ vR ρ σ L := by
  unfold vR
  have h := Finset.le_sup (f := fun j =>
    (((ρ : ℤ) * intDeg ((coeffs L).coeff j) + (σ : ℤ) * j : ℤ) : WithBot ℤ)) hj
  revert h
  generalize ((coeffs L).support.sup fun j =>
    (((ρ : ℤ) * intDeg ((coeffs L).coeff j) + (σ : ℤ) * j : ℤ) : WithBot ℤ)) = s
  intro h
  cases s with
  | bot => exact absurd h (WithBot.not_coe_le_bot _)
  | coe b => exact WithBot.coe_le_coe.mp h

theorem bnd_vR (L : Rt) : Bnd (ρ := ρ) (σ := σ) (vR ρ σ L) (coeffs L) := fun N => by
  by_cases h : (coeffs L).coeff N = 0
  · exact Or.inl h
  · exact Or.inr (le_vR' (mem_support_iff.mpr h))

theorem exists_top {L : Rt} (hL : L ≠ 0) : ∃ n ∈ (coeffs L).support,
    (ρ : ℤ) * intDeg ((coeffs L).coeff n) + σ * n = vR ρ σ L ∧
    ∀ j, n < j → Le ρ σ (vR ρ σ L - 1) j ((coeffs L).coeff j) := by
  classical
  have hne : (coeffs L).support.Nonempty := support_nonempty.mpr (coeffs_ne_zero' hL)
  obtain ⟨j0, hj0, he⟩ := Finset.exists_mem_eq_sup (coeffs L).support hne (fun j =>
    (((ρ : ℤ) * intDeg ((coeffs L).coeff j) + (σ : ℤ) * j : ℤ) : WithBot ℤ))
  have hv : (ρ : ℤ) * intDeg ((coeffs L).coeff j0) + σ * j0 = vR ρ σ L := by
    unfold vR; rw [he]; rfl
  set S := (coeffs L).support.filter fun j =>
    (ρ : ℤ) * intDeg ((coeffs L).coeff j) + σ * j = vR ρ σ L
  have hS : S.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨hj0, hv⟩⟩
  have hm := Finset.max'_mem S hS
  rw [Finset.mem_filter] at hm
  refine ⟨S.max' hS, hm.1, hm.2, fun j hj => ?_⟩
  by_cases h0 : (coeffs L).coeff j = 0
  · exact Or.inl h0
  right
  have hjs : j ∈ (coeffs L).support := mem_support_iff.mpr h0
  have h1 := le_vR' (ρ := ρ) (σ := σ) hjs
  have h2 : (ρ : ℤ) * intDeg ((coeffs L).coeff j) + σ * j ≠ vR ρ σ L := by
    intro h3
    have := Finset.le_max' S j (Finset.mem_filter.mpr ⟨hjs, h3⟩)
    omega
  omega

theorem top_add {c : ℤ} {N : ℕ} {x y : Kt} (hx : x ≠ 0) (hxc : (ρ : ℤ) * intDeg x + σ * N = c)
    (hy : Le ρ σ (c - 1) N y) : x + y ≠ 0 ∧ (ρ : ℤ) * intDeg (x + y) + σ * N = c := by
  rcases hy with rfl | hy
  · rw [add_zero]; exact ⟨hx, hxc⟩
  have hρ : (ρ : ℤ) * intDeg y < ρ * intDeg x := by linarith
  have hlt : intDeg y < intDeg x := lt_of_mul_lt_mul_left hρ (Int.natCast_nonneg ρ)
  obtain ⟨h1, h2⟩ := intDeg_add_of_lt hx hlt
  exact ⟨h1, by rw [h2]; exact hxc⟩

theorem vR_one : vR ρ σ (1 : Rt) = 0 := by
  have h1 : coeffs (1 : Rt) = C 1 := by
    rw [← normalForm_one oreD, coeffs_normalForm', map_one]
  apply vR_eq_of
  · intro j hj
    rw [h1] at hj ⊢
    rw [support_C one_ne_zero, Finset.mem_singleton] at hj
    subst hj
    simp [intDeg, RatFunc.intDegree_one]
  · refine ⟨0, by rw [h1]; simp, ?_⟩
    rw [h1]; simp [intDeg, RatFunc.intDegree_one]

theorem _root_.DC1.vR_mul' (ρ σ : ℕ) (L M : Rt) (hL : L ≠ 0) (hM : M ≠ 0) :
    vR ρ σ (L * M) = vR ρ σ L + vR ρ σ M := by
  classical
  have hLM := Rt_mul_ne_zero hL hM
  by_cases h00 : ρ = 0 ∧ σ = 0
  · obtain ⟨rfl, rfl⟩ := h00
    have hz : ∀ K : Rt, K ≠ 0 → vR 0 0 K = 0 := fun K hK => vR_eq_of (fun j _ => by simp)
      (by
        obtain ⟨j, hj⟩ := support_nonempty.mpr (coeffs_ne_zero' hK)
        exact ⟨j, hj, by simp⟩)
    rw [hz _ hLM, hz _ hL, hz _ hM]; rfl
  have hρσ : (1 : ℤ) ≤ ρ + σ := by omega
  obtain ⟨nL, hnL, hnLa, hnL'⟩ := exists_top (ρ := ρ) (σ := σ) hL
  obtain ⟨nM, hnM, hnMb, hnM'⟩ := exists_top (ρ := ρ) (σ := σ) hM
  set P := coeffs L
  set Q := coeffs M
  set a := vR ρ σ L
  set b := vR ρ σ M
  have hPa : Bnd (ρ := ρ) (σ := σ) a P := bnd_vR L
  have hQb : Bnd (ρ := ρ) (σ := σ) b Q := bnd_vR M
  -- the decomposition
  set E : Kt[X] := ∑ j ∈ P.support, ∑ k ∈ Q.support, ∑ i ∈ Finset.range j,
      j.choose (i + 1) • monomial (j - (i + 1) + k) (P.coeff j * (oreD : Kt → Kt)^[i + 1] (Q.coeff k))
  have hdec : coeffs (L * M) = P * Q + E := by
    rw [coeffs_mul]
    simp only [monoProd_eq, Finset.sum_add_distrib]
    congr 1
    conv_rhs => rw [P.as_sum_support, Q.as_sum_support, Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
    rfl
  have hE : Bnd (ρ := ρ) (σ := σ) (a + b - (ρ + σ)) E := by
    refine bnd_sum _ _ fun j _ => bnd_sum _ _ fun k _ => bnd_sum _ _ fun i hi => ?_
    refine bnd_nsmul (bnd_monomial ?_) _
    have hij : i + 1 ≤ j := Finset.mem_range.mp hi
    have h1 := le_index (hPa j) hij
    have h2 := le_iterate (hQb k) (i + 1)
    refine le_mono (le_mul h1 h2) ?_
    push_cast
    nlinarith [Int.natCast_nonneg (ρ + σ), Int.natCast_nonneg i]
  have hPQ : Bnd (ρ := ρ) (σ := σ) (a + b) (P * Q) := by
    rw [P.as_sum_support, Q.as_sum_support, Finset.sum_mul_sum]
    refine bnd_sum _ _ fun j _ => bnd_sum _ _ fun k _ => ?_
    rw [monomial_mul_monomial]
    exact bnd_monomial (le_mul (hPa j) (hQb k))
  have hP0 : P.coeff nL ≠ 0 := mem_support_iff.mp hnL
  have hQ0 : Q.coeff nM ≠ 0 := mem_support_iff.mp hnM
  set N := nL + nM
  -- the top coefficient
  have hrest : Le ρ σ (a + b - 1) N (((Finset.HasAntidiagonal.antidiagonal N).erase (nL, nM)).sum
      fun x => P.coeff x.1 * Q.coeff x.2) := by
    refine le_sum _ _ fun x hx => ?_
    obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [← hx]
    rcases lt_trichotomy x.1 nL with h | h | h
    · have h2 : nM < x.2 := by omega
      exact le_mono (le_mul (hPa x.1) (hnM' x.2 h2)) (by linarith)
    · exfalso; apply hne; ext <;> simp <;> omega
    · exact le_mono (le_mul (hnL' x.1 h) (hQb x.2)) (by linarith)
  have hcoef : (coeffs (L * M)).coeff N = P.coeff nL * Q.coeff nM +
      ((((Finset.HasAntidiagonal.antidiagonal N).erase (nL, nM)).sum fun x => P.coeff x.1 * Q.coeff x.2) +
        E.coeff N) := by
    have hmem : (nL, nM) ∈ Finset.HasAntidiagonal.antidiagonal N :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    rw [hdec, coeff_add, coeff_mul, ← Finset.add_sum_erase _ _ hmem,
      add_assoc]
  have hx : (ρ : ℤ) * intDeg (P.coeff nL * Q.coeff nM) + σ * N = a + b := by
    have hN : (N : ℤ) = nL + nM := by simp [N]
    rw [intDeg_mul hP0 hQ0, hN]; linarith
  obtain ⟨htop0, htop⟩ := top_add (mul_ne_zero hP0 hQ0) hx
    (le_add hrest (le_mono (hE N) (by linarith)))
  rw [← hcoef] at htop0 htop
  apply vR_eq_of
  · intro j hj
    have h := bnd_add hPQ (bnd_mono hE (by linarith)) j
    rw [← hdec] at h
    rcases h with h | h
    · exact absurd h (mem_support_iff.mp hj)
    · exact h
  · exact ⟨N, mem_support_iff.mpr htop0, htop⟩

end DC1.Found
