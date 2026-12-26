import DC1.Reduction.Basic

/-!
# Top coefficients of products in `ℂ(t)[∂]`

`ordR_mul`, `lead_mul` (the symbol for `v_{0,1}` is multiplicative), and the coefficient of
`∂^{n+m-1}` of a commutator (used by Lemma `lem:propor`).
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial

theorem coeffs_ne_zero {L : Rt} (h : L ≠ 0) : coeffs L ≠ 0 := by
  intro e; apply h
  rw [← normalForm_coeffs L, e, normalForm_zero]

theorem lead_ne_zero {L : Rt} (h : L ≠ 0) : lead L ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.2 (coeffs_ne_zero h)

theorem mulR_ne_zero {L M : Rt} (hL : L ≠ 0) (hM : M ≠ 0) : L * M ≠ 0 := by
  intro e
  have := congrArg ιR e
  rw [map_mul, map_zero] at this
  rcases mul_eq_zero.1 this with h | h
  · exact ιR_ne_zero hL h
  · exact ιR_ne_zero hM h

theorem coeffs_mul (L M : Rt) : coeffs (L * M) = OreDivision.rightMul oreD (coeffs L) (coeffs M) := by
  conv_lhs => rw [← normalForm_coeffs L, ← normalForm_coeffs M, ← normalForm_mul]
  exact coeffs_normalForm _

theorem rightMul_coeff_top' (d q : Kt[X]) (hd : d ≠ 0) (hq : q ≠ 0) :
    (OreDivision.rightMul oreD d q).coeff (d.natDegree + q.natDegree) =
      d.leadingCoeff * q.leadingCoeff := by
  rw [OreDivision.rightMul, Polynomial.coeff_sum, Polynomial.sum_def]
  have hqtop : q.natDegree ∈ q.support := Polynomial.natDegree_mem_support_of_nonzero hq
  rw [Finset.sum_eq_single q.natDegree (by
    intro j hj hne
    have hj_le : j ≤ q.natDegree := Polynomial.le_natDegree_of_mem_supp j hj
    have hj_lt : j < q.natDegree := lt_of_le_of_ne hj_le hne
    have hdeg := OreDivision.rightMulMonomial_degree_le oreD d (q.coeff j) j
    have hlt : (d.natDegree + j : WithBot ℕ) < (d.natDegree + q.natDegree : WithBot ℕ) := by
      exact_mod_cast Nat.add_lt_add_left hj_lt d.natDegree
    exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hdeg hlt)) (by simp [hqtop])]
  rw [OreDivision.rightMulMonomial_coeff_top oreD d hd (q.coeff q.natDegree) q.natDegree]
  rfl

theorem ordR_mul {L M : Rt} (hL : L ≠ 0) (hM : M ≠ 0) : ordR (L * M) = ordR L + ordR M := by
  rw [ordR, ordR, ordR, coeffs_mul]
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · exact Polynomial.natDegree_le_iff_degree_le.2 (OreDivision.rightMul_degree_le oreD _ _)
  · rw [rightMul_coeff_top' _ _ (coeffs_ne_zero hL) (coeffs_ne_zero hM)]
    exact mul_ne_zero (lead_ne_zero hL) (lead_ne_zero hM)

theorem lead_mul {L M : Rt} (hL : L ≠ 0) (hM : M ≠ 0) : lead (L * M) = lead L * lead M := by
  have h := ordR_mul hL hM
  rw [lead, Polynomial.leadingCoeff, show (coeffs (L * M)).natDegree = ordR (L * M) from rfl, h,
    ordR, ordR, coeffs_mul, rightMul_coeff_top' _ _ (coeffs_ne_zero hL) (coeffs_ne_zero hM)]
  rfl

theorem lead_ncR {h : Kt} (hh : h ≠ 0) : lead (ncR h) = h := by
  rw [lead, coeffs_ncR, Polynomial.leadingCoeff_C]

theorem ordR_ncR (h : Kt) : ordR (ncR h) = 0 := by
  rw [ordR, coeffs_ncR, Polynomial.natDegree_C]

theorem inner_eq (p : Kt[X]) (b : Kt) (i j t : ℕ) :
    (∑ k ∈ Finset.range (i + 1), if i - k + j = t then
        p.coeff i * (Nat.choose i k • ((⇑oreD)^[k]) b) else 0) =
      if j ≤ t ∧ t ≤ i + j then
        p.coeff i * (Nat.choose i (i + j - t) • ((⇑oreD)^[i + j - t]) b) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (i + j - t)]
    · rw [if_pos (by omega)]
    · intro k hk' hk; simp at hk'; rw [if_neg (by omega)]
    · intro hk; simp at hk; omega
  · apply Finset.sum_eq_zero; intro k hk; simp at hk; rw [if_neg (by omega)]

theorem rmm_coeff (p : Kt[X]) (b : Kt) (j t : ℕ) :
    (OreDivision.rightMulMonomial oreD p b j).coeff t =
      ∑ i ∈ p.support, if j ≤ t ∧ t ≤ i + j then
        p.coeff i * (Nat.choose i (i + j - t) • ((⇑oreD)^[i + j - t]) b) else 0 := by
  rw [OreDivision.rightMulMonomial_coeff]
  exact Finset.sum_congr rfl (fun i _ => inner_eq p b i j t)

theorem rmm_coeff_range (p : Kt[X]) (n : ℕ) (hp : p.natDegree ≤ n) (b : Kt) (j t : ℕ) :
    (OreDivision.rightMulMonomial oreD p b j).coeff t =
      ∑ i ∈ Finset.range (n + 1), if j ≤ t ∧ t ≤ i + j then
        p.coeff i * (Nat.choose i (i + j - t) • ((⇑oreD)^[i + j - t]) b) else 0 := by
  rw [rmm_coeff]
  apply Finset.sum_subset
  · intro i hi
    have := Polynomial.le_natDegree_of_mem_supp i hi
    simp only [Finset.mem_range]; omega
  · intro i _ hi
    rw [Polynomial.notMem_support_iff.1 hi]; simp

theorem rmm_coeff_top (p : Kt[X]) (n : ℕ) (hp : p.natDegree ≤ n) (b : Kt) (j : ℕ) :
    (OreDivision.rightMulMonomial oreD p b j).coeff (n + j) = p.coeff n * b := by
  rw [rmm_coeff_range p n hp, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
    if_pos (by omega)]
  · simp
  · intro i hi; simp only [Finset.mem_range] at hi; rw [if_neg (by omega)]

theorem rmm_coeff_sub (p : Kt[X]) (n : ℕ) (hp : p.natDegree ≤ n) (b : Kt) (j : ℕ)
    (h : 1 ≤ n + j) :
    (OreDivision.rightMulMonomial oreD p b j).coeff (n + j - 1) =
      (if 1 ≤ n then p.coeff (n - 1) * b else 0) + p.coeff n * (n • oreD b) := by
  rw [rmm_coeff_range p n hp]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    rw [if_neg (by omega)]; simp
  · obtain ⟨n₁, rfl⟩ : ∃ n₁, n = n₁ + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
      if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    · simp only [show n₁ + j - (n₁ + 1 + j - 1) = 0 by omega,
        show n₁ + 1 + j - (n₁ + 1 + j - 1) = 1 by omega, Nat.add_sub_cancel, Nat.choose_zero_right,
        Nat.choose_one_right, Function.iterate_zero, id, Function.iterate_one, one_smul]
    · intro i hi; simp only [Finset.mem_range] at hi; rw [if_neg (by omega)]

theorem rightMul_coeff_sub (d q : Kt[X]) (n m : ℕ) (hd : d.natDegree ≤ n) (hq : q.natDegree ≤ m)
    (h : 1 ≤ n + m) :
    (OreDivision.rightMul oreD d q).coeff (n + m - 1) =
      (if 1 ≤ n then d.coeff (n - 1) * q.coeff m else 0) + d.coeff n * (n • oreD (q.coeff m)) +
        (if 1 ≤ m then d.coeff n * q.coeff (m - 1) else 0) := by
  rw [OreDivision.rightMul, Polynomial.coeff_sum, Polynomial.sum_def]
  have hsub : ∑ j ∈ q.support, (OreDivision.rightMulMonomial oreD d (q.coeff j) j).coeff (n + m - 1)
      = ∑ j ∈ Finset.range (m + 1),
          (OreDivision.rightMulMonomial oreD d (q.coeff j) j).coeff (n + m - 1) := by
    apply Finset.sum_subset
    · intro i hi
      have := Polynomial.le_natDegree_of_mem_supp i hi
      simp only [Finset.mem_range]; omega
    · intro i _ hi
      rw [Polynomial.notMem_support_iff.1 hi, OreDivision.rightMulMonomial_zero_right,
        Polynomial.coeff_zero]
  rw [hsub, Finset.sum_range_succ, rmm_coeff_sub d n hd _ m h]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨m₁, rfl⟩ : ∃ m₁, m = m₁ + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
      show n + (m₁ + 1) - 1 = n + m₁ by omega, rmm_coeff_top d n hd,
      if_pos (show 1 ≤ m₁ + 1 by omega), Nat.add_sub_cancel]
    · ring
    · intro j hj
      simp only [Finset.mem_range] at hj
      apply Polynomial.coeff_eq_zero_of_degree_lt
      refine lt_of_le_of_lt (OreDivision.rightMulMonomial_degree_le oreD d _ j) ?_
      have : d.natDegree + j < n + (m₁ + 1) - 1 := by omega
      exact_mod_cast this

/-- The coefficient of `∂^{n+m-1}` of `[T,V]`: `n ℓ_n m_m' - m m_m ℓ_n'`. -/
theorem coeff_commutator_top (T V : Rt) (hT : T ≠ 0) (hV : V ≠ 0) (h : 1 ≤ ordR T + ordR V) :
    (coeffs (T * V - V * T)).coeff (ordR T + ordR V - 1) =
      (ordR T : Kt) * lead T * oreD (lead V) - (ordR V : Kt) * lead V * oreD (lead T) := by
  have hsub : coeffs (T * V - V * T) = coeffs (T * V) - coeffs (V * T) := map_sub _ _ _
  rw [hsub, Polynomial.coeff_sub, coeffs_mul, coeffs_mul,
    rightMul_coeff_sub (coeffs T) (coeffs V) (ordR T) (ordR V) le_rfl le_rfl h,
    add_comm (ordR T) (ordR V),
    rightMul_coeff_sub (coeffs V) (coeffs T) (ordR V) (ordR T) le_rfl le_rfl (by omega)]
  simp only [lead, Polynomial.leadingCoeff, nsmul_eq_mul]
  change _ = (ordR T : Kt) * (coeffs T).coeff (ordR T) * oreD ((coeffs V).coeff (ordR V)) -
    (ordR V : Kt) * (coeffs V).coeff (ordR V) * oreD ((coeffs T).coeff (ordR T))
  split_ifs <;> ring

theorem dKt_algMap (p : ℂ[X]) : dKt (algebraMap ℂ[X] Kt p) = algebraMap ℂ[X] Kt (derivative p) := by
  rw [dKt, Der.extDer_algebraMap]; rfl

theorem derivative_eq_zero_of_dvd {p : ℂ[X]} (h : p ∣ derivative p) : derivative p = 0 := by
  by_cases hd : p.natDegree = 0
  · exact derivative_of_natDegree_zero hd
  · by_contra hne
    have := Polynomial.natDegree_le_of_dvd h hne
    have := natDegree_derivative_lt hd
    omega

/-- The constants of `d/dt` on `ℂ(t)` are `ℂ`. -/
theorem dKt_eq_zero {f : Kt} (h : dKt f = 0) : ∃ c : ℂ, f = algebraMap ℂ Kt c := by
  set u := IsFractionRing.num ℂ[X] f
  set v := (IsFractionRing.den ℂ[X] f : ℂ[X])
  have hf : algebraMap ℂ[X] Kt u / algebraMap ℂ[X] Kt v = f := IsFractionRing.mk'_num_den' ℂ[X] f
  have hrel : IsRelPrime u v := IsFractionRing.num_den_reduced ℂ[X] f
  have hv0 : v ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den ℂ[X] f).2
  have inj := IsFractionRing.injective ℂ[X] Kt
  have hvK : algebraMap ℂ[X] Kt v ≠ 0 := (map_ne_zero_iff _ inj).2 hv0
  rw [← hf, Derivation.leibniz_div, dKt_algMap, dKt_algMap] at h
  have h2 : algebraMap ℂ[X] Kt v * algebraMap ℂ[X] Kt (derivative u) -
      algebraMap ℂ[X] Kt u * algebraMap ℂ[X] Kt (derivative v) = 0 := by
    rw [smul_eq_mul] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (pow_ne_zero _ (inv_ne_zero hvK))
    · simpa [smul_eq_mul] using h
  rw [← map_mul, ← map_mul, ← map_sub, map_eq_zero_iff _ inj, sub_eq_zero] at h2
  have hu' : derivative u = 0 := by
    apply derivative_eq_zero_of_dvd
    have : u ∣ v * derivative u := ⟨derivative v, h2⟩
    exact hrel.dvd_of_dvd_mul_left this
  have hv' : derivative v = 0 := by
    apply derivative_eq_zero_of_dvd
    have : v ∣ u * derivative v := ⟨derivative u, by rw [← h2, mul_comm]⟩
    exact hrel.symm.dvd_of_dvd_mul_left this
  rw [eq_C_of_derivative_eq_zero hu', eq_C_of_derivative_eq_zero hv'] at hf
  refine ⟨u.coeff 0 / v.coeff 0, ?_⟩
  rw [← hf, map_div₀]
  simp only [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_eq]

end DC1
