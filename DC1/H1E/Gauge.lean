import DC1.H1C.Renorm

/-!
# The two top coefficients of a gauged operator

For `L` of order `≤ n` (`n ≥ 1`), `gaugeR μ L` (`∂ ↦ ∂ + μ`) has
`coeff n = ℓ_n` and `coeff (n-1) = ℓ_{n-1} + n μ ℓ_n`.
-/

noncomputable section

namespace DC1.H1E

open DC1 DC1.H1C DC1.H1B AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity Polynomial

theorem coeffs_subE (L M : Rt) : coeffs (L - M) = coeffs L - coeffs M :=
  map_sub (normalFormAddEquiv oreD).symm L M

theorem coeffs_oneE : coeffs (1 : Rt) = C 1 := by rw [← map_one ncR, coeffs_ncR]

/-- `ℓ_k = 0` for `k ≥ m`. -/
def LowR (m : ℕ) (L : Rt) : Prop := ∀ k, m ≤ k → (coeffs L).coeff k = 0

theorem dR_mul_mono (c : Kt) (n : ℕ) :
    dR * (ncR c * dR ^ n) = ncR c * dR ^ (n + 1) + ncR (dKt c) * dR ^ n := by
  rw [← mul_assoc, dR, normalVariable_mul_coefficient, add_mul, mul_assoc, ← pow_succ']
  rfl

theorem coeff_dR_mul (M : Rt) :
    (coeffs (dR * M)).coeff 0 = dKt ((coeffs M).coeff 0) ∧
    ∀ k, (coeffs (dR * M)).coeff (k + 1) = (coeffs M).coeff k + dKt ((coeffs M).coeff (k + 1)) := by
  induction M using Found.Rt_induction with
  | hadd L M hL hM =>
    refine ⟨?_, fun k => ?_⟩
    · rw [mul_add, coeffs_add'', coeffs_add'', coeff_add, coeff_add, hL.1, hM.1, map_add]
    · simp only [mul_add, coeffs_add'', coeff_add, hL.2, hM.2, map_add]
      abel
  | hmono n c =>
    change (coeffs (dR * (ncR c * dR ^ n))).coeff 0 = dKt ((coeffs (ncR c * dR ^ n)).coeff 0) ∧
      ∀ k, (coeffs (dR * (ncR c * dR ^ n))).coeff (k + 1) =
        (coeffs (ncR c * dR ^ n)).coeff k + dKt ((coeffs (ncR c * dR ^ n)).coeff (k + 1))
    rw [dR_mul_mono, coeffs_add'', coeffs_mono, coeffs_mono, coeffs_mono]
    refine ⟨?_, fun k => ?_⟩
    · simp only [coeff_add, coeff_monomial]
      split_ifs <;> simp_all
    · simp only [coeff_add, coeff_monomial]
      split_ifs <;> first | omega | simp_all

/-- `P_j = (∂ + μ)^j`. -/
theorem gpow_coeffs (μ : Kt) (j : ℕ) :
    LowR (j + 1) ((dR + ncR μ) ^ j) ∧ (coeffs ((dR + ncR μ) ^ j)).coeff j = 1 ∧
      ∀ i, j = i + 1 → (coeffs ((dR + ncR μ) ^ j)).coeff i = (j : Kt) * μ := by
  induction j with
  | zero =>
    refine ⟨fun k hk => ?_, ?_, fun i h => by omega⟩
    · rw [pow_zero, coeffs_oneE, coeff_C, if_neg (by omega)]
    · rw [pow_zero, coeffs_oneE, coeff_C, if_pos rfl]
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    set P := (dR + ncR μ) ^ j
    have e : (dR + ncR μ) ^ (j + 1) = dR * P + ncR μ * P := by rw [pow_succ', add_mul]
    have hc : ∀ k, (coeffs ((dR + ncR μ) ^ (j + 1))).coeff k =
        (coeffs (dR * P)).coeff k + μ * (coeffs P).coeff k := by
      intro k; rw [e, coeffs_add'', coeff_add, coeffs_ncR_mul, coeff_C_mul]
    refine ⟨fun k hk => ?_, ?_, fun i hi => ?_⟩
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [hc, (coeff_dR_mul P).2, h1 k' (by omega), h1 (k' + 1) (by omega), map_zero]
      ring
    · rw [hc, (coeff_dR_mul P).2, h2, h1 (j + 1) le_rfl, map_zero]
      ring
    · have hij : i = j := by omega
      subst hij
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        rw [hc, (coeff_dR_mul P).1, h2, Derivation.map_one_eq_zero]
        push_cast; ring
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [hc, (coeff_dR_mul P).2, h3 i' rfl, h2, Derivation.map_one_eq_zero]
        push_cast; ring

theorem gaugeR_mono (μ c : Kt) (j : ℕ) :
    gaugeR μ (ncR c * dR ^ j) = ncR c * (dR + ncR μ) ^ j := by
  rw [map_mul, map_pow, gaugeR_ncR, gaugeR_dR]

theorem lowR_gaugeR (μ : Kt) {m : ℕ} {L : Rt} (hL : LowR m L) : LowR m (gaugeR μ L) := by
  intro k hk
  conv_lhs => rw [Rt_sum L]
  rw [map_sum, coeffs_sum, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjm : j < m := by
    by_contra h
    exact (mem_support_iff.1 hj) (hL j (by omega))
  rw [gaugeR_mono, coeffs_ncR_mul, coeff_C_mul, (gpow_coeffs μ j).1 k (by omega), mul_zero]

theorem coeffs_gauge_mono (μ c : Kt) (j k : ℕ) :
    (coeffs (gaugeR μ (ncR c * dR ^ j))).coeff k = c * (coeffs ((dR + ncR μ) ^ j)).coeff k := by
  rw [gaugeR_mono, coeffs_ncR_mul, coeff_C_mul]

/-- The two top coefficients of `gaugeR μ L`. -/
theorem gaugeR_top (μ : Kt) {n : ℕ} (hn : 1 ≤ n) {L : Rt} (hL : LowR (n + 1) L) :
    (coeffs (gaugeR μ L)).coeff n = (coeffs L).coeff n ∧
    (coeffs (gaugeR μ L)).coeff (n - 1) =
      (coeffs L).coeff (n - 1) + (n : Kt) * μ * (coeffs L).coeff n := by
  set cn := (coeffs L).coeff n
  set cm := (coeffs L).coeff (n - 1)
  set L₂ := L - ncR cn * dR ^ n - ncR cm * dR ^ (n - 1)
  have hL₂ : LowR (n - 1) L₂ := by
    intro k hk
    simp only [L₂, coeffs_subE, coeff_sub, coeffs_mono, coeff_monomial]
    rcases (show k = n - 1 ∨ k = n ∨ n + 1 ≤ k by omega) with h | h | h
    · rw [if_neg (by omega), if_pos h.symm, h]; ring
    · rw [if_pos h.symm, if_neg (by omega), h]; ring
    · rw [if_neg (by omega), if_neg (by omega), hL k h]; ring
  have hsplit : L = ncR cn * dR ^ n + ncR cm * dR ^ (n - 1) + L₂ := by simp only [L₂]; abel
  have hG := lowR_gaugeR μ hL₂
  obtain ⟨a1, a2, a3⟩ := gpow_coeffs μ n
  obtain ⟨b1, b2, -⟩ := gpow_coeffs μ (n - 1)
  have hc : ∀ k, (coeffs (gaugeR μ L)).coeff k =
      cn * (coeffs ((dR + ncR μ) ^ n)).coeff k + cm * (coeffs ((dR + ncR μ) ^ (n - 1))).coeff k +
        (coeffs (gaugeR μ L₂)).coeff k := by
    intro k
    conv_lhs => rw [hsplit]
    rw [map_add, map_add, coeffs_add'', coeffs_add'', coeff_add, coeff_add, coeffs_gauge_mono,
      coeffs_gauge_mono]
  refine ⟨?_, ?_⟩
  · rw [hc, a2, b1 n (by omega), hG n (by omega)]; ring
  · rw [hc, a3 (n - 1) (by omega), b2, hG (n - 1) le_rfl]; ring

end DC1.H1E
