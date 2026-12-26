import DC1.Common.Fourier
import DC1.H1.Defs
import DC1.Reduction.Realise
import DC1.Reduction.K3
import DC1.Reduction.LemmaG
import DC1.Found.Low

/-!
# Auxiliary facts for the x-side (Lemma `C:lem:I12`)

* `vR` computations: `v_{0,1} = ord`, `v_{1,0}`, `v_{N,1}` of a subrectangular operator, and
  `v_{1,N} = deg ℓ_{ord} + N·ord` for large `N`;
* degree of a sum `Σ_j c_j [θ]_j`;
* `coeffInf` of a polynomial at its degree is its leading coefficient.
-/

noncomputable section

namespace DC1.HalfInt

open DC1 AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open scoped nonZeroDivisors

theorem coeffs_zero' : coeffs (0 : Rt) = 0 := by
  show (normalFormAddEquiv oreD).symm 0 = 0
  exact map_zero _

theorem ne_zero_of_coeffs {L : Rt} {j : ℕ} (h : (coeffs L).coeff j ≠ 0) : L ≠ 0 := by
  rintro rfl
  exact h (by rw [coeffs_zero', coeff_zero])

theorem intDeg_algebraMap' (p : ℂ[X]) : intDeg (algebraMap ℂ[X] Kt p) = p.natDegree := by
  unfold intDeg
  rw [AlgEquiv.commutes]
  exact RatFunc.intDegree_polynomial

/-- `v_{0,1} = ord`. -/
theorem vR_zero_one {L : Rt} (hL : L ≠ 0) : vR 0 1 L = ordR L := by
  have hc := Found.coeffs_ne_zero' hL
  apply Found.vR_eq_of
  · intro j hj
    have := le_natDegree_of_mem_supp j hj
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add, ordR]
    exact_mod_cast this
  · exact ⟨_, natDegree_mem_support_of_nonzero hc, by simp [ordR]⟩

/-- `v_{1,0}` of a subrectangular operator. -/
theorem vR_one_zero_of_subrect {L : Rt} {a b : ℕ} (h : Subrect L a b) : vR 1 0 L = a := by
  obtain ⟨hord, hb, hdeg, hle⟩ := h
  apply Found.vR_eq_of
  · intro j hj
    simpa using hle j (mem_support_iff.1 hj)
  · exact ⟨b, mem_support_iff.2 hb, by simp [hdeg]⟩

/-- `v_{N,1}` of a subrectangular operator, `N > b`. -/
theorem vR_N_one_of_subrect {L : Rt} {a b : ℕ} (h : Subrect L a b) (N : ℕ) (hN : b < N) :
    vR N 1 L = N * a + b := by
  obtain ⟨hord, hb, hdeg, hle⟩ := h
  apply Found.vR_eq_of
  · intro j hj
    have h1 := hle j (mem_support_iff.1 hj)
    have h2 : j ≤ b := by
      have := le_natDegree_of_mem_supp j hj
      rw [ordR] at hord; omega
    simp only [Nat.cast_one, one_mul]
    rcases eq_or_lt_of_le h1 with h3 | h3
    · rw [h3]; push_cast; omega
    · have : intDeg ((coeffs L).coeff j) ≤ a - 1 := by omega
      have hN' : (N : ℤ) * intDeg ((coeffs L).coeff j) ≤ N * (a - 1) :=
        mul_le_mul_of_nonneg_left this (by positivity)
      push_cast at hN' ⊢
      nlinarith
  · exact ⟨b, mem_support_iff.2 hb, by simp [hdeg]⟩

/-- `v_{1,N} = deg ℓ_{ord} + N · ord` for large `N`. -/
theorem vR_one_N_large {L : Rt} (hL : L ≠ 0) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    vR 1 N L = intDeg ((coeffs L).coeff (ordR L)) + N * ordR L := by
  have hc := Found.coeffs_ne_zero' hL
  set d := ordR L
  refine ⟨(coeffs L).support.sup (fun j =>
    (intDeg ((coeffs L).coeff j) - intDeg ((coeffs L).coeff d)).toNat) + 1, fun N hN => ?_⟩
  apply Found.vR_eq_of
  · intro j hj
    have hjd : j ≤ d := le_natDegree_of_mem_supp j hj
    have hs := Finset.le_sup (f := fun j =>
      (intDeg ((coeffs L).coeff j) - intDeg ((coeffs L).coeff d)).toNat) hj
    simp only [Nat.cast_one, one_mul]
    rcases eq_or_lt_of_le hjd with rfl | hlt
    · exact le_refl _
    · have hN' : (intDeg ((coeffs L).coeff j) - intDeg ((coeffs L).coeff d)) < N := by
        have := Int.self_le_toNat (intDeg ((coeffs L).coeff j) - intDeg ((coeffs L).coeff d))
        omega
      have hdj : (1 : ℤ) ≤ (d : ℤ) - j := by omega
      have : (N : ℤ) * j + N ≤ N * d := by nlinarith
      linarith
  · exact ⟨d, natDegree_mem_support_of_nonzero hc, by simp⟩

/-- Degree of `Σ_{j∈S} c_j [θ]_j` when every term with `c_j ≠ 0` has `j < m`. -/
theorem degree_sum_desc_lt (S : Finset ℕ) (c : ℕ → ℂ) (m : ℕ)
    (hS : ∀ j ∈ S, c j ≠ 0 → j < m) :
    (∑ j ∈ S, Polynomial.C (c j) * descPochhammer ℂ j).degree < m := by
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 (fun j hj => ?_)
  by_cases hc : c j = 0
  · rw [hc, map_zero, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
  · rw [degree_C_mul hc, degree_eq_natDegree ((monic_descPochhammer ℂ j).ne_zero),
      descPochhammer_natDegree]
    exact_mod_cast hS j hj hc

/-- If `Σ_{j∈S} c_j [θ]_j` (with `S ⊂ [0, m]`) is nonzero of degree `m`, then `c_m ≠ 0`. -/
theorem coeff_top_ne_zero_of_natDegree (S : Finset ℕ) (c : ℕ → ℂ) (m : ℕ)
    (hS : ∀ j ∈ S, j ≤ m)
    (hne : (∑ j ∈ S, Polynomial.C (c j) * descPochhammer ℂ j) ≠ 0)
    (hdeg : (∑ j ∈ S, Polynomial.C (c j) * descPochhammer ℂ j).natDegree = m) :
    m ∈ S ∧ c m ≠ 0 := by
  by_contra hcon
  have hlt := degree_sum_desc_lt S c m (fun j hj hc => by
    rcases eq_or_lt_of_le (hS j hj) with rfl | h
    · exact absurd ⟨hj, hc⟩ hcon
    · exact h)
  rw [degree_eq_natDegree hne, hdeg] at hlt
  exact lt_irrefl _ (WithBot.coe_lt_coe.1 hlt)

/-- If `S ⊂ [0, m]`, `m ∈ S`, `c_m ≠ 0`, then `Σ_{j∈S} c_j [θ]_j` has degree `m`. -/
theorem natDegree_sum_desc (S : Finset ℕ) (c : ℕ → ℂ) (m : ℕ) (hS : ∀ j ∈ S, j ≤ m)
    (hm : m ∈ S) (hc : c m ≠ 0) :
    (∑ j ∈ S, Polynomial.C (c j) * descPochhammer ℂ j).natDegree = m := by
  rw [← Finset.add_sum_erase S _ hm]
  have hmain : (Polynomial.C (c m) * descPochhammer ℂ m).natDegree = m := by
    rw [natDegree_C_mul hc, descPochhammer_natDegree]
  have hrest := degree_sum_desc_lt (S.erase m) c m (fun j hj _ => by
    have := Finset.mem_erase.1 hj
    exact lt_of_le_of_ne (hS j this.2) this.1)
  rw [natDegree_add_eq_left_of_degree_lt, hmain]
  rw [degree_C_mul hc, degree_eq_natDegree ((monic_descPochhammer ℂ m).ne_zero), descPochhammer_natDegree]
  exact hrest

/-- The coefficient of `x^{deg σ}` of a polynomial `σ` at `x = ∞` is its leading coefficient. -/
theorem coeffInf_poly_top (σ : ℂ[X]) :
    coeffInf (algebraMap ℂ[X] Kt σ) σ.natDegree = σ.leadingCoeff := by
  unfold coeffInf
  have h1 : (1 : ℂ[X]).reverse = 1 := by rw [← C_1, reverse_C]
  simp only [AlgEquiv.commutes, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, h1,
    map_one, div_one, natDegree_one, Nat.cast_zero, sub_zero, sub_self]
  have := RatFunc.coe_coe (F := ℂ) σ.reverse
  erw [← this]
  rw [show ((σ.reverse : PowerSeries ℂ) : LaurentSeries ℂ) =
    HahnSeries.ofPowerSeries ℤ ℂ (σ.reverse : PowerSeries ℂ) from rfl]
  rw [show ((0 : ℤ)) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
    Polynomial.coeff_coe, coeff_zero_reverse]

end DC1.HalfInt
