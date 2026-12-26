import DC1.H1.SubstAPI

/-!
# H1D: summation of shift-convergent families and the Leibniz rule in `𝒮_x`

Proofs of the (S0) statements of `DC1/H1/SubstAPI.lean` (primed names, identical types).
Only `sumS`, `cf_sumS`, `compLS`, `OrdLe` and the proved `dX_mul_ofLS` are used from there.
-/

set_option maxHeartbeats 400000

noncomputable section

namespace DC1.H1Skew

open Polynomial
open DC1.HalfInt (Ψ Dinf)

/-! ## Truncations -/

theorem cf_sumS_eq' (F : ℕ → SX) (s : ℤ) (hF : ∀ n, Low (F n) (n + s)) {k : ℤ} {N : ℕ}
    (hN : k - s < N) : cf (sumS F s hF) k = ∑ n ∈ Finset.range N, cf (F n) k := by
  rw [cf_sumS]
  rcases le_or_gt ((k - s).toNat + 1) N with h | h
  · refine Finset.sum_subset (Finset.range_subset_range.mpr h) fun n hn hn' => ?_
    rw [Finset.mem_range] at hn'
    exact hF n k (by omega)
  · symm
    refine Finset.sum_subset (Finset.range_subset_range.mpr h.le) fun n hn hn' => ?_
    rw [Finset.mem_range] at hn'
    exact hF n k (by omega)

theorem low_sumS (F : ℕ → SX) (s : ℤ) (hF : ∀ n, Low (F n) (n + s)) : Low (sumS F s hF) s :=
  fun k hk => by
    rw [cf_sumS]; exact Finset.sum_eq_zero fun n _ => hF n k (by omega)

theorem low_sumS_sub (F : ℕ → SX) (s : ℤ) (hF : ∀ n, Low (F n) (n + s)) (N : ℕ) :
    Low (sumS F s hF - ∑ n ∈ Finset.range N, F n) (N + s) := fun k hk => by
  rw [cf_sub, cf_sum, cf_sumS_eq' F s hF (N := N) (by omega), sub_self]

theorem low_partialS (F : ℕ → SX) (s : ℤ) (hF : ∀ n, Low (F n) (n + s)) (N : ℕ) :
    Low (∑ n ∈ Finset.range N, F n) s :=
  Low.sum _ fun n _ => (hF n).mono (by omega)

/-- Two families that agree give the same sum, whatever the lower bounds. -/
theorem sumS_congr {F G : ℕ → SX} {s t : ℤ} (hF : ∀ n, Low (F n) (n + s))
    (hG : ∀ n, Low (G n) (n + t)) (h : ∀ n, F n = G n) : sumS F s hF = sumS G t hG := by
  ext k
  rw [cf_sumS_eq' F s hF (N := (k - s).toNat + (k - t).toNat + 1) (by omega),
    cf_sumS_eq' G t hG (N := (k - s).toNat + (k - t).toNat + 1) (by omega)]
  simp only [h]

theorem sumS_add' (F G : ℕ → SX) (s : ℤ) (hF : ∀ n, Low (F n) (n + s))
    (hG : ∀ n, Low (G n) (n + s)) :
    sumS F s hF + sumS G s hG = sumS (fun n => F n + G n) s (fun n => (hF n).add (hG n)) := by
  ext k
  simp only [cf_add, cf_sumS, ← Finset.sum_add_distrib]

theorem mul_sumS' (g : SX) (F : ℕ → SX) (s : ℤ) (hF : ∀ n, Low (F n) (n + s)) :
    g * sumS F s hF = sumS (fun n => g * F n) (s + ord g)
      (fun n => ((low_ord g).mul (hF n)).mono (by omega)) := by
  ext k
  set N : ℕ := (k - s - ord g).toNat + 1
  have hN : k - (s + ord g) < N := by omega
  rw [cf_sumS_eq' _ _ _ hN]
  have e : g * sumS F s hF = g * ∑ n ∈ Finset.range N, F n +
      g * (sumS F s hF - ∑ n ∈ Finset.range N, F n) := by rw [← mul_add]; abel_nf
  rw [e, cf_add, ((low_ord g).mul (low_sumS_sub F s hF N)) k (by omega), add_zero,
    Finset.mul_sum, cf_sum]

theorem sumS_mul' (g : SX) (F : ℕ → SX) (s : ℤ) (hF : ∀ n, Low (F n) (n + s)) :
    sumS F s hF * g = sumS (fun n => F n * g) (s + ord g)
      (fun n => ((hF n).mul (low_ord g)).mono (by omega)) := by
  ext k
  set N : ℕ := (k - s - ord g).toNat + 1
  have hN : k - (s + ord g) < N := by omega
  rw [cf_sumS_eq' _ _ _ hN]
  have e : sumS F s hF * g = (∑ n ∈ Finset.range N, F n) * g +
      (sumS F s hF - ∑ n ∈ Finset.range N, F n) * g := by rw [← add_mul]; abel_nf
  rw [e, cf_add, ((low_sumS_sub F s hF N).mul (low_ord g)) k (by omega), add_zero,
    Finset.sum_mul, cf_sum]

theorem low_substTerm (m h : PowerSeries ℂ) (n : ℕ) : Low (substTerm m h n) (n + 0) :=
  fun i hi => cf_substTerm_lt m h n i (by omega)

theorem subst_eq_sumS' (m h : PowerSeries ℂ) :
    subst m h = sumS (substTerm m h) 0 (low_substTerm m h) := by
  ext k
  rw [cf_subst]
  exact (cf_sumS (substTerm m h) 0 _ k).trans (by rw [sub_zero])|>.symm

/-! ## (S0) Leibniz rule -/

theorem dX_pow_mul_ofLS' (n : ℕ) (f : LaurentSeries ℂ) :
    dX ^ n * ofLS f = ∑ j ∈ Finset.range (n + 1),
      ((n.choose j : ℕ) : ℂ) • (ofLS (Dinf^[j] f) * dX ^ (n - j)) := by
  simp only [Nat.cast_smul_eq_nsmul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, Finset.mul_sum]
    have step : ∀ j ∈ Finset.range (n + 1), dX * (n.choose j • (ofLS (Dinf^[j] f) * dX ^ (n - j))) =
        n.choose j • (ofLS (Dinf^[j] f) * dX ^ (n + 1 - j)) +
          n.choose j • (ofLS (Dinf^[j + 1] f) * dX ^ (n - j)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [mul_smul_comm, ← mul_assoc, dX_mul_ofLS, add_mul, mul_assoc, ← pow_succ',
        show n - j + 1 = n + 1 - j by omega, Function.iterate_succ_apply', smul_add]
    rw [Finset.sum_congr rfl step, Finset.sum_add_distrib]
    exact (Finset.sum_choose_succ_nsmul (fun i k => ofLS (Dinf^[i] f) * dX ^ k) n).symm

/-! ## Orders of derivatives -/

theorem order_Dinf_iter_ge' (f : LaurentSeries ℂ) (j : ℕ) {k : ℤ} (hk : k < f.order + j) :
    (Dinf^[j] f).coeff k = 0 := by
  induction j generalizing k with
  | zero => simp at hk; exact HahnSeries.coeff_eq_zero_of_lt_order hk
  | succ j ih =>
    rw [Function.iterate_succ_apply', HalfInt.Dinf_coeff, ih (by push_cast at hk; omega),
      mul_zero, neg_zero]

end DC1.H1Skew
