import DC1.H1D.Taylor

/-!
# H1D: (S2) `Π ∂ = (1/χ̃') (∂ - m'/m) Π`

Termwise, `∂ (m h^n ∂^n / n!) = (m h^n / n!) ∂^{n+1} + (m' h^n / n!) ∂^n
+ h' (m h^{n-1} / (n-1)!) ∂^n`, so `∂ Π = Π ∂ + (m'/m) Π + h' Π ∂`.
-/

set_option maxHeartbeats 400000

noncomputable section

namespace DC1.H1Skew

open Polynomial
open DC1.HalfInt (Ψ Dinf)

/-! ## `ofLS` is injective, and the product rule for `Dinf` -/

theorem ofLS_injective : Function.Injective ofLS := fun u v huv => by
  ext k
  have := congrArg (fun z => cf z k) huv
  simp only [cf_ofLS] at this
  exact (algebraMap ℂ Kt).injective this

theorem Dinf_mul (u v : LaurentSeries ℂ) : Dinf (u * v) = Dinf u * v + u * Dinf v := by
  apply ofLS_injective
  have e := dX_mul_ofLS (u * v)
  rw [map_mul, ← mul_assoc, dX_mul_ofLS, add_mul, mul_assoc, dX_mul_ofLS, mul_add,
    ← mul_assoc] at e
  rw [map_add, map_mul, map_mul]
  have := add_left_cancel (e.symm.trans (add_assoc _ _ _))
  rw [this, add_comm]

theorem Dinf_pow (u : LaurentSeries ℂ) (n : ℕ) :
    Dinf (u ^ (n + 1)) = ((n + 1 : ℕ) : LaurentSeries ℂ) * (u ^ n * Dinf u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Dinf_mul, ih]
    push_cast
    ring

/-! ## Shifting a family -/

/-- `F` shifted by one: `0, F 0, F 1, …`. -/
def shiftF (F : ℕ → SX) (n : ℕ) : SX := if n = 0 then 0 else F (n - 1)

theorem low_shiftF (F : ℕ → SX) (s : ℤ) (hF : ∀ n, Low (F n) (n + s)) (n : ℕ) :
    Low (shiftF F n) (n + (s - 1)) := by
  unfold shiftF
  split_ifs with h
  · intro k _; exact cf_zero k
  · exact (hF (n - 1)).mono (by omega)

theorem sumS_shiftF (F : ℕ → SX) (s : ℤ) (hF : ∀ n, Low (F n) (n + s)) :
    sumS F s hF = sumS (shiftF F) (s - 1) (low_shiftF F s hF) := by
  ext k
  set N : ℕ := (k - s).toNat + 1
  rw [cf_sumS_eq' (shiftF F) _ _ (N := N + 1) (by omega), Finset.sum_range_succ',
    cf_sumS_eq' F s hF (N := N) (by omega)]
  simp [shiftF]

theorem shiftF_mul (a : SX) (F : ℕ → SX) (n : ℕ) :
    a * shiftF F n = shiftF (fun k => a * F k) n := by
  unfold shiftF; split_ifs <;> simp

theorem sumS_add_gen (F G : ℕ → SX) (s t : ℤ) (hF : ∀ n, Low (F n) (n + s))
    (hG : ∀ n, Low (G n) (n + t)) :
    sumS F s hF + sumS G t hG = sumS (fun n => F n + G n) (min s t)
      (fun n => ((hF n).mono (by omega)).add ((hG n).mono (by omega))) := by
  rw [sumS_congr hF (s := s) (t := min s t) (fun n => (hF n).mono (by omega)) (fun _ => rfl),
    sumS_congr hG (s := t) (t := min s t) (fun n => (hG n).mono (by omega)) (fun _ => rfl),
    sumS_add']

/-! ## The termwise identity -/

theorem smul_ofLS_mul (c : ℂ) (u : LaurentSeries ℂ) (j : ℕ) :
    c • (ofLS u * dX ^ j) = ofLS (HahnSeries.C c * u) * dX ^ j := by
  rw [← smul_mul_S, ← ofLS_smul, HahnSeries.C_mul_eq_smul]

theorem substTerm_eq (m h : PowerSeries ℂ) (n : ℕ) :
    substTerm m h n =
      ofLS (HahnSeries.C ((n.factorial : ℂ)⁻¹) * (psLS m * psLS h ^ n)) * dX ^ n := by
  rw [substTerm, ← map_pow, ← map_mul, smul_ofLS_mul]

theorem psLS_ne_zero (m : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1) : psLS m ≠ 0 := by
  intro h0
  have := congrArg (fun u : LaurentSeries ℂ => u.coeff 0) h0
  simp only [psLS, HahnSeries.coeff_zero] at this
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff, hm] at this
  exact one_ne_zero this

theorem Dinf_C (c : ℂ) : Dinf (HahnSeries.C c) = 0 := by
  ext j
  rw [HalfInt.Dinf_coeff, HahnSeries.C_apply, HahnSeries.coeff_single, HahnSeries.coeff_zero]
  split_ifs with h
  · rw [h]; simp
  · simp

theorem term_identity (m h : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1) (n : ℕ) :
    dX * substTerm m h n = (substTerm m h n * dX + ofLS (Dinf (psLS m) * (psLS m)⁻¹) *
      substTerm m h n) + ofLS (Dinf (psLS h)) * shiftF (fun k => substTerm m h k * dX) n := by
  have hinv : (psLS m)⁻¹ * psLS m = 1 := inv_mul_cancel₀ (psLS_ne_zero m hm)
  rw [substTerm_eq, ← mul_assoc, dX_mul_ofLS, add_mul, mul_assoc, ← pow_succ',
    mul_assoc (ofLS (HahnSeries.C _ * _)), ← pow_succ, ← mul_assoc (ofLS (Dinf (psLS m) * _)),
    ← map_mul]
  rcases n with _ | k
  · simp only [shiftF, ite_true, mul_zero, add_zero]
    congr 2
    rw [Dinf_mul, Dinf_C]
    congr 1
    simp only [pow_zero, mul_one, zero_mul, zero_add, Nat.factorial_zero, Nat.cast_one, inv_one,
      map_one, one_mul]
    linear_combination (-(Dinf (psLS m))) * hinv
  · simp only [shiftF, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [substTerm_eq, mul_assoc (ofLS _) (dX ^ k), ← pow_succ, ← mul_assoc (ofLS (Dinf (psLS h))),
      ← map_mul,
      show ∀ a b c : SX, a + b + c = a + (b + c) from fun _ _ _ => add_assoc _ _ _, ← add_mul, ← map_add]
    congr 1; congr 1; congr 1
    have hk : ((k + 1).factorial : ℂ)⁻¹ * ((k + 1 : ℕ) : ℂ) = (k.factorial : ℂ)⁻¹ := by
      rw [Nat.factorial_succ]; push_cast
      have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      field_simp
    have hc : HahnSeries.C (((k + 1).factorial : ℂ)⁻¹) * ((k + 1 : ℕ) : LaurentSeries ℂ) =
        HahnSeries.C ((k.factorial : ℂ)⁻¹) := by
      rw [← hk, map_mul, map_natCast]
    rw [Dinf_mul, Dinf_mul, Dinf_C, Dinf_pow]
    linear_combination (-(HahnSeries.C (((k + 1).factorial : ℂ)⁻¹) * Dinf (psLS m) *
      psLS h ^ (k + 1))) * hinv + (psLS m * psLS h ^ k * Dinf (psLS h)) * hc

/-! ## Assembly -/

theorem dX_mul_subst (m h : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1) :
    dX * subst m h = subst m h * dX + ofLS (Dinf (psLS m) * (psLS m)⁻¹) * subst m h +
      ofLS (Dinf (psLS h)) * (subst m h * dX) := by
  rw [subst_eq_sumS', sumS_mul', mul_sumS' dX, mul_sumS' (ofLS (Dinf (psLS m) * (psLS m)⁻¹)),
    mul_sumS' (ofLS (Dinf (psLS h))),
    sumS_shiftF (fun n => ofLS (Dinf (psLS h)) * (substTerm m h n * dX)), sumS_add_gen, sumS_add_gen]
  exact sumS_congr _ _ fun n => (term_identity m h hm n).trans (by rw [shiftF_mul])

theorem one_add_Dinf_ne_zero (h : PowerSeries ℂ) : (1 + Dinf (psLS h)) ≠ 0 := by
  intro h0
  have := congrArg (fun u : LaurentSeries ℂ => u.coeff 0) h0
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_zero, HalfInt.Dinf_coeff,
    psLS_coeff_neg h (show (0 : ℤ) - 1 < 0 by norm_num), mul_zero, neg_zero, add_zero] at this
  rw [← HahnSeries.C_one, HahnSeries.C_apply, HahnSeries.coeff_single_same] at this
  exact one_ne_zero this

theorem subst_mul_dX' (m h : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1) :
    subst m h * dX =
      ofLS (1 + Dinf (psLS h))⁻¹ * (dX - ofLS (Dinf (psLS m) * (psLS m)⁻¹)) * subst m h := by
  have e : (dX - ofLS (Dinf (psLS m) * (psLS m)⁻¹)) * subst m h =
      ofLS (1 + Dinf (psLS h)) * (subst m h * dX) := by
    rw [sub_mul, dX_mul_subst m h hm, map_add, map_one, add_mul, one_mul]; abel
  rw [mul_assoc, e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (one_add_Dinf_ne_zero h), map_one,
    one_mul]

end DC1.H1Skew
