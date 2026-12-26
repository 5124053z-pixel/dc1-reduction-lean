import DC1.H1.SubstAPI

/-!
# Steps of the normal form: stability and the perturbation lemma for `subst`
-/

noncomputable section

namespace DC1.H1Skew

open Polynomial

theorem low_ofLS_psLS {p : PowerSeries ℂ} {K : ℕ} (h : ∀ i < K, PowerSeries.coeff i p = 0) :
    Low (ofLS (psLS p)) K := by
  intro j hj
  rw [cf_ofLS]
  by_cases hj0 : j < 0
  · rw [psLS_coeff_neg p hj0, map_zero]
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i := ⟨j.toNat, by omega⟩
    rw [psLS, HahnSeries.ofPowerSeries_apply_coeff, h i (by omega), map_zero]

theorem low_ofLS_psLS_of_dvd {p : PowerSeries ℂ} {K : ℕ} (h : PowerSeries.X ^ K ∣ p) :
    Low (ofLS (psLS p)) K :=
  low_ofLS_psLS (fun i hi => PowerSeries.X_pow_dvd_iff.1 h i hi)

theorem low_ofLS_psLS_zero (p : PowerSeries ℂ) : Low (ofLS (psLS p)) 0 :=
  low_ofLS_psLS (K := 0) (fun i hi => absurd hi (Nat.not_lt_zero _))

theorem Low.smul {f : SX} {s : ℤ} (hf : Low f s) (c : ℂ) : Low (c • f) s := fun i hi => by
  show HahnSeries.coeff (c • (show HahnSeries ℤ Kt from f)) i = 0
  rw [HahnSeries.coeff_smul]
  show c • cf f i = 0
  rw [hf i hi, smul_zero]

theorem cf_smul (c : ℂ) (f : SX) (i : ℤ) : cf (c • f) i = c • cf f i := by
  show HahnSeries.coeff (c • (show HahnSeries ℤ Kt from f)) i = _
  rw [HahnSeries.coeff_smul]; rfl

theorem low_dX_pow (n : ℕ) : Low (dX ^ n) n := cf_dX_pow_lt n

/-- `substTerm` difference. -/
theorem substTerm_sub (m h m' h' : PowerSeries ℂ) (n : ℕ) :
    substTerm m h n - substTerm m' h' n = ((n.factorial : ℂ)⁻¹) •
      (ofLS (psLS (m * h ^ n - m' * h' ^ n)) * dX ^ n) := by
  simp only [substTerm, ← smul_sub, ← sub_mul, map_sub, map_mul, map_pow]

theorem X_pow_dvd_sub_mul_pow {m h m' h' : PowerSeries ℂ} {K : ℕ}
    (hm : PowerSeries.X ^ K ∣ m - m') (hh : PowerSeries.X ^ K ∣ h - h') (n : ℕ) :
    PowerSeries.X ^ K ∣ m * h ^ n - m' * h' ^ n := by
  have : m * h ^ n - m' * h' ^ n = (m - m') * h ^ n + m' * (h ^ n - h' ^ n) := by ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_left hm _)
    (dvd_mul_of_dvd_right (hh.trans (sub_dvd_pow_sub_pow h h' n)) _)

/-- **Stability**: `subst m h` modulo shifts `≥ K` depends only on `m, h` modulo `y^K`. -/
theorem subst_stable {m h m' h' : PowerSeries ℂ} {K : ℕ} (hm : PowerSeries.X ^ K ∣ m - m')
    (hh : PowerSeries.X ^ K ∣ h - h') : Low (subst m h - subst m' h') K := by
  intro j hj
  rw [cf_sub, cf_subst, cf_subst, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [← cf_sub, substTerm_sub]
  have hl : Low (ofLS (psLS (m * h ^ n - m' * h' ^ n)) * dX ^ n) (K + n) :=
    (low_ofLS_psLS_of_dvd (X_pow_dvd_sub_mul_pow hm hh n)).mul (low_dX_pow n)
  exact (hl.smul _) j (by omega)

theorem low_subst_sub_one (m h : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1) :
    Low (subst m h - 1) 1 := by
  intro j hj
  rw [cf_sub, cf_subst]
  by_cases hj0 : j = 0
  · subst hj0
    rw [show (0 : ℤ).toNat = 0 from rfl, Finset.sum_range_one, cf_one_zero, substTerm]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, mul_one]
    rw [cf_ofLS, psLS, show ((0 : ℤ)) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff, hm, map_one, sub_self]
  · rw [show j.toNat = 0 by omega, Finset.sum_range_one, cf_one_ne hj0, sub_zero]
    exact cf_substTerm_lt m h 0 j (by push_cast; omega)

/-! ## The perturbation lemma -/

theorem cf_ofLS_psLS (p : PowerSeries ℂ) (n : ℕ) :
    cf (ofLS (psLS p)) (n : ℤ) = algebraMap ℂ Kt (PowerSeries.coeff n p) := by
  rw [cf_ofLS, psLS, HahnSeries.ofPowerSeries_apply_coeff]

theorem cf_ofLS_psLS_neg (p : PowerSeries ℂ) {j : ℤ} (hj : j < 0) : cf (ofLS (psLS p)) j = 0 := by
  rw [cf_ofLS, psLS_coeff_neg p hj, map_zero]

theorem cf_substTerm_sub (m h m' h' : PowerSeries ℂ) (n : ℕ) (j : ℤ) :
    cf (substTerm m' h' n) j - cf (substTerm m h n) j = ((n.factorial : ℂ)⁻¹) •
      cf (ofLS (psLS (m' * h' ^ n - m * h ^ n)) * dX ^ n) j := by
  rw [← cf_sub, substTerm_sub, cf_smul]

theorem perturb_D0 (m m' : PowerSeries ℂ) {h h' : PowerSeries ℂ} {k : ℕ} (β : ℂ)
    (hdm : m' - m = PowerSeries.C β * PowerSeries.X ^ k) (j : ℤ) :
    cf (substTerm m' h' 0) j - cf (substTerm m h 0) j =
      if j = k then algebraMap ℂ Kt β else 0 := by
  rw [cf_substTerm_sub]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, mul_one]
  rw [hdm]
  by_cases hj0 : j < 0
  · rw [cf_ofLS_psLS_neg _ hj0, if_neg (by omega)]
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i := ⟨j.toNat, by omega⟩
    rw [cf_ofLS_psLS, PowerSeries.coeff_C_mul_X_pow]
    by_cases hik : i = k
    · rw [if_pos hik, if_pos (by exact_mod_cast hik)]
    · rw [if_neg hik, if_neg (by exact_mod_cast hik), map_zero]

theorem perturb_D1 (m h m' h' : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1) {k : ℕ}
    (hk : 1 ≤ k) (α β : ℂ) (hdm : m' - m = PowerSeries.C β * PowerSeries.X ^ k)
    (hdh : h' - h = PowerSeries.C α * PowerSeries.X ^ (k - 1)) {j : ℤ} (hj : j < k + 1) :
    cf (substTerm m' h' 1) j - cf (substTerm m h 1) j =
      if j = k then algebraMap ℂ Kt α * θK else 0 := by
  rw [cf_substTerm_sub]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one]
  rw [dX, cf_mul_mono]
  have hF : m' * h' - m * h = PowerSeries.C β * PowerSeries.X ^ k * h' +
      PowerSeries.C α * (m * PowerSeries.X ^ (k - 1)) := by
    have e1 : m' = m + PowerSeries.C β * PowerSeries.X ^ k := by rw [← hdm]; ring
    have e2 : h' = h + PowerSeries.C α * PowerSeries.X ^ (k - 1) := by rw [← hdh]; ring
    rw [e1, e2]; ring
  rw [hF]
  by_cases hj1 : j - 1 < 0
  · rw [cf_ofLS_psLS_neg _ hj1, map_zero, zero_mul, if_neg (by omega)]
  · obtain ⟨i, hi⟩ : ∃ i : ℕ, j - 1 = i := ⟨(j - 1).toNat, by omega⟩
    rw [hi, cf_ofLS_psLS, map_add, PowerSeries.coeff_C_mul,
      mul_comm (PowerSeries.C β * PowerSeries.X ^ k) h', ← mul_assoc, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_mul_X_pow', if_neg (show ¬ k ≤ i by omega), zero_add]
    by_cases hjk : j = k
    · rw [if_pos (show k - 1 ≤ i by omega), show i - (k - 1) = 0 by omega,
        PowerSeries.coeff_zero_eq_constantCoeff, hm, mul_one, if_pos hjk, τ_algebraMap]
    · rw [if_neg (show ¬ k - 1 ≤ i by omega), mul_zero, map_zero, if_neg hjk, map_zero, zero_mul]

theorem perturb_Dn (m h m' h' : PowerSeries ℂ) {k : ℕ} (hk : 1 ≤ k)
    (hXm : PowerSeries.X ^ (k - 1) ∣ m' - m) (hXh : PowerSeries.X ^ (k - 1) ∣ h' - h)
    {j : ℤ} (hj : j < k + 1) (n : ℕ) (hn : 2 ≤ n) :
    cf (substTerm m' h' n) j - cf (substTerm m h n) j = 0 := by
  rw [cf_substTerm_sub]
  have hl := (low_ofLS_psLS_of_dvd (X_pow_dvd_sub_mul_pow (K := k - 1) hXm hXh n)).mul
    (low_dX_pow n)
  rw [hl j (by push_cast; omega), smul_zero]

/-- The perturbed pair. -/
def pertM (m : PowerSeries ℂ) (k : ℕ) (β : ℂ) : PowerSeries ℂ :=
  m + PowerSeries.C β * PowerSeries.X ^ k
def pertH (h : PowerSeries ℂ) (k : ℕ) (α : ℂ) : PowerSeries ℂ :=
  h + PowerSeries.C α * PowerSeries.X ^ (k - 1)

/-- `x^{-k}(αθ + β)`. -/
def firstOrd (k : ℕ) (α β : ℂ) : SX := mono k (algebraMap ℂ[X] Kt (C α * X + C β))

/-- **Perturbation lemma**: `subst (m + βy^k) (h + αy^{k-1}) ≡ (1 + x^{-k}(αθ+β)) · subst m h`
modulo shifts `≥ k + 1`. -/
theorem subst_perturb (m h : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1) {k : ℕ}
    (hk : 1 ≤ k) (α β : ℂ) :
    Low (subst (pertM m k β) (pertH h k α) - (1 + firstOrd k α β) * subst m h) (k + 1) := by
  have hdm : pertM m k β - m = PowerSeries.C β * PowerSeries.X ^ k := by
    simp only [pertM, add_sub_cancel_left]
  have hdh : pertH h k α - h = PowerSeries.C α * PowerSeries.X ^ (k - 1) := by
    simp only [pertH, add_sub_cancel_left]
  have hXm : PowerSeries.X ^ (k - 1) ∣ pertM m k β - m := by
    rw [hdm]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  have hXh : PowerSeries.X ^ (k - 1) ∣ pertH h k α - h := by rw [hdh]; exact dvd_mul_left _ _
  obtain ⟨hPl, hP0⟩ := low_of_one_add (low_subst_sub_one m h hm)
  intro j hj
  have hRHS : cf ((1 + firstOrd k α β) * subst m h) j =
      cf (subst m h) j + (if j = k then algebraMap ℂ[X] Kt (C α * X + C β) else 0) := by
    rw [add_mul, one_mul, cf_add, firstOrd, cf_mono_mul]
    by_cases hjk : j = k
    · rw [if_pos hjk, hjk, sub_self, hP0, mul_one, τ_zero]
    · rw [if_neg hjk, hPl (j - k) (by omega), mul_zero]
  rw [cf_sub, hRHS, cf_subst, cf_subst, sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
  by_cases hj0 : j < 1
  · by_cases hjn : j < 0
    · rw [show j.toNat = 0 by omega, Finset.sum_range_one, perturb_D0 m _ β hdm,
        if_neg (by omega), if_neg (by omega), sub_zero]
    · rw [show j.toNat = 0 by omega, Finset.sum_range_one, perturb_D0 m _ β hdm,
        if_neg (by omega), if_neg (by omega), sub_zero]
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, j.toNat + 1 = N + 2 := ⟨j.toNat - 1, by omega⟩
    rw [hN, Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_eq_zero (fun n _ => perturb_Dn m h _ _ hk hXm hXh hj (n + 1 + 1) (by omega)),
      zero_add, zero_add, perturb_D0 m _ β hdm, perturb_D1 m h _ _ hm hk α β hdm hdh hj]
    by_cases hjk : j = k
    · rw [if_pos hjk, if_pos hjk, if_pos hjk]
      rw [map_add, map_mul, IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt α, IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt β, Polynomial.algebraMap_apply, Polynomial.algebraMap_apply]
      simp [θK]
    · rw [if_neg hjk, if_neg hjk, if_neg hjk, add_zero, sub_zero]

/-- Refined stability: `h` only needs to agree modulo `y^{K-1}`. -/
theorem subst_stable' {m h m' h' : PowerSeries ℂ} {K : ℕ} (hK : 1 ≤ K)
    (hm : PowerSeries.X ^ K ∣ m - m') (hh : PowerSeries.X ^ (K - 1) ∣ h - h') :
    Low (subst m h - subst m' h') K := by
  intro j hj
  rw [cf_sub, cf_subst, cf_subst, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [← cf_sub, substTerm_sub, cf_smul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, mul_one]
    rw [(low_ofLS_psLS_of_dvd hm) j (by push_cast; omega), smul_zero]
  · have hm' : PowerSeries.X ^ (K - 1) ∣ m - m' := (pow_dvd_pow _ (by omega)).trans hm
    have hl := (low_ofLS_psLS_of_dvd (X_pow_dvd_sub_mul_pow hm' hh n)).mul (low_dX_pow n)
    rw [hl j (by push_cast; omega), smul_zero]

section limit

variable (Ω : SX)
  (hstep : ∀ (k : ℕ) (m h : PowerSeries ℂ), PowerSeries.constantCoeff m = 1 →
    Low (Ω - subst m h) (k + 1) →
    ∃ αβ : ℂ × ℂ, Low (Ω - subst (pertM m (k + 1) αβ.2) (pertH h (k + 1) αβ.1)) (k + 2))
  (h1 : Low (Ω - 1) 1)

theorem low_subst_one_zero_sub (h1 : Low (Ω - 1) 1) : Low (Ω - subst 1 0) 1 := by
  have := (low_subst_sub_one 1 0 (map_one _))
  have h2 : Ω - subst 1 0 = (Ω - 1) - (subst 1 0 - 1) := by abel
  rw [h2]; exact h1.add this.neg |>.mono le_rfl |> fun h => by simpa [sub_eq_add_neg] using h

/-- The approximating sequence. -/
noncomputable def approxSeq : (n : ℕ) → {p : PowerSeries ℂ × PowerSeries ℂ //
    PowerSeries.constantCoeff p.1 = 1 ∧ Low (Ω - subst p.1 p.2) (n + 1)}
  | 0 => ⟨(1, 0), map_one _, low_subst_one_zero_sub Ω h1⟩
  | n + 1 =>
    let q := approxSeq n
    let αβ := Classical.choose (hstep n q.1.1 q.1.2 q.2.1 q.2.2)
    ⟨(pertM q.1.1 (n + 1) αβ.2, pertH q.1.2 (n + 1) αβ.1), by
      refine ⟨?_, Classical.choose_spec (hstep n q.1.1 q.1.2 q.2.1 q.2.2)⟩
      simp only [pertM, map_add, map_mul, map_pow, PowerSeries.constantCoeff_X,
        PowerSeries.constantCoeff_C, q.2.1]
      simp⟩

theorem approxSeq_succ_m (n : ℕ) : PowerSeries.X ^ (n + 1) ∣
    (approxSeq Ω hstep h1 (n + 1)).1.1 - (approxSeq Ω hstep h1 n).1.1 := by
  show PowerSeries.X ^ (n + 1) ∣ pertM _ (n + 1) _ - _
  rw [pertM, add_sub_cancel_left]; exact dvd_mul_left _ _

theorem approxSeq_succ_h (n : ℕ) : PowerSeries.X ^ n ∣
    (approxSeq Ω hstep h1 (n + 1)).1.2 - (approxSeq Ω hstep h1 n).1.2 := by
  show PowerSeries.X ^ n ∣ pertH _ (n + 1) _ - _
  rw [pertH, add_sub_cancel_left, Nat.add_sub_cancel]; exact dvd_mul_left _ _

theorem approxSeq_m (i j : ℕ) (hij : i ≤ j) : PowerSeries.X ^ (i + 1) ∣
    (approxSeq Ω hstep h1 j).1.1 - (approxSeq Ω hstep h1 i).1.1 := by
  induction j, hij using Nat.le_induction with
  | base => rw [sub_self]; exact dvd_zero _
  | succ j hij ih =>
    have := approxSeq_succ_m Ω hstep h1 j
    rw [show (approxSeq Ω hstep h1 (j + 1)).1.1 - (approxSeq Ω hstep h1 i).1.1 =
      ((approxSeq Ω hstep h1 (j + 1)).1.1 - (approxSeq Ω hstep h1 j).1.1) +
      ((approxSeq Ω hstep h1 j).1.1 - (approxSeq Ω hstep h1 i).1.1) by ring]
    exact dvd_add ((pow_dvd_pow _ (by omega)).trans this) ih

theorem approxSeq_h (i j : ℕ) (hij : i ≤ j) : PowerSeries.X ^ i ∣
    (approxSeq Ω hstep h1 j).1.2 - (approxSeq Ω hstep h1 i).1.2 := by
  induction j, hij using Nat.le_induction with
  | base => rw [sub_self]; exact dvd_zero _
  | succ j hij ih =>
    have := approxSeq_succ_h Ω hstep h1 j
    rw [show (approxSeq Ω hstep h1 (j + 1)).1.2 - (approxSeq Ω hstep h1 i).1.2 =
      ((approxSeq Ω hstep h1 (j + 1)).1.2 - (approxSeq Ω hstep h1 j).1.2) +
      ((approxSeq Ω hstep h1 j).1.2 - (approxSeq Ω hstep h1 i).1.2) by ring]
    exact dvd_add ((pow_dvd_pow _ hij).trans this) ih

theorem coeff_eq_of_X_pow_dvd {p q : PowerSeries ℂ} {K : ℕ} (h : PowerSeries.X ^ K ∣ p - q)
    {n : ℕ} (hn : n < K) : PowerSeries.coeff n p = PowerSeries.coeff n q := by
  have := PowerSeries.X_pow_dvd_iff.1 h n hn
  rwa [map_sub, sub_eq_zero] at this

include hstep h1 in
/-- **The limit**: `Ω` is a substitution. -/
theorem subst_limit : ∃ m h : PowerSeries ℂ, PowerSeries.constantCoeff m = 1 ∧ Ω = subst m h := by
  set S := approxSeq Ω hstep h1
  let mL : PowerSeries ℂ := PowerSeries.mk fun n => PowerSeries.coeff n (S n).1.1
  let hL : PowerSeries ℂ := PowerSeries.mk fun n => PowerSeries.coeff n (S (n + 1)).1.2
  have hm : ∀ K, PowerSeries.X ^ (K + 1) ∣ mL - (S K).1.1 := fun K => by
    refine PowerSeries.X_pow_dvd_iff.2 fun n hn => ?_
    rw [map_sub, sub_eq_zero, PowerSeries.coeff_mk]
    exact (coeff_eq_of_X_pow_dvd (approxSeq_m Ω hstep h1 n K (by omega)) (by omega)).symm
  have hh : ∀ K, PowerSeries.X ^ K ∣ hL - (S K).1.2 := fun K => by
    refine PowerSeries.X_pow_dvd_iff.2 fun n hn => ?_
    rw [map_sub, sub_eq_zero, PowerSeries.coeff_mk]
    exact (coeff_eq_of_X_pow_dvd (approxSeq_h Ω hstep h1 (n + 1) K (by omega)) (by omega)).symm
  refine ⟨mL, hL, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (S 0).2.1
  · ext j
    obtain ⟨K, hK⟩ : ∃ K : ℕ, j < K + 1 := ⟨j.toNat, by omega⟩
    have hst := subst_stable' (K := K + 1) (by omega) (hm K) (by simpa using hh K)
    have h2 := (S K).2.2 j hK
    have h3 := hst j (by push_cast; omega)
    rw [cf_sub] at h2 h3
    linear_combination h2 - h3

end limit

end DC1.H1Skew
