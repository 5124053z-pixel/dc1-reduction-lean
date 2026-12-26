import DC1.Found.API

/-!
# Top coefficients at `t = ∞` of rational functions

For `c ∈ ℂ(t)` and `k ∈ ℤ`, `topC k c` is the coefficient of `t^k` in the expansion of `c` at
`t = ∞` provided `deg c ≤ k` (it is `lcInf c` if `deg c = k` and `0` if `deg c < k`).
It is additive and multiplicative under degree bounds.
-/

noncomputable section

namespace DC1.GGV

open Polynomial DC1.Found
open scoped nonZeroDivisors

/-- `t ∈ ℂ(t)`. -/
abbrev tK : Kt := algebraMap ℂ[X] Kt X

theorem tK_ne_zero : tK ≠ 0 := algebraMap_ne_zero X_ne_zero

/-- `t^k`, `k ∈ ℤ`. -/
def tpow (k : ℤ) : Kt := tK ^ k

theorem tpow_ne_zero (k : ℤ) : tpow k ≠ 0 := zpow_ne_zero k tK_ne_zero

theorem tpow_add (k l : ℤ) : tpow (k + l) = tpow k * tpow l := zpow_add₀ tK_ne_zero k l

theorem tpow_natCast (n : ℕ) : tpow n = algebraMap ℂ[X] Kt (X ^ n) := by
  rw [tpow, zpow_natCast, map_pow]

/-- The leading coefficient at `∞` (the leading coefficient of the numerator; the denominator
is monic). -/
def lcInf (c : Kt) : ℂ := (toRat c).num.leadingCoeff

theorem toRat_algebraMap (p : ℂ[X]) : toRat (algebraMap ℂ[X] Kt p) = algebraMap ℂ[X] (RatFunc ℂ) p :=
  AlgEquiv.commutes toRat p

theorem lcInf_frac {p q : ℂ[X]} (hq : q ≠ 0) :
    lcInf (algebraMap ℂ[X] Kt p / algebraMap ℂ[X] Kt q) = p.leadingCoeff / q.leadingCoeff := by
  set x := toRat (algebraMap ℂ[X] Kt p / algebraMap ℂ[X] Kt q)
  have inj := IsFractionRing.injective ℂ[X] (RatFunc ℂ)
  have hx : x = algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q := by
    simp only [x, map_div₀, toRat_algebraMap]
  have hq' : algebraMap ℂ[X] (RatFunc ℂ) q ≠ 0 := (map_ne_zero_iff _ inj).mpr hq
  have hd : algebraMap ℂ[X] (RatFunc ℂ) x.denom ≠ 0 :=
    (map_ne_zero_iff _ inj).mpr x.denom_ne_zero
  have h1 : algebraMap ℂ[X] (RatFunc ℂ) x.num / algebraMap ℂ[X] (RatFunc ℂ) x.denom =
      algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q := by
    rw [RatFunc.num_div_denom]; exact hx
  rw [div_eq_div_iff hd hq', ← map_mul, ← map_mul] at h1
  have h2 := congrArg Polynomial.leadingCoeff (inj h1)
  rw [leadingCoeff_mul, leadingCoeff_mul, (RatFunc.monic_denom x).leadingCoeff, mul_one] at h2
  have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  rw [lcInf, eq_div_iff hlq]
  exact h2

theorem lcInf_ne_zero {c : Kt} (hc : c ≠ 0) : lcInf c ≠ 0 := by
  rw [lcInf, Ne, leadingCoeff_eq_zero, RatFunc.num_eq_zero_iff]
  exact toRat_ne_zero hc

/-- `deg c ≤ k` (or `c = 0`). -/
def DegLe (k : ℤ) (c : Kt) : Prop := c = 0 ∨ intDeg c ≤ k

theorem degLe_zero (k : ℤ) : DegLe k 0 := Or.inl rfl

theorem DegLe.mono {k l : ℤ} {c : Kt} (h : DegLe k c) (hkl : k ≤ l) : DegLe l c :=
  h.imp id fun h => h.trans hkl

theorem DegLe.add {k : ℤ} {c d : Kt} (hc : DegLe k c) (hd : DegLe k d) : DegLe k (c + d) := by
  rcases hc with rfl | hc
  · rwa [zero_add]
  rcases hd with rfl | hd
  · rw [add_zero]; exact Or.inr hc
  by_cases hd0 : d = 0
  · rw [hd0, add_zero]; exact Or.inr hc
  by_cases hcd : c + d = 0
  · exact Or.inl hcd
  exact Or.inr ((intDeg_add_le' hd0 hcd).trans (max_le hc hd))

theorem DegLe.neg {k : ℤ} {c : Kt} (hc : DegLe k c) : DegLe k (-c) := by
  rcases hc with rfl | hc
  · rw [neg_zero]; exact degLe_zero k
  · exact Or.inr (by rwa [intDeg_neg'])

theorem DegLe.mul {k l : ℤ} {c d : Kt} (hc : DegLe k c) (hd : DegLe l d) : DegLe (k + l) (c * d) := by
  rcases hc with rfl | hc
  · rw [zero_mul]; exact degLe_zero _
  rcases hd with rfl | hd
  · rw [mul_zero]; exact degLe_zero _
  by_cases hc0 : c = 0
  · rw [hc0, zero_mul]; exact degLe_zero _
  by_cases hd0 : d = 0
  · rw [hd0, mul_zero]; exact degLe_zero _
  exact Or.inr (by rw [intDeg_mul hc0 hd0]; omega)

theorem degLe_self (c : Kt) : DegLe (intDeg c) c := Or.inr le_rfl

open Classical in
/-- The coefficient of `t^k` at `∞`, valid when `deg c ≤ k`. -/
def topC (k : ℤ) (c : Kt) : ℂ := if c ≠ 0 ∧ intDeg c = k then lcInf c else 0

theorem topC_zero (k : ℤ) : topC k 0 = 0 := by simp [topC]

theorem topC_self {c : Kt} (hc : c ≠ 0) : topC (intDeg c) c = lcInf c := by
  simp [topC, hc]

theorem topC_of_ne {k : ℤ} {c : Kt} (h : intDeg c ≠ k) : topC k c = 0 := by
  simp [topC, h]

theorem topC_ne_zero_iff {k : ℤ} {c : Kt} : topC k c ≠ 0 ↔ c ≠ 0 ∧ intDeg c = k := by
  constructor
  · intro h
    by_contra h'
    exact h (by simp only [topC, ite_eq_right_iff.mpr (fun h2 => absurd h2 h')])
  · rintro ⟨h1, h2⟩
    rw [← h2, topC_self h1]; exact lcInf_ne_zero h1

theorem topC_frac {p q : ℂ[X]} (hq : q ≠ 0) {n : ℕ} (hp : p.natDegree ≤ n) {k : ℤ}
    (hk : k = (n : ℤ) - q.natDegree) :
    topC k (algebraMap ℂ[X] Kt p / algebraMap ℂ[X] Kt q) = p.coeff n / q.leadingCoeff := by
  by_cases hp0 : p = 0
  · simp [hp0, topC_zero]
  have hc : algebraMap ℂ[X] Kt p / algebraMap ℂ[X] Kt q ≠ 0 :=
    div_ne_zero (algebraMap_ne_zero hp0) (algebraMap_ne_zero hq)
  have hdeg := intDeg_frac hp0 hq
  rcases eq_or_lt_of_le hp with h | h
  · rw [hk, ← h, ← hdeg, topC_self hc, lcInf_frac hq]; rfl
  · rw [topC_of_ne (by rw [hdeg, hk]; omega), coeff_eq_zero_of_natDegree_lt h, zero_div]

/-- A rational function as a fraction with a prescribed denominator multiple. -/
theorem exists_frac_mul (c : Kt) (q₀ : ℂ[X]) (hq₀ : q₀ ≠ 0) :
    ∃ p q : ℂ[X], q ≠ 0 ∧ q₀ ∣ q ∧ c = algebraMap ℂ[X] Kt p / algebraMap ℂ[X] Kt q := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) c
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  refine ⟨p * q₀, q * q₀, mul_ne_zero hq0 hq₀, dvd_mul_left _ _, ?_⟩
  rw [map_mul, map_mul, mul_div_mul_right _ _ (algebraMap_ne_zero hq₀)]

theorem exists_frac_two (c d : Kt) :
    ∃ p p' q : ℂ[X], q ≠ 0 ∧ c = algebraMap ℂ[X] Kt p / algebraMap ℂ[X] Kt q ∧
      d = algebraMap ℂ[X] Kt p' / algebraMap ℂ[X] Kt q := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) c
  obtain ⟨p', q', hq', rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) d
  have h0 := nonZeroDivisors.ne_zero hq
  have h0' := nonZeroDivisors.ne_zero hq'
  refine ⟨p * q', p' * q, q * q', mul_ne_zero h0 h0', ?_, ?_⟩
  · rw [map_mul, map_mul, mul_div_mul_right _ _ (algebraMap_ne_zero h0')]
  · rw [map_mul, map_mul, mul_comm (algebraMap ℂ[X] Kt q), mul_div_mul_right _ _ (algebraMap_ne_zero h0)]

/-- From `deg (p/q) ≤ k` get the index `n = k + deg q`. -/
theorem natDegree_le_of_degLe {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0) {k : ℤ}
    (h : DegLe k (algebraMap ℂ[X] Kt p / algebraMap ℂ[X] Kt q)) :
    (p.natDegree : ℤ) ≤ k + q.natDegree := by
  rcases h with h | h
  · exact absurd h (div_ne_zero (algebraMap_ne_zero hp) (algebraMap_ne_zero hq))
  · rw [intDeg_frac hp hq] at h; omega

theorem topC_add {k : ℤ} {c d : Kt} (hc : DegLe k c) (hd : DegLe k d) :
    topC k (c + d) = topC k c + topC k d := by
  by_cases hc0 : c = 0
  · rw [hc0, zero_add, topC_zero, zero_add]
  by_cases hd0 : d = 0
  · rw [hd0, add_zero, topC_zero, add_zero]
  obtain ⟨p, p', q, hq, rfl, rfl⟩ := exists_frac_two c d
  have hp : p ≠ 0 := by rintro rfl; simp at hc0
  have hp' : p' ≠ 0 := by rintro rfl; simp at hd0
  have h1 := natDegree_le_of_degLe hp hq hc
  have h2 := natDegree_le_of_degLe hp' hq hd
  set n := (k + q.natDegree).toNat
  have hn : (n : ℤ) = k + q.natDegree := Int.toNat_of_nonneg (by omega)
  have hk : k = (n : ℤ) - q.natDegree := by omega
  rw [← add_div, ← map_add, topC_frac hq ((natDegree_add_le p p').trans (max_le (by omega) (by omega))) hk,
    topC_frac hq (n := n) (by omega) hk, topC_frac hq (n := n) (by omega) hk, coeff_add, add_div]

theorem coeff_mul_of_le' {p q : ℂ[X]} {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [coeff_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    simp only at hab ⊢
    rcases lt_or_ge m a with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (p := p) (by omega), zero_mul]
    · have : n < b := by
        rcases lt_or_ge n b with h' | h'
        · exact h'
        · exfalso; apply hne; ext <;> simp <;> omega
      rw [coeff_eq_zero_of_natDegree_lt (p := q) (by omega), mul_zero]
  · intro h; simp at h

theorem topC_mul {k l : ℤ} {c d : Kt} (hc : DegLe k c) (hd : DegLe l d) :
    topC (k + l) (c * d) = topC k c * topC l d := by
  by_cases hc0 : c = 0
  · rw [hc0, zero_mul, topC_zero, topC_zero, zero_mul]
  by_cases hd0 : d = 0
  · rw [hd0, mul_zero, topC_zero, topC_zero, mul_zero]
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) c
  obtain ⟨p', q', hq', rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) d
  have hq0 := nonZeroDivisors.ne_zero hq
  have hq0' := nonZeroDivisors.ne_zero hq'
  have hp : p ≠ 0 := by rintro rfl; simp at hc0
  have hp' : p' ≠ 0 := by rintro rfl; simp at hd0
  have h1 := natDegree_le_of_degLe hp hq0 hc
  have h2 := natDegree_le_of_degLe hp' hq0' hd
  set n := (k + q.natDegree).toNat
  set n' := (l + q'.natDegree).toNat
  have hn : (n : ℤ) = k + q.natDegree := Int.toNat_of_nonneg (by omega)
  have hn' : (n' : ℤ) = l + q'.natDegree := Int.toNat_of_nonneg (by omega)
  have e : algebraMap ℂ[X] Kt p / algebraMap ℂ[X] Kt q * (algebraMap ℂ[X] Kt p' / algebraMap ℂ[X] Kt q')
      = algebraMap ℂ[X] Kt (p * p') / algebraMap ℂ[X] Kt (q * q') := by
    rw [map_mul, map_mul, div_mul_div_comm]
  have hpn : p.natDegree ≤ n := by omega
  have hpn' : p'.natDegree ≤ n' := by omega
  rw [e, topC_frac (mul_ne_zero hq0 hq0') (natDegree_mul_le.trans (Nat.add_le_add hpn hpn'))
      (by rw [natDegree_mul hq0 hq0']; push_cast; omega),
    topC_frac hq0 hpn (by omega), topC_frac hq0' hpn' (by omega),
    coeff_mul_of_le' hpn hpn', leadingCoeff_mul]
  field_simp

theorem lcInf_mul {c d : Kt} (hc : c ≠ 0) (hd : d ≠ 0) : lcInf (c * d) = lcInf c * lcInf d := by
  rw [← topC_self hc, ← topC_self hd, ← topC_mul (degLe_self c) (degLe_self d),
    ← intDeg_mul hc hd, topC_self (mul_ne_zero hc hd)]

theorem topC_neg (k : ℤ) (c : Kt) : topC k (-c) = -topC k c := by
  by_cases h : DegLe k c
  · have := topC_add h h.neg
    rw [add_neg_cancel, topC_zero] at this
    linear_combination -this
  · have hc : c ≠ 0 := fun h0 => h (Or.inl h0)
    have hk : intDeg c ≠ k := fun e => h (Or.inr e.le)
    rw [topC_of_ne hk, topC_of_ne (by rwa [intDeg_neg']), neg_zero]

theorem topC_sum {ι : Type*} (s : Finset ι) (k : ℤ) (f : ι → Kt) (hf : ∀ i ∈ s, DegLe k (f i)) :
    topC k (∑ i ∈ s, f i) = ∑ i ∈ s, topC k (f i) ∧ DegLe k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [topC_zero, degLe_zero]
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, topC_add ha' h2, h1]
    exact ⟨rfl, ha'.add h2⟩

theorem topC_poly {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    topC n (algebraMap ℂ[X] Kt p) = p.coeff n := by
  have := topC_frac (p := p) one_ne_zero hp (k := n) (by simp)
  rwa [map_one, div_one, leadingCoeff_one, div_one] at this

theorem degLe_poly (p : ℂ[X]) : DegLe p.natDegree (algebraMap ℂ[X] Kt p) := by
  by_cases hp : p = 0
  · rw [hp, map_zero]; exact degLe_zero _
  · refine Or.inr ?_
    rw [intDeg, toRat_algebraMap, RatFunc.intDegree_polynomial]

theorem intDeg_tpow (k : ℤ) : intDeg (tpow k) = k := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [tpow_natCast, intDeg, toRat_algebraMap, RatFunc.intDegree_polynomial, natDegree_X_pow]
  · rw [intDeg, tpow, zpow_neg, zpow_natCast, map_inv₀, RatFunc.intDegree_inv, map_pow,
      toRat_algebraMap, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]

theorem lcInf_tpow (k : ℤ) : lcInf (tpow k) = 1 := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [tpow_natCast, ← div_one (algebraMap ℂ[X] Kt _), ← map_one (algebraMap ℂ[X] Kt),
      lcInf_frac one_ne_zero, leadingCoeff_X_pow, leadingCoeff_one, div_one]
  · rw [tpow, zpow_neg, zpow_natCast, ← map_pow, ← one_div, ← map_one (algebraMap ℂ[X] Kt),
      lcInf_frac (pow_ne_zero _ X_ne_zero), leadingCoeff_X_pow, leadingCoeff_one, div_one]

theorem topC_tpow (k : ℤ) : topC k (tpow k) = 1 := by
  have := topC_self (tpow_ne_zero k)
  rwa [intDeg_tpow, lcInf_tpow] at this

theorem degLe_tpow (k : ℤ) : DegLe k (tpow k) := Or.inr (intDeg_tpow k).le

theorem algebraMap_C_eq (a : ℂ) : algebraMap ℂ Kt a = algebraMap ℂ[X] Kt (C a) := by
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_eq]

theorem intDeg_algebraMap_C (a : ℂ) : intDeg (algebraMap ℂ Kt a) = 0 := by
  rw [algebraMap_C_eq, intDeg, toRat_algebraMap, RatFunc.intDegree_polynomial, natDegree_C]; rfl

theorem topC_C (a : ℂ) : topC 0 (algebraMap ℂ Kt a) = a := by
  have := topC_poly (p := C a) (n := 0) (by simp)
  rwa [← algebraMap_C_eq, coeff_C_zero] at this

theorem degLe_C (a : ℂ) : DegLe 0 (algebraMap ℂ Kt a) := by
  by_cases ha : a = 0
  · rw [ha, map_zero]; exact degLe_zero 0
  · exact Or.inr (intDeg_algebraMap_C a).le

theorem topC_smul (k : ℤ) (a : ℂ) (c : Kt) : topC k (algebraMap ℂ Kt a * c) = a * topC k c := by
  by_cases h : DegLe k c
  · have := topC_mul (degLe_C a) h
    rwa [zero_add, topC_C] at this
  · have hc : c ≠ 0 := fun h0 => h (Or.inl h0)
    by_cases ha : a = 0
    · rw [ha, map_zero, zero_mul, topC_zero, zero_mul]
    have h0 : algebraMap ℂ Kt a ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap ℂ Kt).injective]; exact ha
    have hk : intDeg c ≠ k := fun e => h (Or.inr e.le)
    rw [topC_of_ne hk, topC_of_ne (by rwa [intDeg_mul h0 hc, intDeg_algebraMap_C, zero_add]),
      mul_zero]

end DC1.GGV
