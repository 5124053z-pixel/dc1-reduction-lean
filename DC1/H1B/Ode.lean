import DC1.H1B.Subst

/-!
# Order preservation of `psi`, the exponential, `ℓ`-th roots of units of `ℂ[[ξ]]`
-/

noncomputable section

namespace DC1.H1B

open DC1 DC1.HalfInt DC1.H1Band

theorem exists_coe_of_mem {u : LS} (h0 : u ∈ ballLS 0) :
    ∃ p : PowerSeries ℂ, HahnSeries.ofPowerSeries ℤ ℂ p = u := by
  refine ⟨PowerSeries.mk fun n => u.coeff n, ?_⟩
  ext i
  rw [PowerSeries.coeff_coe]
  split_ifs with hi
  · exact (h0 i hi).symm
  · rw [PowerSeries.coeff_mk]; congr 1; omega

theorem C_mem_ballLS (c : ℂ) : (HahnSeries.C c : LS) ∈ ballLS 0 := by
  rw [HahnSeries.C_apply]; exact single_mem_ballLS le_rfl c

theorem pow_mem_ball0 {u : LS} (h : u ∈ ballLS 0) (n : ℕ) : u ^ n ∈ ballLS 0 := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_ballLS
  | succ k ih => rw [pow_succ]; have := mul_mem_ballLS ih h; rwa [zero_add] at this

theorem coeff0_pow {u : LS} (h : u ∈ ballLS 0) (n : ℕ) : (u ^ n).coeff 0 = u.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, IsU0.coeff_mul (pow_mem_ball0 h n) h, ih, pow_succ]

theorem order_zpow {w : LS} (hw0 : w ≠ 0) (k : ℤ) : (w ^ k).order = k * w.order := by
  have hnat : ∀ n : ℕ, (w ^ n).order = n * w.order := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, HahnSeries.order_mul (pow_ne_zero _ hw0) hw0, ih]; push_cast; ring
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, hnat]
  · have h := HahnSeries.order_mul (zpow_ne_zero (-(n : ℤ)) hw0) (pow_ne_zero n hw0)
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hw0), HahnSeries.order_one,
      hnat] at h
    rw [zpow_neg, zpow_natCast]; linarith

section
variable {w : LS} (hw : w ∈ ballLS 1) (hw0 : w ≠ 0)

theorem isU0_psi {u : LS} (hu : IsU0 u) : IsU0 (psi w hw hw0 u) := by
  obtain ⟨p, rfl⟩ := exists_coe_of_mem hu.1
  refine ⟨psi_mem_ballLS (N := 0) hw hw0 hu.1, ?_⟩
  rw [psi_coe, PowerSeries.coeff_heval_zero]
  have := hu.2
  rw [PowerSeries.coeff_coe, if_neg (lt_irrefl 0)] at this
  simpa using this

/-- `psi` preserves the order when `w'(0) ≠ 0`. -/
theorem psi_mem_ballLS_iff (hw1 : w.coeff 1 ≠ 0) (n : ℤ) (v : LS) :
    psi w hw hw0 v ∈ ballLS n ↔ v ∈ ballLS n := by
  by_cases hv : v = 0
  · rw [hv, map_zero]
  have hword : w.order = 1 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hw1) ((mem_ballLS_iff hw0).1 hw)
  set k := v.order
  set u : LS := HahnSeries.single (-k) 1 * v
  have hsk : (HahnSeries.single k (1 : ℂ) : LS) * HahnSeries.single (-k) 1 = 1 := by
    rw [HahnSeries.single_mul_single]; simp
  have hvu : v = HahnSeries.single k 1 * u := by
    simp only [u]; rw [← mul_assoc, hsk, one_mul]
  have hu : IsU0 u := by
    rw [isU0_iff]
    have hs : (HahnSeries.single (-k) (1 : ℂ) : LS) ≠ 0 := by simp
    refine ⟨mul_ne_zero hs hv, ?_⟩
    rw [HahnSeries.order_mul hs hv, HahnSeries.order_single one_ne_zero]; simp [k]
  have hpu := isU0_psi hw hw0 hu
  have hpv : psi w hw hw0 v = w ^ k * psi w hw hw0 u := by
    rw [hvu, map_mul, psi_single, map_one, one_mul]
  have hne : psi w hw hw0 v ≠ 0 := by
    rw [hpv]; exact mul_ne_zero (zpow_ne_zero _ hw0) hpu.ne_zero
  rw [mem_ballLS_iff hne, mem_ballLS_iff hv, hpv,
    HahnSeries.order_mul (zpow_ne_zero _ hw0) hpu.ne_zero, order_zpow hw0, hword, hpu.order]
  simp [k]

end

theorem dLS_coe (f : PowerSeries ℂ) :
    dLS (HahnSeries.ofPowerSeries ℤ ℂ f) =
      HahnSeries.ofPowerSeries ℤ ℂ ((PowerSeries.derivative (R := ℂ)) f) := by
  ext m
  rw [dLS_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  by_cases hm : m < 0
  · rw [if_pos hm]
    by_cases hm1 : m + 1 < 0
    · rw [if_pos hm1, mul_zero]
    · have : m = -1 := by omega
      subst this; norm_num
  · rw [if_neg hm, if_neg (by omega), PowerSeries.coeff_derivative]
    have : (m + 1).natAbs = m.natAbs + 1 := by omega
    rw [this]
    have : ((m.natAbs : ℕ) : ℂ) = (m : ℂ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
    push_cast; rw [this]; ring

theorem dLS_C (c : ℂ) : dLS (HahnSeries.C c) = 0 := by
  rw [HahnSeries.C_apply, dLS_single]; simp

/-- The exponential: `E ∈ ℂ[[ξ]]`, `E(0) = 1`, `E' = q E`. -/
theorem exists_exp {q : LS} (hq : q ∈ ballLS 0) :
    ∃ E : LS, E ∈ ballLS 0 ∧ E.coeff 0 = 1 ∧ dLS E = q * E := by
  obtain ⟨p, rfl⟩ := exists_coe_of_mem hq
  set P : PowerSeries ℂ := PowerSeries.mk fun n => if n = 0 then 0 else PowerSeries.coeff (n - 1) p / n
  set Q : LS := HahnSeries.ofPowerSeries ℤ ℂ P
  have hQd : dLS Q = HahnSeries.ofPowerSeries ℤ ℂ p := by
    simp only [Q]; rw [dLS_coe]; congr 1
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, if_neg (by omega),
      Nat.add_sub_cancel]
    have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast; field_simp
  have hQ1 : Q ∈ ballLS 1 := by
    intro m hm
    simp only [Q]; rw [PowerSeries.coeff_coe]
    split_ifs with h
    · rfl
    · rw [PowerSeries.coeff_mk, if_pos (by omega)]
  by_cases hQ0 : Q = 0
  · refine ⟨1, one_mem_ballLS, by simp, ?_⟩
    rw [← hQd, hQ0, map_zero, zero_mul, dLS_one]
  set E := psi Q hQ1 hQ0 (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.exp ℂ))
  refine ⟨E, psi_mem_ballLS (N := 0) hQ1 hQ0 (fun m hm => ?_), ?_, ?_⟩
  · rw [PowerSeries.coeff_coe, if_pos (by exact_mod_cast hm)]
  · simp only [E]; rw [psi_coe, PowerSeries.coeff_heval_zero, PowerSeries.constantCoeff_exp]
  · simp only [E]; rw [dLS_psi, hQd, dLS_coe, PowerSeries.derivative_exp]

/-- `ℓ`-th roots of units of `ℂ[[ξ]]`. -/
theorem exists_root {u : LS} (hu : IsU0 u) {l : ℕ} (hl : 0 < l) : ∃ y : LS, IsU0 y ∧ y ^ l = u := by
  have hl' : (l : LS) ≠ 0 := by
    rw [← map_natCast (HahnSeries.C (Γ := ℤ) (R := ℂ)) l]
    exact HahnSeries.C_ne_zero ((Nat.cast_ne_zero (R := ℂ)).2 hl.ne')
  have hu0 := hu.ne_zero
  set q : LS := (l : LS)⁻¹ * (dLS u * u⁻¹)
  have hq : q ∈ ballLS 0 := by
    have h1 : (l : LS)⁻¹ ∈ ballLS 0 := by
      rw [← map_natCast (HahnSeries.C (Γ := ℤ) (R := ℂ)) l, ← map_inv₀]; exact C_mem_ballLS _
    have := mul_mem_ballLS h1 (mul_mem_ballLS (dLS_mem_ballLS_zero hu.1) hu.inv.1)
    simpa using this
  obtain ⟨E, hE0, hE1, hEd⟩ := exists_exp hq
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (u.coeff 0) hl
  set y : LS := HahnSeries.C c * E
  have hy0 : y ∈ ballLS 0 := by
    have := mul_mem_ballLS (C_mem_ballLS c) hE0; rwa [zero_add] at this
  have hyc : y.coeff 0 = c := by
    rw [IsU0.coeff_mul (C_mem_ballLS c) hE0, hE1, HahnSeries.C_apply, HahnSeries.coeff_single,
      if_pos rfl, mul_one]
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [zero_pow hl.ne'] at hc; exact hu.2 hc.symm
  have hyd : dLS y = q * y := by
    simp only [y]; rw [dLS_mul, dLS_C, hEd]; ring
  set f : LS := y ^ l * u⁻¹
  have hfd : dLS f = 0 := by
    simp only [f]
    rw [dLS_mul, dLS_inv hu0, dLS_pow, hyd]
    simp only [q]
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    field_simp
    ring
  have hf0 : f ∈ ballLS 0 := by
    have := mul_mem_ballLS ((IsU0.pow ⟨hy0, by rw [hyc]; exact hc0⟩ l).1) hu.inv.1
    rwa [zero_add] at this
  have hinv : u⁻¹.coeff 0 = (u.coeff 0)⁻¹ := by
    have h := IsU0.coeff_mul hu.1 hu.inv.1
    rw [mul_inv_cancel₀ hu0] at h
    exact eq_inv_of_mul_eq_one_right (h.symm.trans (by simp))
  have hfc : f.coeff 0 = 1 := by
    simp only [f]
    rw [IsU0.coeff_mul ((IsU0.pow ⟨hy0, by rw [hyc]; exact hc0⟩ l).1) hu.inv.1, coeff0_pow hy0,
      hyc, hc, hinv, mul_inv_cancel₀ hu.2]
  have hf1 : f = 1 := by
    rw [eq_C_of_dLS_eq_zero hf0 hfd, hfc, map_one]
  refine ⟨y, ⟨hy0, by rw [hyc]; exact hc0⟩, ?_⟩
  have : y ^ l * u⁻¹ * u = u := by rw [show y ^ l * u⁻¹ = f from rfl, hf1, one_mul]
  rwa [mul_assoc, inv_mul_cancel₀ hu0, mul_one] at this

end DC1.H1B
