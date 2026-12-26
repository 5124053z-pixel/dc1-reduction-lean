import DC1.H1B.LSBasic

/-!
# Substitution `ξ ↦ w` on `ℂ((ξ))` (`w ≠ 0` of positive order)

`psi w : ℂ((ξ)) →+* ℂ((ξ))`, `u(ξ) ↦ u(w)`; it maps `ξ^N ℂ[[ξ]]` into itself (`N ≥ 0`),
satisfies the chain rule `∂ (u ∘ w) = w' · (u' ∘ w)`, and preserves the order if `w'(0) ≠ 0`.
-/

noncomputable section

namespace DC1.H1B

open DC1 DC1.HalfInt DC1.H1Band

theorem orderTop_pos_of_mem {w : LS} (hw : w ∈ ballLS 1) : 0 < w.orderTop := by
  by_cases h0 : w = 0
  · rw [h0, HahnSeries.orderTop_zero]; exact WithTop.coe_lt_top 0
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0]
  have := (mem_ballLS_iff h0).1 hw
  exact_mod_cast (show (0 : ℤ) < w.order by omega)

theorem pow_mem_ballLS {w : LS} (hw : w ∈ ballLS 1) (n : ℕ) : w ^ n ∈ ballLS n := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_ballLS
  | succ n ih =>
    rw [pow_succ]; have := mul_mem_ballLS ih hw; push_cast; exact this

theorem coeff_heval' {w : LS} (hw : w ∈ ballLS 1) (p : PowerSeries ℂ) (g : ℤ) :
    (PowerSeries.heval w p).coeff g = ∑ᶠ n : ℕ, PowerSeries.coeff n p * (w ^ n).coeff g := by
  rw [PowerSeries.coeff_heval]
  congr 1; funext n
  simp [HahnSeries.SummableFamily.powers_of_orderTop_pos (orderTop_pos_of_mem hw)]

theorem heval_mem_ballLS {w : LS} (hw : w ∈ ballLS 1) {p : PowerSeries ℂ} {N : ℕ}
    (hp : ∀ n < N, PowerSeries.coeff n p = 0) : PowerSeries.heval w p ∈ ballLS N := by
  intro g hg
  rw [coeff_heval' hw]
  refine finsum_eq_zero_of_forall_eq_zero fun n => ?_
  by_cases hn : n < N
  · rw [hp n hn, zero_mul]
  · rw [pow_mem_ballLS hw n g (by omega), mul_zero]

/-- `p ↦ p(w)` as a ring hom (avoids the `Algebra ℂ LS` diamond of `heval`). -/
def hevR (w : LS) : PowerSeries ℂ →+* LS :=
  RingHomClass.toRingHom (PowerSeries.heval (R := ℂ) (Γ := ℤ) w)

theorem hevR_apply (w : LS) (p : PowerSeries ℂ) : hevR w p = PowerSeries.heval w p := rfl

theorem psi_units {w : LS} (hw : w ∈ ballLS 1) (hw0 : w ≠ 0) :
    ∀ y : Submonoid.powers (PowerSeries.X : PowerSeries ℂ), IsUnit (hevR w (y : PowerSeries ℂ)) := by
  rintro ⟨_, n, rfl⟩
  rw [map_pow, hevR_apply, PowerSeries.heval_X w (orderTop_pos_of_mem hw)]
  exact (IsUnit.mk0 w hw0).pow n

/-- The substitution `u(ξ) ↦ u(w)`. -/
def psi (w : LS) (hw : w ∈ ballLS 1) (hw0 : w ≠ 0) : LS →+* LS :=
  @IsLocalization.lift (PowerSeries ℂ) _ (Submonoid.powers PowerSeries.X) LS _
    (LaurentSeries.instAlgebraPowerSeries (R := ℂ)) LS _ LaurentSeries.of_powerSeries_localization
    (hevR w) (psi_units hw hw0)

variable {w : LS} (hw : w ∈ ballLS 1) (hw0 : w ≠ 0)

theorem psi_coe (p : PowerSeries ℂ) :
    psi w hw hw0 (HahnSeries.ofPowerSeries ℤ ℂ p) = PowerSeries.heval w p :=
  @IsLocalization.lift_eq (PowerSeries ℂ) _ (Submonoid.powers PowerSeries.X) LS _
    (LaurentSeries.instAlgebraPowerSeries (R := ℂ)) LS _ LaurentSeries.of_powerSeries_localization
    (hevR w) (psi_units hw hw0) p

theorem psi_C (c : ℂ) : psi w hw hw0 (HahnSeries.C c) = HahnSeries.C c := by
  rw [show (HahnSeries.C c : LS) = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c) by
    rw [HahnSeries.ofPowerSeries_C], psi_coe, PowerSeries.heval_C, ls_smul_eq, mul_one,
    HahnSeries.ofPowerSeries_C]

theorem psi_smul (c : ℂ) (u : LS) : psi w hw hw0 (c • u) = c • psi w hw hw0 u := by
  rw [ls_smul_eq, ls_smul_eq, map_mul, psi_C]

theorem psi_X : psi w hw hw0 (HahnSeries.single 1 1) = w := by
  rw [← HahnSeries.ofPowerSeries_X, psi_coe, PowerSeries.heval_X w (orderTop_pos_of_mem hw)]

theorem psi_single (n : ℤ) (c : ℂ) :
    psi w hw hw0 (HahnSeries.single n c) = HahnSeries.C c * w ^ n := by
  have hs : HahnSeries.single n c = HahnSeries.C c * (HahnSeries.single 1 1 : LS) ^ n := by
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast, HahnSeries.single_pow, HahnSeries.C_apply, HahnSeries.single_mul_single]
      simp
    · rw [zpow_neg, zpow_natCast, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
      rw [eq_mul_inv_iff_mul_eq₀ (by simp), HahnSeries.single_mul_single, HahnSeries.C_apply]
      simp
  rw [hs, map_mul, map_zpow₀, psi_C, psi_X]

theorem psi_mem_ballLS {N : ℕ} {r : LS} (hr : r ∈ ballLS N) : psi w hw hw0 r ∈ ballLS N := by
  have h0 : r ∈ ballLS 0 := ballLS_mono (by omega) hr
  set p : PowerSeries ℂ := PowerSeries.mk fun n => r.coeff n
  have hp : HahnSeries.ofPowerSeries ℤ ℂ p = r := by
    ext i
    rw [PowerSeries.coeff_coe]
    split_ifs with hi
    · exact (h0 i hi).symm
    · rw [PowerSeries.coeff_mk]; congr 1; omega
  rw [← hp, psi_coe]
  refine heval_mem_ballLS hw fun n hn => ?_
  rw [PowerSeries.coeff_mk]; exact hr n (by omega)

omit hw in
include hw0 in
theorem dLS_zpow (m : ℤ) : dLS (w ^ m) = (m : LS) * w ^ (m - 1) * dLS w := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, dLS_pow]
    rcases k with _ | k
    · simp
    · push_cast; rw [show (k : ℤ) + 1 - 1 = (k : ℤ) by ring, zpow_natCast]; try simp
  · rw [zpow_neg, zpow_natCast, dLS_inv (pow_ne_zero _ hw0), dLS_pow]
    rcases k with _ | k
    · simp
    · have e : -((k + 1 : ℕ) : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [e, zpow_neg, zpow_natCast]
      simp only [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

omit hw hw0 in
theorem truncLS_eq_sum {B N : ℤ} {v : LS} (hv : v ∈ ballLS B) :
    truncLS N v = ∑ m ∈ Finset.Ico B N, HahnSeries.single m (v.coeff m) := by
  ext k
  rw [truncLS_coeff, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_single]
  by_cases hk : k ∈ Finset.Ico B N
  · rw [Finset.sum_eq_single_of_mem k hk, if_pos rfl, if_pos (Finset.mem_Ico.1 hk).2]
    intro b _ hb; rw [if_neg (Ne.symm hb)]
  · rw [Finset.sum_eq_zero]
    swap
    · intro b hb; rw [if_neg]; rintro rfl; exact hk hb
    split_ifs with h
    · exact hv k (by by_contra h'; exact hk (Finset.mem_Ico.2 ⟨by omega, h⟩))
    · rfl

theorem chain_single (m : ℤ) (c : ℂ) :
    dLS (psi w hw hw0 (HahnSeries.single m c)) =
      dLS w * psi w hw hw0 (dLS (HahnSeries.single m c)) := by
  rw [dLS_single, psi_single, psi_single, ← ls_smul_eq, LinearMap.map_smul, dLS_zpow hw0,
    ls_smul_eq]
  rw [show (HahnSeries.C ((m : ℂ) * c) : LS) = (m : LS) * HahnSeries.C c by
    rw [map_mul, map_intCast]]
  ring

omit hw hw0 in
theorem ballLS_inter {u : LS} (h : ∀ N : ℕ, u ∈ ballLS N) : u = 0 := by
  ext m
  exact h (m + 1).toNat m (by omega)

/-- The defect of the chain rule. -/
def chainD (v : LS) : LS := dLS (psi w hw hw0 v) - dLS w * psi w hw hw0 (dLS v)

theorem chainD_add (u v : LS) : chainD hw hw0 (u + v) = chainD hw hw0 u + chainD hw hw0 v := by
  simp only [chainD, map_add]; ring

theorem chainD_sum (s : Finset ℤ) (f : ℤ → ℂ) :
    chainD hw hw0 (∑ m ∈ s, HahnSeries.single m (f m)) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp [chainD]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, chainD_add, ih, add_zero, chainD, chain_single, sub_self]

/-- Chain rule: `∂ (u ∘ w) = w' · (u' ∘ w)`. -/
theorem dLS_psi (v : LS) : dLS (psi w hw hw0 v) = dLS w * psi w hw hw0 (dLS v) := by
  obtain ⟨B, hB⟩ : ∃ B : ℤ, v ∈ ballLS B := by
    by_cases h0 : v = 0
    · exact ⟨0, h0 ▸ zero_mem_ballLS 0⟩
    · exact ⟨v.order, (mem_ballLS_iff h0).2 le_rfl⟩
  have hD : chainD hw hw0 v = 0 := by
    refine ballLS_inter fun N => ?_
    obtain ⟨r, hr, e⟩ : ∃ r ∈ ballLS (N + 1 : ℕ), v = truncLS (N + 1 : ℕ) v + r :=
      ⟨_, sub_truncLS_mem _ v, by abel⟩
    have key : chainD hw hw0 v = chainD hw hw0 (truncLS (N + 1 : ℕ) v) + chainD hw hw0 r := by
      rw [← chainD_add, ← e]
    rw [key, truncLS_eq_sum hB, chainD_sum, zero_add]
    have h1 : dLS (psi w hw hw0 r) ∈ ballLS N := by
      have := dLS_mem_ballLS (psi_mem_ballLS hw hw0 hr); push_cast at this; simpa using this
    have h2 : dLS r ∈ ballLS (N : ℕ) := by
      have := dLS_mem_ballLS hr; push_cast at this; simpa using this
    have h3 := mul_mem_ballLS (dLS_mem_ballLS_zero (ballLS_mono (by norm_num) hw))
      (psi_mem_ballLS hw hw0 h2)
    rw [zero_add] at h3
    unfold chainD
    exact (ballLS N).sub_mem h1 h3
  unfold chainD at hD
  exact sub_eq_zero.1 hD

end DC1.H1B
