import DC1.Reduction.Root

/-!
# Lemma `lem:G`: the rational solution `G` (paper l. 1948–1960, simplified)

For `T, V ∈ ℂ(t)[∂]` with `[T,V] = 1`, `ord T = n ≥ 1`, `a = ℓ(T)`, there is `G ∈ ℂ(t)` with
`n a G' - a' G = n a`.

Proof (no field extension, no trace): reduce `Z := V` inside `𝒟` keeping `[T,Z] - 1` of negative
order. While `j = ord Z > 1 - n`, the symbol coefficient of order `n + j - 1 > 0` of `[T,Z]` vanishes,
so `n a v' = j a' v` for `v = ℓ(Z) ∈ ℂ(t)`, hence `vⁿ = c aʲ` with `c ∈ ℂˣ`; subtract an approximate
root `W` of `c Tʲ` with symbol `v` (`exists_root`), for which `[T,W]` has negative order
(`comm_pow_symbol`). At `ord Z = 1 - n` the coefficient of order `0` gives
`n a v' + (n-1) a' v = 1`, and `G = n a v`.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial

attribute [local instance 10000] Found.ringD

section

variable {T : Rt}

/-- `[T, Z] - 1` has negative order. -/
def InvG (T : Rt) (Z : 𝒟) : Prop := Le (-1) (ιR T * Z - Z * ιR T - 1)

theorem not_Le_one {d : ℤ} (hd : d < 0) : ¬ Le d (1 : 𝒟) := by
  rintro (h | h)
  · exact one_ne_zero h
  · rw [ordD_one] at h; omega

theorem Le_one : Le 0 (1 : 𝒟) ∧ cf 0 (1 : 𝒟) = 1 :=
  ⟨Or.inr (by rw [ordD_one]), by rw [← ordD_one, cf_self one_ne_zero, map_one]⟩

theorem comm_eq {Z : 𝒟} (h : InvG T Z) :
    Le 0 (ιR T * Z - Z * ιR T) ∧ cf 0 (ιR T * Z - Z * ιR T) = 1 := by
  obtain ⟨hs, cs⟩ := Le_add Le_one.1 (h.mono (by norm_num))
  rw [show (1 : 𝒟) + (ιR T * Z - Z * ιR T - 1) = ιR T * Z - Z * ιR T by abel] at hs cs
  refine ⟨hs, ?_⟩
  rw [cs, Le_one.2, cf_le_lt (show Le (0 - 1) _ from h), add_zero]

theorem comm_bound (hT : T ≠ 0) (hn : 1 ≤ ordR T) {Z : 𝒟} {d : ℤ} (hZ : Le d Z) :
    Le ((ordR T : ℤ) - 1 + d) (ιR T * Z - Z * ιR T) := by
  by_cases hZ0 : Z = 0
  · left; rw [hZ0, mul_zero, zero_mul, sub_self]
  have hd : ordD Z ≤ d := hZ.resolve_left hZ0
  exact (comm_symbol hT hn hZ0).1.mono (by omega)

theorem InvG.ne_zero {Z : 𝒟} (h : InvG T Z) : Z ≠ 0 := by
  rintro rfl
  have h1 : Le (-1) (-(1 : 𝒟)) := by
    have := h; unfold InvG at this; rwa [mul_zero, zero_mul, sub_self, zero_sub] at this
  have := (Le_neg h1).1
  rw [neg_neg] at this
  exact not_Le_one (by norm_num) this

theorem InvG.ord_ge (hT : T ≠ 0) (hn : 1 ≤ ordR T) {Z : 𝒟} (h : InvG T Z) :
    1 - (ordR T : ℤ) ≤ ordD Z := by
  by_contra hlt
  have hb := comm_bound hT hn (Le_self Z)
  have hb' : Le (-1) (ιR T * Z - Z * ιR T) := hb.mono (by omega)
  have := (Le_sub hb' h).1
  rw [show ιR T * Z - Z * ιR T - (ιR T * Z - Z * ιR T - 1) = (1 : 𝒟) by abel] at this
  exact not_Le_one (by norm_num) this

/-- The constants of `vⁿ a^{-j}`. -/
theorem pow_rel {n : ℕ} (hn : 1 ≤ n) {j : ℤ} {a v : Kt} (ha : a ≠ 0) (hv : v ≠ 0)
    (rel : (n : Kt) * a * dKt v = (j : Kt) * dKt a * v) :
    ∃ c : ℂ, c ≠ 0 ∧ v ^ n = algebraMap ℂ Kt c * a ^ j := by
  have hd : dKt (v ^ n * a ^ (-j)) = 0 := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_zpow]
    simp only [smul_eq_mul, zsmul_eq_mul, nsmul_eq_mul]
    obtain ⟨n₁, rfl⟩ : ∃ n₁, n = n₁ + 1 := ⟨n - 1, by omega⟩
    have e1 : a ^ (-j) = a ^ (-j - 1) * a := by
      rw [zpow_sub_one₀ ha, inv_mul_cancel_right₀ ha]
    rw [e1, Nat.add_sub_cancel, pow_succ]
    push_cast at rel ⊢
    linear_combination (a ^ (-j - 1) * v ^ n₁) * rel
  obtain ⟨c, hc⟩ := dKt_eq_zero hd
  have hne : v ^ n * a ^ (-j) ≠ 0 := mul_ne_zero (pow_ne_zero _ hv) (zpow_ne_zero _ ha)
  have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hc; exact hne hc
  refine ⟨c, hc0, ?_⟩
  rw [← hc, mul_assoc, ← zpow_add₀ ha, neg_add_cancel, zpow_zero, mul_one]

theorem InvG.step (hT : T ≠ 0) (hn : 1 ≤ ordR T) {Z : 𝒟} (h : InvG T Z)
    (hj : 1 - (ordR T : ℤ) < ordD Z) : ∃ Z' : 𝒟, InvG T Z' ∧ ordD Z' < ordD Z := by
  set n := ordR T
  set S := ιR T
  set j := ordD Z
  set v := leadD Z
  set a := lead T
  have hZ0 := h.ne_zero
  have hv : v ≠ 0 := leadD_ne_zero hZ0
  have ha : a ≠ 0 := lead_ne_zero hT
  -- the vanishing coefficient
  obtain ⟨_, cS⟩ := comm_symbol hT hn hZ0
  have hzero : cf ((n : ℤ) + j - 1) (S * Z - Z * S) = 0 :=
    cf_le_lt ((comm_eq h).1.mono (by omega))
  rw [hzero] at cS
  have rel : (n : Kt) * a * dKt v = (j : Kt) * dKt a * v := by linear_combination -cS
  obtain ⟨c, hc0, hvc⟩ := pow_rel hn ha hv rel
  -- the element `Y = c Tʲ`
  have hS0 : S ≠ 0 := ιR_ne_zero hT
  set κ := ιR (ncR (algebraMap ℂ Kt c))
  set Y := κ * S ^ j
  have hκ : Le 0 κ ∧ cf 0 κ = algebraMap ℂ Kt c := by
    have hR : LeR 0 (ncR (algebraMap ℂ Kt c)) := Or.inr (by rw [ordR_ncR]; rfl)
    obtain ⟨h1, c1⟩ := Le_ιR hR
    refine ⟨h1, ?_⟩
    rw [c1, coeffZ, if_pos le_rfl, coeffs_ncR]; simp
  have hSj : Le (j * n) (S ^ j) ∧ cf (j * n) (S ^ j) = a ^ j := by
    have ho : ordD (S ^ j) = j * n := by rw [ordD_zpow hS0, ordD_ιR hT]
    refine ⟨ho ▸ Le_self _, ?_⟩
    rw [← ho, cf_self (zpow_ne_zero _ hS0), map_zpow₀, leadD_ιR]
  obtain ⟨hY, cY⟩ := Le_mul hκ.1 hSj.1
  rw [show (0 : ℤ) + j * n = n * j by ring, hκ.2, hSj.2, ← hvc] at *
  have hSY : S * Y = Y * S := by
    have h1 : S * κ = κ * S := by
      simp only [S, κ]; rw [← map_mul, ← map_mul, ncR_const_comm]
    have h2 : S * S ^ j = S ^ j * S := ((Commute.refl S).zpow_right₀ j).eq
    simp only [Y]; rw [← mul_assoc, h1, mul_assoc, h2, mul_assoc]
  -- an approximate root
  obtain ⟨W, hW0, oW, lW, hE⟩ := exists_root hn hv hY cY ((n - 1 : ℤ) * j - n)
  have hcomm : Le (-1) (S * W - W * S) := by
    by_cases hc : S * W - W * S = 0
    · exact Or.inl hc
    right
    obtain ⟨hP, cP⟩ := comm_pow_symbol hW0 hc n hn
    have hne : cf (ordD (S * W - W * S) + (n - 1) * ordD W) (S * W ^ n - W ^ n * S) ≠ 0 := by
      rw [cP]
      have : (n : Kt) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      exact mul_ne_zero (mul_ne_zero this (pow_ne_zero _ (leadD_ne_zero hW0))) (leadD_ne_zero hc)
    obtain ⟨hP0, oP, _⟩ := Le_cf_ne_zero hP hne
    have hb := comm_bound hT hn hE
    have hid : S * (W ^ n - Y) - (W ^ n - Y) * S = S * W ^ n - W ^ n * S := by
      rw [mul_sub, sub_mul, hSY]; abel
    rw [hid] at hb
    have := hb.resolve_left hP0
    rw [oP, oW] at this
    have : (n : ℤ) * j - j ≤ (n - 1) * j := by ring_nf; rfl
    nlinarith
  -- the new remainder
  have hWj : Le j W ∧ cf j W = v := ⟨oW ▸ Le_self W, by rw [← oW, cf_self hW0, lW]⟩
  obtain ⟨hD, cD⟩ := Le_sub (Le_self Z) hWj.1
  rw [cf_self hZ0, hWj.2, sub_self] at cD
  have hInv : InvG T (Z - W) := by
    have := (Le_sub h hcomm).1
    unfold InvG
    rw [show S * (Z - W) - (Z - W) * S - 1 = S * Z - Z * S - 1 - (S * W - W * S) by
      rw [mul_sub, sub_mul]; abel]
    exact this
  refine ⟨Z - W, hInv, ?_⟩
  have := (hD.pred cD).resolve_left hInv.ne_zero
  omega

theorem exists_final (hT : T ≠ 0) (hn : 1 ≤ ordR T) :
    ∀ N : ℕ, ∀ Z : 𝒟, InvG T Z → (ordD Z + ordR T - 1).toNat = N →
      ∃ Z' : 𝒟, InvG T Z' ∧ ordD Z' = 1 - ordR T := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro Z h hN
    have hge := h.ord_ge hT hn
    rcases eq_or_lt_of_le hge with heq | hlt
    · exact ⟨Z, h, heq.symm⟩
    · obtain ⟨Z', h', hlt'⟩ := h.step hT hn hlt
      have hge' := h'.ord_ge hT hn
      exact ih _ (by omega) Z' h' rfl

end

/-- Lemma `lem:G`, rational part. -/
theorem lemmaG_rat (T V : Rt) (hTV : T * V - V * T = 1) (hn : 1 ≤ ordR T) :
    ∃ G : Kt, (ordR T : Kt) * lead T * dKt G - dKt (lead T) * G = (ordR T : Kt) * lead T := by
  have hT : T ≠ 0 := by rintro rfl; simp at hTV
  have h0 : InvG T (ιR V) := by
    left
    rw [← map_mul, ← map_mul, ← map_sub, hTV, map_one, sub_self]
  obtain ⟨Z, hZ, oZ⟩ := exists_final hT hn _ (ιR V) h0 rfl
  have hZ0 := hZ.ne_zero
  obtain ⟨_, cS⟩ := comm_symbol hT hn hZ0
  rw [oZ, show (ordR T : ℤ) + (1 - ordR T) - 1 = 0 by ring, (comm_eq hZ).2] at cS
  refine ⟨ordR T * lead T * leadD Z, ?_⟩
  rw [Derivation.leibniz, Derivation.leibniz, show dKt (ordR T : Kt) = 0 from
    by rw [← map_natCast (algebraMap ℂ Kt)]; exact dKt.map_algebraMap _]
  simp only [smul_eq_mul]
  push_cast at cS
  linear_combination (-((ordR T : Kt) * lead T)) * cS

end DC1
