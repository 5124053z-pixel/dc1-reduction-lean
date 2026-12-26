import Mathlib

/-!
# Tame regularity of a logarithmic derivation at a discrete valuation

Abstract lemma: let `v` be a `ℤᵐ⁰`-valued valuation of a field `F`, `D` a derivation of `F`,
such that every `v`-integral element is congruent to a `D`-constant modulo the maximal ideal.
If `π` satisfies `D π = π`, `v π = exp (-e)` with `e ≠ 0` in the residue field, and
`v (D x) / v x` is bounded above on integral `x`, then `v (D x) ≤ v x` for all integral `x`.
-/

namespace DC1.CoverGmAux

open WithZero

theorem valuation_natCast_le_one {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) (k : ℕ) :
    v (k : F) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (v.map_add _ _).trans (max_le ih (by simp))

theorem le_exp_neg_one_of_lt_one {a : ℤᵐ⁰} (ha : a < 1) : a ≤ exp (-1) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact zero_le
  · rw [← exp_log h0, exp_le_exp]
    have : log a < 0 := by
      rw [← exp_lt_exp, exp_log h0]; simpa using ha
    omega

/-- One descent step. -/
theorem tame_step {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) (D : Derivation ℤ F F)
    (hres : ∀ x, v x ≤ 1 → ∃ c, D c = 0 ∧ v (x - c) < 1)
    (π : F) (e : ℕ) (hπ : D π = π) (hvπ : v π = exp (-(e : ℤ))) (he : v (e : F) = 1)
    (x : F) (hx : v x ≤ 1) (hx0 : x ≠ 0) (n : ℤ) (hn : 0 < n) (hDx : v (D x) = exp n * v x) :
    ∃ y, v y ≤ 1 ∧ y ≠ 0 ∧ exp (n + 1) * v y ≤ v (D y) := by
  have hvx0 : v x ≠ 0 := by simpa using hx0
  have hπ0 : π ≠ 0 := by
    intro h; rw [h, map_zero] at hvπ; exact (exp_ne_zero) hvπ.symm
  have he0 : (e : F) ≠ 0 := by intro h; rw [h, map_zero] at he; exact zero_ne_one he
  set k : ℕ := (-log (v x)).toNat with hk
  have hlog : log (v x) ≤ 0 := by
    rw [← exp_le_exp, exp_log hvx0]; simpa using hx
  have hvxk : v x = exp (-(k : ℤ)) := by
    rw [hk, Int.toNat_of_nonneg (by omega), neg_neg, exp_log hvx0]
  set z := x ^ e / π ^ k with hz
  have hvz : v z = 1 := by
    rw [hz, map_div₀, map_pow, map_pow, hvxk, hvπ, ← exp_nsmul, ← exp_nsmul]
    have : e • -(k : ℤ) = k • -(e : ℤ) := by simp only [nsmul_eq_mul]; ring
    rw [this, div_self exp_ne_zero]
  have hz0 : z ≠ 0 := by intro h; rw [h, map_zero] at hvz; exact zero_ne_one hvz
  -- logarithmic derivative of `z`
  have hDz : D z = z * ((e : F) * D x / x - k) := by
    have h1 : D (x ^ e) = (e : F) * x ^ (e - 1) * D x := by
      rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring
    have h2 : D (π ^ k) = (k : F) * π ^ k := by
      rw [Derivation.leibniz_pow, hπ]
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h]
      · simp only [nsmul_eq_mul, smul_eq_mul]
        rw [← pow_succ, Nat.sub_add_cancel h]
    rw [hz, Derivation.leibniz_div, h1, h2]
    simp only [smul_eq_mul]
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; simp at he0
    · have hxe : x ^ e = x ^ (e - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel h]
      rw [hxe]
      field_simp
  have hv1 : v ((e : F) * D x / x) = exp n := by
    rw [map_div₀, map_mul, he, one_mul, hDx, mul_div_assoc, div_self hvx0, mul_one]
  have hvk : v (k : F) < v ((e : F) * D x / x) := by
    rw [hv1]
    exact (valuation_natCast_le_one v k).trans_lt (by simpa using hn)
  have hvDz : v (D z) = exp n := by
    rw [hDz, map_mul, hvz, one_mul, Valuation.map_sub_eq_of_lt_left _ hvk, hv1]
  obtain ⟨c, hc, hzc⟩ := hres z hvz.le
  refine ⟨z - c, hzc.le, ?_, ?_⟩
  · intro h
    have : D (z - c) = D z := by rw [map_sub, hc, sub_zero]
    rw [h, map_zero] at this
    rw [← this, map_zero] at hvDz
    exact exp_ne_zero hvDz.symm
  · have hD : D (z - c) = D z := by rw [map_sub, hc, sub_zero]
    rw [hD, hvDz]
    calc exp (n + 1) * v (z - c) ≤ exp (n + 1) * exp (-1) :=
          mul_le_mul_right (le_exp_neg_one_of_lt_one hzc) _
      _ = exp n := by rw [← exp_add]; congr 1; ring

/-- **Tame lemma.** -/
theorem tame {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) (D : Derivation ℤ F F)
    (hres : ∀ x, v x ≤ 1 → ∃ c, D c = 0 ∧ v (x - c) < 1)
    (π : F) (e : ℕ) (hπ : D π = π) (hvπ : v π = exp (-(e : ℤ))) (he : v (e : F) = 1)
    (γ : ℤ) (hγ : ∀ x, v x ≤ 1 → v (D x) ≤ exp γ * v x) :
    ∀ x, v x ≤ 1 → v (D x) ≤ v x := by
  -- `P m`: every integral `x` with `D x ≠ 0` and excess `γ - m` has nonpositive excess
  have key : ∀ m : ℕ, ∀ x, v x ≤ 1 → x ≠ 0 → D x ≠ 0 →
      log (v (D x)) - log (v x) = γ - m → log (v (D x)) - log (v x) ≤ 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hx hx0 hDx0 hm
      by_contra hpos
      push Not at hpos
      set n := log (v (D x)) - log (v x)
      have hvx0 : v x ≠ 0 := by simpa using hx0
      have hvDx0 : v (D x) ≠ 0 := by simpa using hDx0
      have hDx : v (D x) = exp n * v x := by
        rw [← exp_log hvDx0, ← exp_log hvx0, ← exp_add]; congr 1; simp [n]
      obtain ⟨y, hy, hy0, hDy⟩ := tame_step v D hres π e hπ hvπ he x hx hx0 n hpos hDx
      have hvy0 : v y ≠ 0 := by simpa using hy0
      have hvDy0 : v (D y) ≠ 0 := by
        intro h; rw [h] at hDy
        exact (mul_ne_zero exp_ne_zero hvy0) (le_antisymm hDy zero_le)
      have hDy0 : D y ≠ 0 := by intro h; rw [h, map_zero] at hvDy0; exact hvDy0 rfl
      set n' := log (v (D y)) - log (v y)
      have h1 : n + 1 ≤ n' := by
        have := hDy
        rw [← exp_log hvy0, ← exp_log hvDy0, ← exp_add, exp_le_exp] at this
        simp only [n']; omega
      have h2 : n' ≤ γ := by
        have := hγ y hy
        rw [← exp_log hvy0, ← exp_log hvDy0, ← exp_add, exp_le_exp] at this
        simp only [n']; omega
      have := ih (γ - n').toNat (by omega) y hy hy0 hDy0 (by omega)
      omega
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne (D x) 0 with h | hDx0
  · rw [h, map_zero]; exact zero_le
  have hvx0 : v x ≠ 0 := by simpa using hx0
  have hvDx0 : v (D x) ≠ 0 := by simpa using hDx0
  have hle : log (v (D x)) - log (v x) ≤ γ := by
    have := hγ x hx
    rw [← exp_log hvx0, ← exp_log hvDx0, ← exp_add, exp_le_exp] at this
    omega
  have := key (γ - (log (v (D x)) - log (v x))).toNat x hx hx0 hDx0 (by omega)
  rw [← exp_log hvx0, ← exp_log hvDx0, exp_le_exp]
  omega

/-- **Exact order.** Under the conclusion of `tame`, `v (D r) = v r` whenever `v r ≠ 1`. -/
theorem tame_exact {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) (D : Derivation ℤ F F)
    (hres : ∀ x, v x ≤ 1 → ∃ c, D c = 0 ∧ v (x - c) < 1)
    (π : F) (e : ℕ) (hπ : D π = π) (hvπ : v π = exp (-(e : ℤ))) (he : v (e : F) = 1)
    (hnat : ∀ k : ℕ, k ≠ 0 → v (k : F) = 1)
    (hint : ∀ x, v x ≤ 1 → v (D x) ≤ v x) :
    ∀ r : F, r ≠ 0 → v r ≠ 1 → v (D r) = v r := by
  have hlt : ∀ x : F, x ≠ 0 → v x < 1 → v (D x) = v x := by
    intro x hx0 hx
    have hvx0 : v x ≠ 0 := by simpa using hx0
    have hπ0 : π ≠ 0 := by
      intro h; rw [h, map_zero] at hvπ; exact (exp_ne_zero) hvπ.symm
    have he0 : (e : F) ≠ 0 := by intro h; rw [h, map_zero] at he; exact zero_ne_one he
    set k : ℕ := (-log (v x)).toNat with hk
    have hlog : log (v x) < 0 := by
      rw [← exp_lt_exp, exp_log hvx0]; simpa using hx
    have hvxk : v x = exp (-(k : ℤ)) := by
      rw [hk, Int.toNat_of_nonneg (by omega), neg_neg, exp_log hvx0]
    have hk0 : k ≠ 0 := by omega
    set z := x ^ e / π ^ k with hz
    have hvz : v z = 1 := by
      rw [hz, map_div₀, map_pow, map_pow, hvxk, hvπ, ← exp_nsmul, ← exp_nsmul]
      have : e • -(k : ℤ) = k • -(e : ℤ) := by simp only [nsmul_eq_mul]; ring
      rw [this, div_self exp_ne_zero]
    have hz0 : z ≠ 0 := by intro h; rw [h, map_zero] at hvz; exact zero_ne_one hvz
    have hDz : D z = z * ((e : F) * D x / x - k) := by
      have h1 : D (x ^ e) = (e : F) * x ^ (e - 1) * D x := by
        rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring
      have h2 : D (π ^ k) = (k : F) * π ^ k := by
        rw [Derivation.leibniz_pow, hπ]
        simp only [nsmul_eq_mul, smul_eq_mul]
        rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
      rw [hz, Derivation.leibniz_div, h1, h2]
      simp only [smul_eq_mul]
      rcases Nat.eq_zero_or_pos e with h | h
      · subst h; simp at he0
      · have hxe : x ^ e = x ^ (e - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel h]
        rw [hxe]
        field_simp
    obtain ⟨c, hc, hzc⟩ := hres z hvz.le
    have hDzc : v (D z) < 1 := by
      have : D (z - c) = D z := by rw [map_sub, hc, sub_zero]
      rw [← this]; exact (hint _ hzc.le).trans_lt hzc
    rw [hDz, map_mul, hvz, one_mul] at hDzc
    have hvk : v (k : F) = 1 := hnat k hk0
    have hva : v ((e : F) * D x / x) = 1 := by
      have := Valuation.map_add_eq_of_lt_left v (x := (k : F))
        (y := (e : F) * D x / x - k) (by rw [hvk]; exact hDzc)
      rwa [add_sub_cancel, hvk] at this
    rw [map_div₀, map_mul, he, one_mul, div_eq_one_iff_eq hvx0] at hva
    exact hva
  intro r hr0 hr
  rcases lt_or_gt_of_ne hr with h | h
  · exact hlt r hr0 h
  · have hvr0 : v r ≠ 0 := by simpa using hr0
    have h1 : v r⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
    have h2 := hlt r⁻¹ (inv_ne_zero hr0) h1
    rw [Derivation.leibniz_inv, smul_eq_mul, map_mul, Valuation.map_neg, map_pow, map_inv₀] at h2
    have hsq : (v r)⁻¹ ^ 2 ≠ 0 := pow_ne_zero _ (inv_ne_zero hvr0)
    calc v (D r) = ((v r)⁻¹ ^ 2)⁻¹ * ((v r)⁻¹ ^ 2 * v (D r)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hsq, one_mul]
      _ = v r := by rw [h2, inv_pow, inv_inv, sq, mul_assoc, mul_inv_cancel₀ hvr0, mul_one]

end DC1.CoverGmAux
