import DC1.Defs

/-!
# T5e: the elementary part of Lemma 6 (`lem:6`, paper l. 1840–1862)

If `F₀` has the two distinct roots `0` and `α`, `s < 0` is real and the equation
`g' + s (F₀'/F₀) g = 1` (i.e. `F₀^s` is `∇`-exact) has a solution `g ∈ ℂ(η)`, then `g` is a
polynomial vanishing at every root of `F₀`, of degree `δ = -s deg F₀`; hence `δ ≥ 2`.
No Deligne comparison is needed here: exactness is produced algebraically (Lemma 3).
-/

noncomputable section

namespace DC1.Aprime

open Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

theorem dKt_poly (p : ℂ[X]) : dKt (ι p) = ι (derivative p) := by
  rw [dKt, Der.extDer_algebraMap]; rfl

/-- Clearing denominators in `g' + s (F₀'/F₀) g = 1`, `g = a/b`. -/
theorem clear_eq {F₀ a b : ℂ[X]} (hF : F₀ ≠ 0) (hb : b ≠ 0) (s : ℂ)
    (h : dKt (ι a / ι b) + algebraMap ℂ Kt s * (dKt (ι F₀) / ι F₀) * (ι a / ι b) = 1) :
    F₀ * (derivative a * b - a * derivative b) + C s * derivative F₀ * a * b = F₀ * b ^ 2 := by
  have hb' : ι b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] Kt)).mpr hb
  have hF' : ι F₀ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] Kt)).mpr hF
  apply IsFractionRing.injective ℂ[X] Kt
  rw [Derivation.leibniz_div] at h
  simp only [dKt_poly] at h
  simp only [smul_eq_mul] at h
  have hC : ι (C s) = algebraMap ℂ Kt s := by
    rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_eq]
  simp only [map_mul, map_add, map_sub, map_pow, hC]
  field_simp at h
  linear_combination h

/-- `Y · (Y^n c)' = Y^n (n c + Y c')` for `Y = X - β`. -/
theorem Y_deriv (β : ℂ) (n : ℕ) (c : ℂ[X]) :
    (X - C β) * derivative ((X - C β) ^ n * c) =
      (X - C β) ^ n * (C (n : ℂ) * c + (X - C β) * derivative c) := by
  rw [derivative_mul, derivative_X_sub_C_pow]
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]; ring

theorem eval_factor {p : ℂ[X]} (hp : p ≠ 0) (β : ℂ) :
    ∃ f : ℂ[X], p = (X - C β) ^ p.rootMultiplicity β * f ∧ f.eval β ≠ 0 := by
  obtain ⟨f, h1, h2⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp β
  exact ⟨f, h1, fun h => h2 (dvd_iff_isRoot.mpr h)⟩

/-- No poles: if `b(β) = 0`, `a(β) ≠ 0`, the cleared equation is impossible (`s < 0`). -/
theorem no_pole {F₀ a b : ℂ[X]} (hF : F₀ ≠ 0) (hb : b ≠ 0) {s : ℝ} (hs : s < 0) {β : ℂ}
    (hbβ : b.IsRoot β) (haβ : a.eval β ≠ 0)
    (E : F₀ * (derivative a * b - a * derivative b) + C (s : ℂ) * derivative F₀ * a * b =
      F₀ * b ^ 2) : False := by
  obtain ⟨f, hFf, hf⟩ := eval_factor hF β
  obtain ⟨c, hbc, hc⟩ := eval_factor hb β
  set μ := F₀.rootMultiplicity β
  set e := b.rootMultiplicity β
  have he : 1 ≤ e := (rootMultiplicity_pos hb).mpr hbβ
  set Y : ℂ[X] := X - C β with hY
  have hdF : Y * derivative (Y ^ μ * f) = Y ^ μ * (C (μ : ℂ) * f + Y * derivative f) :=
    Y_deriv β μ f
  have hdb : Y * derivative (Y ^ e * c) = Y ^ e * (C (e : ℂ) * c + Y * derivative c) :=
    Y_deriv β e c
  rw [hFf, hbc] at E
  have key : Y ^ (μ + e) * (Y * f * derivative a * c - f * a * (C (e : ℂ) * c + Y * derivative c)
      + C (s : ℂ) * a * c * (C (μ : ℂ) * f + Y * derivative f)) =
      Y ^ (μ + e) * (Y ^ (e + 1) * f * c ^ 2) := by
    linear_combination Y * E + Y ^ μ * f * a * hdb - C (s : ℂ) * a * (Y ^ e * c) * hdF
  have hYne : Y ^ (μ + e) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero β)
  have key2 := congrArg (eval β) (mul_left_cancel₀ hYne key)
  have hYβ : Y.eval β = 0 := by simp [hY]
  simp only [eval_mul, eval_add, eval_sub, eval_C, eval_pow, hYβ, zero_mul, zero_add, sub_zero,
    zero_pow (Nat.succ_ne_zero e), mul_zero] at key2
  have : ((s * μ - e : ℝ) : ℂ) * (f.eval β * a.eval β * c.eval β) = 0 := by
    push_cast; linear_combination key2
  rcases mul_eq_zero.mp this with h | h
  · have h' : s * μ - e = 0 := by exact_mod_cast h
    have : s * μ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs.le (Nat.cast_nonneg _)
    have : (1 : ℝ) ≤ e := by exact_mod_cast he
    linarith
  · exact mul_ne_zero (mul_ne_zero hf haβ) hc h

/-- At a root `β` of `F₀`, a polynomial solution vanishes. -/
theorem vanish_at_root {F₀ p : ℂ[X]} (hF : F₀ ≠ 0) {s : ℝ} (hs : s ≠ 0) {β : ℂ}
    (hβ : F₀.IsRoot β)
    (E : F₀ * derivative p + C (s : ℂ) * derivative F₀ * p = F₀) : p.eval β = 0 := by
  obtain ⟨f, hFf, hf⟩ := eval_factor hF β
  set μ := F₀.rootMultiplicity β
  have hμ : 1 ≤ μ := (rootMultiplicity_pos hF).mpr hβ
  set Y : ℂ[X] := X - C β with hY
  have hdF : Y * derivative (Y ^ μ * f) = Y ^ μ * (C (μ : ℂ) * f + Y * derivative f) :=
    Y_deriv β μ f
  rw [hFf] at E
  have key : Y ^ μ * (Y * f * derivative p + C (s : ℂ) * p * (C (μ : ℂ) * f + Y * derivative f))
      = Y ^ μ * (Y * f) := by
    linear_combination Y * E - C (s : ℂ) * p * hdF
  have hYne : Y ^ μ ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero β)
  have key2 := congrArg (eval β) (mul_left_cancel₀ hYne key)
  have hYβ : Y.eval β = 0 := by simp [hY]
  simp only [eval_mul, eval_add, eval_C, hYβ, zero_mul, zero_add, mul_zero] at key2
  have hμ' : (μ : ℂ) ≠ 0 := by exact_mod_cast (by omega : μ ≠ 0)
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have : (s : ℂ) * (μ : ℂ) * f.eval β * p.eval β = 0 := by linear_combination key2
  simpa [hs', hμ', hf] using this

/-- **T5e (Lemma 6, elementary part).** -/
theorem lemma6 {F₀ : ℂ[X]} (hF : F₀ ≠ 0) {α : ℂ} (hα : α ≠ 0) (h0 : F₀.IsRoot 0)
    (hαr : F₀.IsRoot α) {s : ℝ} (hs : s < 0) {g : Kt}
    (hg : dKt g + algebraMap ℂ Kt (s : ℂ) * (dKt (ι F₀) / ι F₀) * g = 1) :
    (2 : ℝ) ≤ -s * F₀.natDegree := by
  classical
  -- a representation `g = a/b` with `deg b` minimal
  have hex : ∃ n, ∃ a b : ℂ[X], b ≠ 0 ∧ b.natDegree = n ∧ ι a / ι b = g := by
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := ℂ[X]) g
    exact ⟨_, a, b, nonZeroDivisors.ne_zero hb, rfl, hab⟩
  obtain ⟨a, b, hb, hbn, hab⟩ := Nat.find_spec hex
  have hmin := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
  subst hab
  have E := clear_eq hF hb (s : ℂ) hg
  -- `b` has no roots
  have hroot : ∀ β, ¬ b.IsRoot β := by
    intro β hβ
    by_cases haβ : a.eval β = 0
    · obtain ⟨b₁, rfl⟩ := dvd_iff_isRoot.mpr hβ
      obtain ⟨a₁, rfl⟩ := dvd_iff_isRoot.mpr haβ
      have hb₁ : b₁ ≠ 0 := right_ne_zero_of_mul hb
      apply hmin b₁.natDegree _ ⟨a₁, b₁, hb₁, rfl, _⟩
      · rw [← hbn, natDegree_mul (X_sub_C_ne_zero β) hb₁, natDegree_X_sub_C]; omega
      · have : ι (X - C β) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] Kt)).mpr (X_sub_C_ne_zero β)
        rw [map_mul, map_mul, mul_div_mul_left _ _ this]
    · exact no_pole hF hb hs hβ haβ E
  have hb0 : b.natDegree = 0 := by
    by_contra h
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root b (by
      rw [degree_eq_natDegree hb]; exact_mod_cast h)
    exact hroot β hβ
  -- `g = p` is a polynomial
  set p := C (b.coeff 0)⁻¹ * a with hp
  have hbC : b = C (b.coeff 0) := eq_C_of_natDegree_eq_zero hb0
  have hb00 : b.coeff 0 ≠ 0 := by
    intro h; apply hb; rw [hbC, h, C_0]
  have hgp : ι a / ι b = ι p / ι 1 := by
    have hbC' : ι b = ι (C (b.coeff 0)) := congrArg _ hbC
    have : ι (C (b.coeff 0)) ≠ 0 := by
      rw [← hbC']; exact (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] Kt)).mpr hb
    have hinv : ι (C (b.coeff 0)⁻¹) * ι (C (b.coeff 0)) = 1 := by
      rw [← map_mul, ← C_mul, inv_mul_cancel₀ hb00, C_1, map_one]
    rw [map_one, div_one, hp, map_mul, hbC', div_eq_iff this]
    linear_combination (-(ι a)) * hinv
  rw [hgp] at hg
  have E2 := clear_eq hF one_ne_zero (s : ℂ) hg
  simp only [mul_one, derivative_one, mul_zero, sub_zero, one_pow] at E2
  have hp0 : p ≠ 0 := by
    rintro hp0; rw [hp0] at E2; simp at E2; exact hF E2.symm
  -- `p` vanishes at `0` and `α`, so `deg p ≥ 2`
  have hv0 := vanish_at_root hF hs.ne h0 E2
  have hvα := vanish_at_root hF hs.ne hαr E2
  obtain ⟨p₁, hp₁⟩ := dvd_iff_isRoot.mpr hvα
  have hp₁0 : p₁.IsRoot 0 := by
    rw [hp₁] at hv0; simp only [eval_mul, eval_sub, eval_X, eval_C, zero_sub] at hv0
    exact (mul_eq_zero.mp hv0).resolve_left (neg_ne_zero.mpr hα)
  obtain ⟨p₂, hp₂⟩ := dvd_iff_isRoot.mpr hp₁0
  have hp₂0 : p₂ ≠ 0 := by rintro rfl; apply hp0; rw [hp₁, hp₂]; simp
  have hj : 2 ≤ p.natDegree := by
    rw [hp₁, hp₂, natDegree_mul (X_sub_C_ne_zero α) (mul_ne_zero (X_sub_C_ne_zero 0) hp₂0),
      natDegree_mul (X_sub_C_ne_zero 0) hp₂0, natDegree_X_sub_C, natDegree_X_sub_C]
    omega
  -- leading coefficients
  set j := p.natDegree
  set nF := F₀.natDegree
  have hnF : 1 ≤ nF := by
    by_contra h
    have : nF = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero this] at h0
    simp only [IsRoot, eval_C] at h0
    exact hF (by rw [eq_C_of_natDegree_eq_zero this, h0, C_0])
  have hdp : (derivative p).natDegree = j - 1 := natDegree_derivative p
  have hdF : (derivative F₀).natDegree = nF - 1 := natDegree_derivative F₀
  have lcp : (derivative p).leadingCoeff = p.leadingCoeff * j := by
    rw [leadingCoeff, leadingCoeff, hdp, coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ j)]
    rw [Nat.cast_sub (by omega : 1 ≤ j)]; push_cast; ring
  have lcF : (derivative F₀).leadingCoeff = F₀.leadingCoeff * nF := by
    rw [leadingCoeff, leadingCoeff, hdF, coeff_derivative, Nat.sub_add_cancel hnF]
    rw [Nat.cast_sub hnF]; push_cast; ring
  have c1 : (F₀ * derivative p).coeff (nF + (j - 1)) = F₀.leadingCoeff * (p.leadingCoeff * j) := by
    rw [← hdp, coeff_mul_degree_add_degree, lcp]
  have c2 : (C (s : ℂ) * derivative F₀ * p).coeff (nF + (j - 1)) =
      (s : ℂ) * (F₀.leadingCoeff * nF * p.leadingCoeff) := by
    rw [mul_assoc, coeff_C_mul, show nF + (j - 1) = (nF - 1) + j by omega, ← hdF,
      coeff_mul_degree_add_degree, lcF]
  have c3 : F₀.coeff (nF + (j - 1)) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have := congrArg (fun r => r.coeff (nF + (j - 1))) E2
  simp only [coeff_add, c1, c2, c3] at this
  have hlF : F₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hF
  have hlp : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have h3 : ((j + s * nF : ℝ) : ℂ) * (F₀.leadingCoeff * p.leadingCoeff) = 0 := by
    push_cast; linear_combination this
  have h4 : (j : ℝ) + s * nF = 0 := by
    exact_mod_cast (mul_eq_zero.mp h3).resolve_right (mul_ne_zero hlF hlp)
  have : (2 : ℝ) ≤ j := by exact_mod_cast hj
  linarith

end DC1.Aprime
