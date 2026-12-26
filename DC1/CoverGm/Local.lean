import DC1.CoverGm.Basic
import DC1.CoverGm.Tame

/-!
# Local behaviour of `D = ξ d/dξ` at the places of `B`
-/

namespace DC1.CoverGmAux

open Polynomial FunctionField IsDedekindDomain WithZero

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Algebra ℂ F] [Algebra ℂ[X] F] [IsScalarTower ℂ ℂ[X] F]
  [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ[X] (RatFunc ℂ) F] [FunctionField ℂ F]

/-- A nonzero prime of `ℂ[X]` is `(X - a)`. -/
theorem exists_eq_span_X_sub_C (p : Ideal ℂ[X]) [hp : p.IsPrime] (hp0 : p ≠ ⊥) :
    ∃ a : ℂ, p = Ideal.span {X - C a} := by
  obtain ⟨f, rfl⟩ : ∃ f, p = Ideal.span {f} :=
    ⟨Submodule.IsPrincipal.generator p, (Submodule.IsPrincipal.span_singleton_generator p).symm⟩
  have hf0 : f ≠ 0 := by rintro rfl; simp at hp0
  have hfp : Prime f := (Ideal.span_singleton_prime hf0).1 hp
  have hfi : Irreducible f := hfp.irreducible
  have hdeg : f.degree ≠ 0 := by
    intro h
    exact hfi.not_isUnit (isUnit_iff_degree_eq_zero.2 h)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f hdeg
  refine ⟨a, ?_⟩
  rw [Ideal.span_singleton_eq_span_singleton]
  exact ((irreducible_X_sub_C a).associated_of_dvd hfi (dvd_iff_isRoot.2 ha)).symm

variable (D : Derivation ℤ F F)
  (hD : ∀ p : ℂ[X], D (algebraMap ℂ[X] F p) = algebraMap ℂ[X] F (X * derivative p))
include hD

theorem D_const (c : ℂ) : D (algebraMap ℂ F c) = 0 := by
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] F, hD]; simp

theorem D_xi : D (algebraMap ℂ[X] F X) = algebraMap ℂ[X] F X := by
  rw [hD]; simp

variable (w : HeightOneSpectrum (ringOfIntegers ℂ F))

theorem exists_bound_B : ∃ M : ℤ, 0 ≤ M ∧
    ∀ b : ringOfIntegers ℂ F, w.valuation F (D b) ≤ exp M := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℂ[X] (ringOfIntegers ℂ F)).FG)
  let m : ringOfIntegers ℂ F → ℕ := fun g => (log (w.valuation F (D g))).toNat
  refine ⟨(s.sup m : ℕ), by positivity, fun b => ?_⟩
  have hgen : ∀ g ∈ s, w.valuation F (D g) ≤ exp ((s.sup m : ℕ) : ℤ) := by
    intro g hg
    rcases eq_or_ne (w.valuation F (D g)) 0 with h | h
    · rw [h]; exact zero_le
    · rw [← exp_log h, exp_le_exp]
      have h1 : m g ≤ s.sup m := Finset.le_sup hg
      have h2 : log (w.valuation F (D g)) ≤ (m g : ℤ) := Int.self_le_toNat _
      omega
  have hb : b ∈ Submodule.span ℂ[X] (s : Set (ringOfIntegers ℂ F)) := by rw [hs]; trivial
  have h1M : (1 : ℤᵐ⁰) ≤ exp ((s.sup m : ℕ) : ℤ) := by
    rw [← exp_zero, exp_le_exp]; positivity
  induction hb using Submodule.span_induction with
  | mem x hx => exact hgen x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Subalgebra.coe_add, map_add]
    exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  | smul p x _ hx =>
    rw [Subalgebra.coe_smul, Algebra.smul_def, Derivation.leibniz, hD, smul_eq_mul, smul_eq_mul]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      calc _ ≤ 1 * exp ((s.sup m : ℕ) : ℤ) :=
            mul_le_mul' (val_poly_le_one w p) hx
        _ = _ := one_mul _
    · rw [map_mul]
      calc _ ≤ 1 * 1 := mul_le_mul' (val_coe_le_one w x) (val_poly_le_one w _)
        _ ≤ _ := by rw [one_mul]; exact h1M

theorem exists_bound_int : ∃ M : ℤ, 0 ≤ M ∧
    ∀ x : F, w.valuation F x ≤ 1 → w.valuation F (D x) ≤ exp M := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_B D hD w
  refine ⟨M, hM0, fun x hx => ?_⟩
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w x hx
  have hvd : w.valuation F (algebraMap _ F d.1) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact d.2
  have hd0 : algebraMap _ F d.1 ≠ 0 := by
    intro h; rw [h, map_zero] at hvd; exact zero_ne_one hvd
  have hDx : D x = (D (algebraMap _ F n) - x * D (algebraMap _ F d.1)) / algebraMap _ F d.1 := by
    rw [eq_div_iff hd0, ← hnd, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  rw [hDx, map_div₀, hvd, div_one]
  refine (Valuation.map_sub _ _ _).trans (max_le (hM n) ?_)
  rw [map_mul]
  calc _ ≤ 1 * exp M := mul_le_mul' hx (hM d.1)
    _ = _ := one_mul _

theorem exists_bound : ∃ γ : ℤ,
    ∀ x : F, w.valuation F x ≤ 1 → w.valuation F (D x) ≤ exp γ * w.valuation F x := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_int D hD w
  obtain ⟨t, ht⟩ := HeightOneSpectrum.valuation_exists_uniformizer F w
  refine ⟨M + 1, fun x hx => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hvx0 : w.valuation F x ≠ 0 := by simpa using hx0
  have ht0 : t ≠ 0 := by intro h; rw [h, map_zero] at ht; exact exp_ne_zero ht.symm
  have hlog : log (w.valuation F x) ≤ 0 := by
    rw [← exp_le_exp, exp_log hvx0]; simpa using hx
  set k : ℕ := (-log (w.valuation F x)).toNat
  have hvx : w.valuation F x = exp (-(k : ℤ)) := by
    rw [Int.toNat_of_nonneg (by omega), neg_neg, exp_log hvx0]
  clear_value k
  set u := x / t ^ k with hu
  have hvu : w.valuation F u = 1 := by
    rw [hu, map_div₀, map_pow, ht, hvx, ← exp_nsmul, show k • (-1 : ℤ) = -(k : ℤ) by simp,
      div_self exp_ne_zero]
  have hvt : w.valuation F t ≤ 1 := by rw [ht, ← exp_zero, exp_le_exp]; omega
  have hxu : x = t ^ k * u := by rw [hu]; field_simp
  have hR : w.valuation F (t ^ k * u) = exp (-1) ^ k := by
    rw [map_mul, map_pow, ht, hvu, mul_one]
  rw [hxu, hR, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_pow, ht]
    calc exp (-1) ^ k * w.valuation F (D u) ≤ exp (-1) ^ k * exp M :=
          mul_le_mul_right (hM u hvu.le) _
      _ ≤ exp (M + 1) * exp (-1) ^ k := by
          rw [mul_comm, ← exp_nsmul, ← exp_add, ← exp_add, exp_le_exp]; simp
  · rw [map_mul, hvu, one_mul]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, pow_zero, Derivation.map_one_eq_zero, map_zero]; exact zero_le
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      calc w.valuation F (((j + 1 : ℕ) : F) * (t ^ j * D t))
          ≤ 1 * (exp (-1) ^ j * exp M) := by
            rw [map_mul, map_mul, map_pow, ht]
            exact mul_le_mul' (valuation_natCast_le_one _ _)
              (mul_le_mul_right (hM t hvt) _)
        _ = exp (M + 1) * exp (-1) ^ (j + 1) := by
            rw [one_mul, ← exp_nsmul, ← exp_nsmul, ← exp_add, ← exp_add]
            congr 1; simp; ring

/-- **L1.** At a place over `ξ = 0`, `v(D x) ≤ v(x)` for all `x`. -/
theorem val_D_le_of_over_X (hw : w.asIdeal.under ℂ[X] = Ideal.span {X}) (x : F) :
    w.valuation F (D x) ≤ w.valuation F x := by
  let v0 : HeightOneSpectrum ℂ[X] :=
    ⟨Ideal.span {X}, (Ideal.span_singleton_prime X_ne_zero).2 prime_X, by simp⟩
  haveI : w.asIdeal.LiesOver v0.asIdeal := ⟨hw.symm⟩
  set e := w.asIdeal.ramificationIdx ℂ[X]
  set ξ := algebraMap ℂ[X] F X with hξ
  have hvξ : w.valuation F ξ = exp (-(e : ℤ)) := by
    rw [hξ, IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) F,
      ← HeightOneSpectrum.valuation_liesOver F v0 w, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_singleton v0 X_ne_zero rfl, ← exp_nsmul]
    congr 1; simp [e]
  have hξmem : w.valuation F ξ < 1 := by
    rw [hξ, IsScalarTower.algebraMap_apply ℂ[X] (ringOfIntegers ℂ F) F,
      HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
    have : X ∈ w.asIdeal.under ℂ[X] := by rw [hw]; exact Ideal.subset_span rfl
    exact this
  have he0 : e ≠ 0 := by
    intro h; rw [hvξ, h] at hξmem; simp at hξmem
  have hres : ∀ y, w.valuation F y ≤ 1 → ∃ c, D c = 0 ∧ w.valuation F (y - c) < 1 := by
    intro y hy
    obtain ⟨c, hc⟩ := exists_const_val_sub_lt w y hy
    exact ⟨_, D_const D hD c, hc⟩
  obtain ⟨γ, hγ⟩ := exists_bound D hD w
  have hint := tame (w.valuation F) D hres ξ e (D_xi D hD) hvξ (val_natCast w e he0) γ hγ
  -- extend to all `x`
  rcases le_or_gt (w.valuation F x) 1 with hx | hx
  · exact hint x hx
  have hξ0 : ξ ≠ 0 := by intro h; rw [h, map_zero] at hvξ; exact exp_ne_zero hvξ.symm
  have hvx0 : w.valuation F x ≠ 0 := by intro h; rw [h] at hx; exact not_lt.2 zero_le hx
  set m : ℕ := (log (w.valuation F x)).toNat
  have hy : w.valuation F (ξ ^ m * x) ≤ 1 := by
    rw [map_mul, map_pow, hvξ, ← exp_log hvx0, ← exp_nsmul, ← exp_add, ← exp_zero, exp_le_exp]
    have : (0 : ℤ) ≤ log (w.valuation F x) := by
      rw [← exp_le_exp, exp_log hvx0, exp_zero]; exact hx.le
    have h1 : (m : ℤ) = log (w.valuation F x) := Int.toNat_of_nonneg this
    have he1 : (1 : ℤ) ≤ e := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he0
    simp only [smul_neg, nsmul_eq_mul]
    nlinarith
  have hDy := hint _ hy
  have hDxi : D (ξ ^ m) = (m : F) * ξ ^ m := by
    rw [Derivation.leibniz_pow, D_xi D hD, smul_eq_mul, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · rw [← pow_succ, Nat.sub_add_cancel h]
  have hDx : D x = D (ξ ^ m * x) / ξ ^ m - m * x := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDxi]
    field_simp
    ring
  rw [hDx]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_div₀]
    calc w.valuation F (D (ξ ^ m * x)) / w.valuation F (ξ ^ m)
        ≤ w.valuation F (ξ ^ m * x) / w.valuation F (ξ ^ m) := by
          gcongr
          exact zero_le
      _ = w.valuation F x := by
          rw [map_mul, mul_div_right_comm,
            div_self ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ hξ0)), one_mul]
  · rw [map_mul]
    calc _ ≤ 1 * w.valuation F x := mul_le_mul_left (valuation_natCast_le_one _ _) _
      _ = _ := one_mul _


/-- **L2.** At an unramified place not over `ξ = 0`, `D` preserves integrality. -/
theorem val_D_le_one_of_unram (hw : w.asIdeal.under ℂ[X] ≠ Ideal.span {X})
    (he : w.asIdeal.ramificationIdx ℂ[X] = 1) (x : F) (hx : w.valuation F x ≤ 1) :
    w.valuation F (D x) ≤ 1 := by
  have hne : w.asIdeal.under ℂ[X] ≠ ⊥ := Ideal.under_ne_bot ℂ[X] w.ne_bot
  obtain ⟨a, ha⟩ := exists_eq_span_X_sub_C _ hne
  have ha0 : a ≠ 0 := by rintro rfl; apply hw; rw [ha]; simp
  let v0 : HeightOneSpectrum ℂ[X] :=
    ⟨Ideal.span {X - C a}, (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).2
      (prime_X_sub_C a), by simp [X_sub_C_ne_zero]⟩
  haveI : w.asIdeal.LiesOver v0.asIdeal := ⟨ha.symm⟩
  have hval : ∀ q : ℂ[X], w.valuation F (algebraMap ℂ[X] F q) = v0.intValuation q := by
    intro q
    rw [IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) F,
      ← HeightOneSpectrum.valuation_liesOver F v0 w, he, pow_one,
      HeightOneSpectrum.valuation_of_algebraMap]
  set ξ := algebraMap ℂ[X] F X with hξ
  set π := algebraMap ℂ[X] F (X - C a) with hπdef
  have hvπ : w.valuation F π = exp (-((1 : ℕ) : ℤ)) := by
    rw [hπdef, hval, HeightOneSpectrum.intValuation_singleton v0 (X_sub_C_ne_zero a) rfl]
    simp
  have hvξ : w.valuation F ξ = 1 := by
    rw [hξ, hval, HeightOneSpectrum.intValuation_eq_one_iff]
    change X ∉ Ideal.span {X - C a}
    rw [Ideal.mem_span_singleton, dvd_iff_isRoot]
    simpa using ha0
  have hξ0 : ξ ≠ 0 := by intro h; rw [h, map_zero] at hvξ; exact zero_ne_one hvξ
  have hπ0 : π ≠ 0 := by intro h; rw [h, map_zero] at hvπ; exact exp_ne_zero hvπ.symm
  have hDπ : D π = ξ := by
    rw [hπdef, map_sub, map_sub, hD (C a), D_xi D hD]; simp [ξ]
  let D' : Derivation ℤ F F := (π / ξ) • D
  have hD' : ∀ y, D' y = π / ξ * D y := fun y => rfl
  have hD'π : D' π = π := by rw [hD', hDπ, div_mul_cancel₀ _ hξ0]
  have hvc : w.valuation F (π / ξ) = exp (-1) := by
    rw [map_div₀, hvπ, hvξ, div_one]; simp
  have hres : ∀ y, w.valuation F y ≤ 1 → ∃ c, D' c = 0 ∧ w.valuation F (y - c) < 1 := by
    intro y hy
    obtain ⟨c, hc⟩ := exists_const_val_sub_lt w y hy
    exact ⟨_, by rw [hD', D_const D hD c, mul_zero], hc⟩
  obtain ⟨γ, hγ⟩ := exists_bound D hD w
  have hγ' : ∀ y, w.valuation F y ≤ 1 → w.valuation F (D' y) ≤ exp γ * w.valuation F y := by
    intro y hy
    rw [hD', map_mul, hvc]
    calc exp (-1) * w.valuation F (D y) ≤ 1 * w.valuation F (D y) := by
          gcongr; rw [← exp_zero, exp_le_exp]; omega
      _ ≤ _ := by rw [one_mul]; exact hγ y hy
  have hint := tame (w.valuation F) D' hres π 1 hD'π hvπ (by simp) γ hγ'
  obtain ⟨c, hc⟩ := exists_const_val_sub_lt w x hx
  have hDy : D x = D (x - algebraMap ℂ F c) := by rw [map_sub, D_const D hD, sub_zero]
  have h1 := hint _ hc.le
  rw [hD', map_mul, hvc] at h1
  have h2 := h1.trans (le_exp_neg_one_of_lt_one hc)
  rw [hDy]
  by_contra hlt
  push Not at hlt
  have : exp (-1) * 1 < exp (-1) * w.valuation F (D (x - algebraMap ℂ F c)) :=
    mul_lt_mul_of_pos_left hlt (by simp)
  rw [mul_one] at this
  exact absurd h2 (not_le.2 this)

theorem over_X_data (hw : w.asIdeal.under ℂ[X] = Ideal.span {X}) :
    ∃ e : ℕ, e ≠ 0 ∧ w.valuation F (algebraMap ℂ[X] F X) = exp (-(e : ℤ)) := by
  let v0 : HeightOneSpectrum ℂ[X] :=
    ⟨Ideal.span {X}, (Ideal.span_singleton_prime X_ne_zero).2 prime_X, by simp⟩
  haveI : w.asIdeal.LiesOver v0.asIdeal := ⟨hw.symm⟩
  set e := w.asIdeal.ramificationIdx ℂ[X]
  have hvξ : w.valuation F (algebraMap ℂ[X] F X) = exp (-(e : ℤ)) := by
    rw [IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) F,
      ← HeightOneSpectrum.valuation_liesOver F v0 w, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_singleton v0 X_ne_zero rfl, ← exp_nsmul]
    congr 1; simp [e]
  have hξmem : w.valuation F (algebraMap ℂ[X] F X) < 1 := by
    rw [IsScalarTower.algebraMap_apply ℂ[X] (ringOfIntegers ℂ F) F,
      HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
    have : X ∈ w.asIdeal.under ℂ[X] := by rw [hw]; exact Ideal.subset_span rfl
    exact this
  refine ⟨e, fun h => ?_, hvξ⟩
  rw [hvξ, h] at hξmem; simp at hξmem

/-- Exact order of `D r` at a place over `ξ = 0`. -/
theorem exact_over_X (hw : w.asIdeal.under ℂ[X] = Ideal.span {X}) (r : F) (hr0 : r ≠ 0)
    (hr : w.valuation F r ≠ 1) : w.valuation F (D r) = w.valuation F r := by
  obtain ⟨e, he0, hvξ⟩ := over_X_data D hD w hw
  have hres : ∀ y, w.valuation F y ≤ 1 → ∃ c, D c = 0 ∧ w.valuation F (y - c) < 1 := by
    intro y hy
    obtain ⟨c, hc⟩ := exists_const_val_sub_lt w y hy
    exact ⟨_, D_const D hD c, hc⟩
  exact tame_exact (w.valuation F) D hres _ e (D_xi D hD) hvξ (val_natCast w e he0)
    (val_natCast w) (fun x _ => val_D_le_of_over_X D hD w hw x) r hr0 hr

/-- At an unramified place not over `0`, `D r ≠ 0` if `r` has a zero or a pole. -/
theorem D_ne_zero_unram (hw : w.asIdeal.under ℂ[X] ≠ Ideal.span {X})
    (he : w.asIdeal.ramificationIdx ℂ[X] = 1) (r : F) (hr0 : r ≠ 0)
    (hr : w.valuation F r ≠ 1) : D r ≠ 0 := by
  have hne : w.asIdeal.under ℂ[X] ≠ ⊥ := Ideal.under_ne_bot ℂ[X] w.ne_bot
  obtain ⟨a, ha⟩ := exists_eq_span_X_sub_C _ hne
  have ha0 : a ≠ 0 := by rintro rfl; apply hw; rw [ha]; simp
  let v0 : HeightOneSpectrum ℂ[X] :=
    ⟨Ideal.span {X - C a}, (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).2
      (prime_X_sub_C a), by simp [X_sub_C_ne_zero]⟩
  haveI : w.asIdeal.LiesOver v0.asIdeal := ⟨ha.symm⟩
  have hval : ∀ q : ℂ[X], w.valuation F (algebraMap ℂ[X] F q) = v0.intValuation q := by
    intro q
    rw [IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) F,
      ← HeightOneSpectrum.valuation_liesOver F v0 w, he, pow_one,
      HeightOneSpectrum.valuation_of_algebraMap]
  set ξ := algebraMap ℂ[X] F X with hξ
  set π := algebraMap ℂ[X] F (X - C a) with hπdef
  have hvπ : w.valuation F π = exp (-((1 : ℕ) : ℤ)) := by
    rw [hπdef, hval, HeightOneSpectrum.intValuation_singleton v0 (X_sub_C_ne_zero a) rfl]
    simp
  have hvξ : w.valuation F ξ = 1 := by
    rw [hξ, hval, HeightOneSpectrum.intValuation_eq_one_iff]
    change X ∉ Ideal.span {X - C a}
    rw [Ideal.mem_span_singleton, dvd_iff_isRoot]
    simpa using ha0
  have hξ0 : ξ ≠ 0 := by intro h; rw [h, map_zero] at hvξ; exact zero_ne_one hvξ
  have hDπ : D π = ξ := by
    rw [hπdef, map_sub, map_sub, hD (C a), D_xi D hD]; simp [ξ]
  let D' : Derivation ℤ F F := (π / ξ) • D
  have hD' : ∀ y, D' y = π / ξ * D y := fun y => rfl
  have hD'π : D' π = π := by rw [hD', hDπ, div_mul_cancel₀ _ hξ0]
  have hvc : w.valuation F (π / ξ) = exp (-1) := by
    rw [map_div₀, hvπ, hvξ, div_one]; simp
  have hres : ∀ y, w.valuation F y ≤ 1 → ∃ c, D' c = 0 ∧ w.valuation F (y - c) < 1 := by
    intro y hy
    obtain ⟨c, hc⟩ := exists_const_val_sub_lt w y hy
    exact ⟨_, by rw [hD', D_const D hD c, mul_zero], hc⟩
  obtain ⟨γ, hγ⟩ := exists_bound D hD w
  have hγ' : ∀ y, w.valuation F y ≤ 1 → w.valuation F (D' y) ≤ exp γ * w.valuation F y := by
    intro y hy
    rw [hD', map_mul, hvc]
    calc exp (-1) * w.valuation F (D y) ≤ 1 * w.valuation F (D y) := by
          gcongr; rw [← exp_zero, exp_le_exp]; omega
      _ ≤ _ := by rw [one_mul]; exact hγ y hy
  have hint := tame (w.valuation F) D' hres π 1 hD'π hvπ (by simp) γ hγ'
  have hex := tame_exact (w.valuation F) D' hres π 1 hD'π hvπ (by simp) (val_natCast w) hint
    r hr0 hr
  intro h0
  rw [hD', h0, mul_zero, map_zero] at hex
  exact hr0 ((Valuation.zero_iff _).1 hex.symm)

end DC1.CoverGmAux
