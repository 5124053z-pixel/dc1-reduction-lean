import DC1.H1E.Gauge
import DC1.H1C.Descend

/-!
# `renorm_inv'`: the invariant 1-form `(μ - μ₀) dx` is `φ(z) dz`

The `∂^{a-1}` coefficient of `gaugeR μ T` is `r + a σ μ` (`gaugeR_top`); rotation invariance of the
two top coefficients gives `ρ(ν) = ζ⁻¹ ν` for `ν = μ - μ₀ = (r + a σ μ)/(a σ)`; with `ρ(z') = ζ⁻¹ z'`
the function `ν / z'` is invariant, hence (by `descend` applied to the order-0 operator `ν / z'`)
of the form `g(z)`.
-/

noncomputable section

namespace DC1.H1C

open DC1 DC1.H1E DC1.H1B AlgebraicAnalysis Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

/-- A rotation-invariant function is a function of `z = (x - c)^{-e}`. -/
theorem invariant_fun_descends (c : ℂ) {e : ℕ} (he : 0 < e) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ e)
    (hζ0 : ζ ≠ 0) {w : Kt} (hw : affC ζ c hζ0 w = w) :
    ∃ g : Kt, compK (zK c e) (dKt_zK_ne_zero c he) g = w := by
  by_cases h0 : w = 0
  · exact ⟨0, by rw [map_zero, h0]⟩
  have hL : RotInvAt ζ c hζ0 (ncR w) := by
    intro j
    rw [coeffs_ncR, coeff_C]
    split_ifs with hj
    · subst hj; rw [pow_zero, one_smul]; exact hw
    · rw [map_zero, smul_zero]
  obtain ⟨Lz, hLz⟩ := descend c he hζ hζ0 hL
  have hLz0 : Lz ≠ 0 := by
    rintro rfl
    rw [map_zero] at hLz
    exact h0 (ncR_injective (by rw [← hLz, map_zero]))
  obtain ⟨ho, hl⟩ := zPull_ord_lead (dKt_zK_ne_zero c he) hLz0
  rw [hLz, ordR_ncR] at ho
  rw [hLz, lead_ncR h0, ← ho, pow_zero, mul_one] at hl
  exact ⟨lead Lz, hl.symm⟩

theorem affC_dKt_zK (l c : ℂ) (hl : l ≠ 0) {e : ℕ} (hle : l ^ e = 1) :
    affC l c hl (dKt (zK c e)) = algebraMap ℂ Kt l⁻¹ * dKt (zK c e) := by
  have := dKt_affK l (c - l * c) hl (zK c e)
  rw [show affK l (c - l * c) hl (zK c e) = zK c e from affC_zK l c hl hle] at this
  change affC l c hl (dKt (zK c e)) = _
  calc affC l c hl (dKt (zK c e))
      = algebraMap ℂ Kt l⁻¹ * (algebraMap ℂ Kt l * affC l c hl (dKt (zK c e))) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hl, map_one, one_mul]
    _ = algebraMap ℂ Kt l⁻¹ * dKt (zK c e) := by rw [← this]

/-- **Sub-node 1** (`DC1.H1C.renorm_inv`). -/
theorem renorm_inv' {y : CElt} {a b a' b' : ℕ} (X : XSide y a b a' b') (e : ℕ) (c ζ : ℂ) (μ : Kt)
    (ha : 1 ≤ a) (hg : GaugeInv X e c ζ μ) (he : 0 < e) :
    ∃ φ₁ : Kt, μ + dKt (zK c e) * compK (zK c e) (dKt_zK_ne_zero c he) φ₁ = muZero X := by
  obtain ⟨hζ, hζ0, hT, -⟩ := hg
  set σK := ι X.σ with hσKdef
  set r := (coeffs X.T).coeff (a - 1) with hrdef
  have hσK : σK ≠ 0 := Found.algebraMap_ne_zero (xside_sigma_ne_zero X ha)
  have hlow : LowR (a + 1) X.T := fun k hk =>
    coeff_eq_zero_of_natDegree_lt (by have := X.ordT; rw [ordR] at this; omega)
  obtain ⟨t1, t2⟩ := gaugeR_top μ ha hlow
  rw [X.lcT] at t1 t2
  have i1 := hT a
  have i2 := hT (a - 1)
  rw [t1] at i1
  rw [t2] at i2
  change affC ζ c hζ0 σK = ζ ^ a • σK at i1
  change affC ζ c hζ0 (r + (a : Kt) * μ * σK) = ζ ^ (a - 1) • (r + (a : Kt) * μ * σK) at i2
  set A := algebraMap ℂ Kt ζ with hAdef
  have hA : A ≠ 0 := (_root_.map_ne_zero _).2 hζ0
  have ha0 : (a : Kt) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [Algebra.smul_def, map_pow] at i1 i2
  set ν := (r + (a : Kt) * μ * σK) / ((a : Kt) * σK) with hνdef
  have hν : affC ζ c hζ0 ν = A⁻¹ * ν := by
    rw [hνdef, map_div₀, map_mul, map_natCast, i1, i2]
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, hAdef]
    have : (algebraMap ℂ Kt) ζ ≠ 0 := hA
    field_simp
  have hz := dKt_zK_ne_zero c he
  have hdz : affC ζ c hζ0 (dKt (zK c e)) = A⁻¹ * dKt (zK c e) := by
    rw [affC_dKt_zK ζ c hζ0 hζ.pow_eq_one, map_inv₀]
  set w := ν / dKt (zK c e) with hwdef
  have hw : affC ζ c hζ0 w = w := by
    rw [hwdef, map_div₀, hν, hdz]
    have := inv_ne_zero hA
    field_simp
  obtain ⟨g, hg⟩ := invariant_fun_descends c he hζ hζ0 hw
  refine ⟨-g, ?_⟩
  rw [map_neg, hg, hwdef, hνdef, muZero, ← hrdef, ← hσKdef]
  field_simp
  ring

end DC1.H1C
