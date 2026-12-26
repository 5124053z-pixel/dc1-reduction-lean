import Mathlib

/-!
# Common setup: `F` a finite extension of `ℂ(X)`, `B` the integral closure of `ℂ[X]` in `F`
-/

namespace DC1.CoverGmAux

open Polynomial FunctionField IsDedekindDomain WithZero

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Algebra ℂ F] [Algebra ℂ[X] F] [IsScalarTower ℂ ℂ[X] F]
  [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ[X] (RatFunc ℂ) F] [FunctionField ℂ F]

instance instTorsionFreeB : Module.IsTorsionFree ℂ[X] (ringOfIntegers ℂ F) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr (ringOfIntegers.algebraMap_injective ℂ F)

instance instTorsionFreeF : Module.IsTorsionFree ℂ[X] F := by
  rw [Module.isTorsionFree_iff_algebraMap_injective, IsScalarTower.algebraMap_eq ℂ[X] (RatFunc ℂ) F]
  exact (algebraMap (RatFunc ℂ) F).injective.comp (IsFractionRing.injective ℂ[X] (RatFunc ℂ))

instance instFreeB : Module.Free ℂ[X] (ringOfIntegers ℂ F) :=
  IsIntegralClosure.module_free ℂ[X] (RatFunc ℂ) F _

instance instFiniteB : Module.Finite ℂ[X] (ringOfIntegers ℂ F) :=
  IsIntegralClosure.finite ℂ[X] (RatFunc ℂ) F _

/-- Every element of `B` is congruent to a constant modulo a maximal ideal `w`. -/
theorem exists_const_sub_mem (w : HeightOneSpectrum (ringOfIntegers ℂ F))
    (b : ringOfIntegers ℂ F) : ∃ c : ℂ, b - algebraMap ℂ _ c ∈ w.asIdeal := by
  haveI : w.asIdeal.IsMaximal := w.isMaximal
  letI : Field (ringOfIntegers ℂ F ⧸ w.asIdeal) := Ideal.Quotient.field _
  haveI : Algebra.FiniteType ℂ[X] (ringOfIntegers ℂ F) := inferInstance
  haveI : Algebra.FiniteType ℂ (ringOfIntegers ℂ F) := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType ℂ ℂ[X]) inferInstance
  haveI : Module.Finite ℂ (ringOfIntegers ℂ F ⧸ w.asIdeal) :=
    finite_of_finite_type_of_isJacobsonRing ℂ _
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := ℂ) (K := ringOfIntegers ℂ F ⧸ w.asIdeal)).2 (Ideal.Quotient.mk _ b)
  refine ⟨c, ?_⟩
  rw [← Ideal.Quotient.eq, ← hc]
  rfl


section Val

variable (w : HeightOneSpectrum (ringOfIntegers ℂ F))

theorem val_coe_le_one (b : ringOfIntegers ℂ F) : w.valuation F (b : F) ≤ 1 := by
  rw [show (b : F) = algebraMap (ringOfIntegers ℂ F) F b from rfl,
    HeightOneSpectrum.valuation_of_algebraMap]
  exact w.intValuation_le_one b

theorem val_poly_le_one (p : ℂ[X]) : w.valuation F (algebraMap ℂ[X] F p) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply ℂ[X] (ringOfIntegers ℂ F) F]
  exact val_coe_le_one w _

theorem val_const_le_one (c : ℂ) : w.valuation F (algebraMap ℂ F c) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] F]
  exact val_poly_le_one w _

theorem val_const (c : ℂ) (hc : c ≠ 0) : w.valuation F (algebraMap ℂ F c) = 1 := by
  have h1 := val_const_le_one w c
  have h2 := val_const_le_one w c⁻¹
  have h3 : w.valuation F (algebraMap ℂ F c) * w.valuation F (algebraMap ℂ F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  by_contra hne
  have hlt : w.valuation F (algebraMap ℂ F c) < 1 := lt_of_le_of_ne h1 hne
  have : w.valuation F (algebraMap ℂ F c) * w.valuation F (algebraMap ℂ F c⁻¹) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [h3] at this
  exact lt_irrefl _ this

theorem val_natCast (k : ℕ) (hk : k ≠ 0) : w.valuation F (k : F) = 1 := by
  rw [← map_natCast (algebraMap ℂ F)]
  exact val_const w _ (by exact_mod_cast hk)

/-- The residue field at `w` is `ℂ`, at the level of `F`. -/
theorem exists_const_val_sub_lt (x : F) (hx : w.valuation F x ≤ 1) :
    ∃ c : ℂ, w.valuation F (x - algebraMap ℂ F c) < 1 := by
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w x hx
  obtain ⟨c₁, hc₁⟩ := exists_const_sub_mem w n
  obtain ⟨c₂, hc₂⟩ := exists_const_sub_mem w d.1
  have hd : d.1 ∉ w.asIdeal := d.2
  have hc₂0 : c₂ ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero] at hc₂
    exact hd hc₂
  refine ⟨c₁ / c₂, ?_⟩
  set dd : ringOfIntegers ℂ F := d.1
  have hvd : w.valuation F (algebraMap _ F dd) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact hd
  have hmem : n - algebraMap ℂ _ (c₁ / c₂) * dd ∈ w.asIdeal := by
    have : n - algebraMap ℂ _ (c₁ / c₂) * dd =
        (n - algebraMap ℂ _ c₁) - algebraMap ℂ _ (c₁ / c₂) * (dd - algebraMap ℂ _ c₂) := by
      rw [mul_sub, ← map_mul, div_mul_cancel₀ _ hc₂0]; ring
    rw [this]
    exact w.asIdeal.sub_mem hc₁ (w.asIdeal.mul_mem_left _ hc₂)
  have hlt : w.valuation F (algebraMap _ F (n - algebraMap ℂ _ (c₁ / c₂) * dd)) < 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact (w.intValuation_lt_one_iff_mem _).2 hmem
  have hd0 : algebraMap _ F dd ≠ 0 := by
    intro h; rw [h, map_zero] at hvd; exact zero_ne_one hvd
  have : x - algebraMap ℂ F (c₁ / c₂) =
      algebraMap _ F (n - algebraMap ℂ _ (c₁ / c₂) * dd) / algebraMap _ F dd := by
    rw [eq_div_iff hd0, map_sub, map_mul, ← hnd, ← IsScalarTower.algebraMap_apply]
    ring
  rw [this, map_div₀, hvd, div_one]
  exact hlt

end Val

end DC1.CoverGmAux
