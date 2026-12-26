import DC1.H1C.Renorm
import DC1.H1E.Inv
import DC1.H1E.K5

/-!
# `onerootdesc_renorm'`, `cyclic_renorm'` from the four (proved) sub-nodes

Sub-nodes 1, 2 are `DC1.H1C.renorm_inv'` (`DC1/H1E/Inv.lean`) and `DC1.H1C.renorm_K5'`
(`DC1/H1E/K5.lean`); sub-nodes 3, 4 are `renorm_inf`, `renorm_fuchs` (`Renorm.lean`, proved from
`InfE.lean`, `FuchsA.lean`).
-/

noncomputable section

namespace DC1.H1C

open DC1 DC1.HalfInt DC1.H1Band DC1.H1B AlgebraicAnalysis Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

theorem onerootdesc_renorm' (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) (X : XSide y a b a' b') (hη : Heta X.phiHat e)
    (c σ₀ ζ : ℂ) (μ : Kt) (hσ : X.σ = C σ₀ * (Polynomial.X - C c) ^ b)
    (hg : GaugeInv X e c ζ μ) (he : 0 < e) (Tz Vz : Rt)
    (hT : zPull (zK c e) (dKt_zK_ne_zero c he) Tz = gaugeR μ X.T)
    (hV : zPull (zK c e) (dKt_zK_ne_zero c he) Vz = gaugeR μ X.V) :
    ∃ (φ : Kt) (Z : Finset ℂ), (0 : ℂ) ∈ Z ∧
      FinitePartOK c e (μ + dKt (zK c e) * compK (zK c e) (dKt_zK_ne_zero c he) φ) Z ∧
      ∀ r ∈ Z, ∃ (L : Submodule ℂ LS) (M : ℕ), ballLS M ≤ L ∧ L ≤ ballLS (-(M : ℤ)) ∧
        (∀ u ∈ L, actL (transR r (gaugeR φ Tz)) u ∈ L) ∧
        (∀ u ∈ L, actL (transR r (gaugeR φ Vz)) u ∈ L) := by
  have ha := a_pos_of_hH hH
  obtain ⟨φ₁, hφ₁⟩ := renorm_inv' X e c ζ μ ha hg he
  obtain ⟨β, hL⟩ := renorm_inf y a b a' b' e hy hH X hη c ζ μ hg he Tz Vz hT hV φ₁ hφ₁
  have hσ0 : σ₀ ≠ 0 := by
    intro h; apply xside_sigma_ne_zero X ha; rw [hσ, h, map_zero, zero_mul]
  refine ⟨φ₁ + algebraMap ℂ Kt β * (ι Polynomial.X - algebraMap ℂ Kt 0)⁻¹, {0}, Finset.mem_singleton_self _,
    ?_, fun r hr => ?_⟩
  · rw [total_gauge_eq he μ φ₁ _ _ hφ₁]
    refine finitePartOK_of (fun g hg _ => renorm_K5' X ha g ?_) (fun g hg _ => reg_corr0 hg he β)
    rw [hσ]; simp [hσ0, sub_eq_zero, hg]
  · rw [Finset.mem_singleton] at hr; subst hr; exact hL

theorem cyclic_renorm' (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) (X : XSide y a b a' b') (hη : Heta X.phiHat e)
    (c σ₀ κ' ζ : ℂ) (k : ℕ) (μ : Kt) (hk : 1 ≤ k) (hka : k < a) (hκ : κ' ≠ 0)
    (hσ : X.σ = C σ₀ * (Polynomial.X - C c) ^ (a + e * k) *
        ((Polynomial.X - C c) ^ e - C κ') ^ (a - k))
    (hg : GaugeInv X e c ζ μ) (he : 0 < e) (Tz Vz : Rt)
    (hT : zPull (zK c e) (dKt_zK_ne_zero c he) Tz = gaugeR μ X.T)
    (hV : zPull (zK c e) (dKt_zK_ne_zero c he) Vz = gaugeR μ X.V) :
    ∃ (φ : Kt) (Z : Finset ℂ), (0 : ℂ) ∈ Z ∧
      FinitePartOK c e (μ + dKt (zK c e) * compK (zK c e) (dKt_zK_ne_zero c he) φ) Z ∧
      ∀ r ∈ Z, ∃ (L : Submodule ℂ LS) (M : ℕ), ballLS M ≤ L ∧ L ≤ ballLS (-(M : ℤ)) ∧
        (∀ u ∈ L, actL (transR r (gaugeR φ Tz)) u ∈ L) ∧
        (∀ u ∈ L, actL (transR r (gaugeR φ Vz)) u ∈ L) := by
  classical
  have ha : 1 ≤ a := by omega
  obtain ⟨φ₁, hφ₁⟩ := renorm_inv' X e c ζ μ ha hg he
  obtain ⟨β, hL0⟩ := renorm_inf y a b a' b' e hy hH X hη c ζ μ hg he Tz Vz hT hV φ₁ hφ₁
  obtain ⟨δ, hL1⟩ := renorm_fuchs y a b a' b' e hy hH X hη c σ₀ κ' ζ k μ hk hka hκ hσ hg he
    Tz Vz hT hV φ₁ hφ₁
  have hσ0 : σ₀ ≠ 0 := by
    intro h; apply xside_sigma_ne_zero X ha; rw [hσ, h, map_zero, zero_mul, zero_mul]
  set B : Kt := algebraMap ℂ Kt β * (ι Polynomial.X - algebraMap ℂ Kt 0)⁻¹
  set D : Kt := algebraMap ℂ Kt δ * (ι Polynomial.X - algebraMap ℂ Kt κ'⁻¹)⁻¹
  have hκi : κ'⁻¹ ≠ 0 := inv_ne_zero hκ
  refine ⟨φ₁ + B + D, {0, κ'⁻¹}, by simp, ?_, fun r hr => ?_⟩
  · rw [add_assoc, total_gauge_eq he μ φ₁ _ _ hφ₁, map_add, mul_add]
    refine finitePartOK_of (fun g hg hZ => renorm_K5' X ha g ?_) (fun g hg hZ => ?_)
    · have hzg : zval c e g ≠ κ'⁻¹ := fun h => hZ (by rw [h]; simp)
      have hd : (g - c) ^ e ≠ κ' := by
        intro h; apply hzg; rw [zval, h]
      rw [hσ]
      simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
      exact mul_ne_zero (mul_ne_zero hσ0 (pow_ne_zero _ (sub_ne_zero.2 hg)))
        (pow_ne_zero _ (sub_ne_zero.2 hd))
    · have hzg : zval c e g ≠ κ'⁻¹ := fun h => hZ (by rw [h]; simp)
      exact reg_add (reg_corr0 hg he β) (reg_corr1 hg he δ κ'⁻¹ hzg)
  · rcases Finset.mem_insert.1 hr with rfl | hr
    · refine lattice_add_reg 0 (φ₁ + B) D ?_ Tz Vz hL0
      exact reg_mul (reg_const 0 δ) (by
        rw [← ι_X_sub_C]
        exact reg_inv_poly (p := Polynomial.X - C κ'⁻¹) (by simp [hκi]))
    · rw [Finset.mem_singleton] at hr; subst hr
      have := lattice_add_reg κ'⁻¹ (φ₁ + D) B ?_ Tz Vz hL1
      · rwa [add_right_comm] at this
      · exact reg_mul (reg_const _ β) (by
          rw [← ι_X_sub_C]
          exact reg_inv_poly (p := Polynomial.X - C 0) (by simp [hκi]))

end DC1.H1C
