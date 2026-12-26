import DC1.H1C.InfC
import DC1.H1C.MuZero

/-!
# The coordinate `s` at `x = ∞` with `x = c + 1/s`, and `μ₀ = O(1/x)`

* `xS c = c + 1/s`, `wS c = 1/xS c = s/(1 + cs)` (so `t = 1/x = wS(s)`).
* `Ψ_muZero` : `Ψ μ₀ ∈ s ℂ[[s]]`, from `deg r ≤ b - 1` (the lowest shift of `T` at `∞`) and
  `deg σ = b`.
* `nu_bound` : `lser (xS' · μ₀(xS)) ∈ s^{-1} ℂ[[s]]`.
* `g1_bound` : `lser (wS' · (β/x)(wS)) - β/s ∈ ℂ[[s]]`.
-/

noncomputable section

namespace DC1.H1C

open DC1 DC1.HalfInt DC1.H1Band DC1.H1B AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity
  OreLocalization Polynomial
open scoped nonZeroDivisors

local notation "ι" => algebraMap ℂ[X] Kt

set_option synthInstance.maxHeartbeats 400000

/-! ## Inverses and exact orders -/

theorem hasOrd_inv {u : LS} {n : ℤ} (hu : HasOrd u n) : HasOrd u⁻¹ (-n) := by
  have hu0 := hu.ne_zero
  have hi0 : u⁻¹ ≠ 0 := inv_ne_zero hu0
  have hmo : u.order = n := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hu.coeff_ne)
    ((mem_ballLS_iff hu0).1 hu.1)
  have h := HahnSeries.order_mul hu0 hi0
  rw [mul_inv_cancel₀ hu0, HahnSeries.order_one, hmo] at h
  have : u⁻¹.order = -n := by linarith
  rw [← this]; exact hasOrd_order hi0

theorem HasOrd.order_eq {u : LS} {n : ℤ} (hu : HasOrd u n) : u.order = n :=
  le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hu.coeff_ne) ((mem_ballLS_iff hu.ne_zero).1 hu.1)

/-! ## `μ₀` at `∞` -/

theorem lser_eq_Φ (f : Kt) : lser f = Found.Φ f := rfl

theorem lser_invK (f : Kt) : lser (ThmX.invK f) = Ψ f := by
  rw [lser_eq_Φ]; exact ThmX.Φ_invK_apply f

theorem hasOrd_φinf {σ : ℂ[X]} (hσ : σ ≠ 0) : HasOrd (φinf σ) (-(σ.natDegree : ℤ)) := by
  refine hasOrd_of_coeff (fun m hm => ?_) ?_
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
    rw [hn, φinf_coeff]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [φinf_coeff]; exact leadingCoeff_ne_zero.2 hσ

theorem Ψ_muZero {y : CElt} {a b a' b' : ℕ} (X : XSide y a b a' b') (ha : 1 ≤ a) :
    Ψ (muZero X) ∈ ballLS 1 := by
  have hσ := xside_sigma_ne_zero X ha
  set r := (coeffs X.T).coeff (a - 1)
  have hr : Ψ r ∈ ballLS (1 - b) := fun n hn =>
    low_vanish_inf X.lowT.1 (a - 1) n (by push_cast [Nat.cast_sub ha]; omega)
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hd : HasOrd (Ψ ((a : Kt) * ι X.σ)) (-(b : ℤ)) := by
    rw [map_mul, map_natCast, Ψ_poly]
    have hφ := hasOrd_φinf hσ
    rw [X.degσ] at hφ
    have h1 : HasOrd ((a : LaurentSeries ℂ)) 0 := by
      rw [← map_natCast (HahnSeries.C (R := ℂ) (Γ := ℤ)), HahnSeries.C_apply]
      exact hasOrd_of_coeff (single_mem_ballLS le_rfl _) (by simp [ha0])
    have := hasOrd_mul h1 hφ
    rwa [zero_add] at this
  have h' := mul_mem_ballLS (Submodule.neg_mem _ hr) (hasOrd_inv hd).1
  rw [show (1 - (b : ℤ)) + -(-(b : ℤ)) = 1 by ring] at h'
  rw [muZero, div_eq_mul_inv, map_mul, map_neg, map_inv₀]
  exact h'

/-! ## The coordinate `s` -/

/-- `x = c + 1/s`. -/
def xS (c : ℂ) : Kt := algebraMap ℂ Kt c + (ι X)⁻¹

/-- `1 + c s`. -/
def oneCS (c : ℂ) : ℂ[X] := 1 + C c * X

theorem oneCS_eval (c : ℂ) : (oneCS c).eval 0 = 1 := by simp [oneCS]

theorem oneCS_ne (c : ℂ) : (ι (oneCS c) : Kt) ≠ 0 := by
  refine Found.algebraMap_ne_zero ?_
  intro h; have := oneCS_eval c; rw [h, eval_zero] at this; exact zero_ne_one this

theorem ι_oneCS (c : ℂ) : (ι (oneCS c) : Kt) = 1 + algebraMap ℂ Kt c * ι X := by
  rw [oneCS, map_add, map_one, map_mul, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]

theorem xS_eq (c : ℂ) : xS c = ι (oneCS c) * (ι X)⁻¹ := by
  rw [xS, ι_oneCS, add_mul, one_mul, mul_assoc, mul_inv_cancel₀ X_ne_zeroK, mul_one, add_comm]

theorem xS_ne (c : ℂ) : xS c ≠ 0 := by
  rw [xS_eq]; exact mul_ne_zero (oneCS_ne c) (inv_ne_zero X_ne_zeroK)

theorem dKt_xS (c : ℂ) : dKt (xS c) = -((ι X) ^ 2)⁻¹ := by
  rw [xS, map_add, dKt_Xinv, dKt_const, zero_add]

theorem dKt_xS_ne (c : ℂ) : dKt (xS c) ≠ 0 := by
  rw [dKt_xS]; exact neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ X_ne_zeroK))

/-- `t = s/(1 + cs)`. -/
def wS (c : ℂ) : Kt := (xS c)⁻¹

theorem wS_eq (c : ℂ) : wS c = ι X * (ι (oneCS c))⁻¹ := by
  rw [wS, xS_eq, mul_inv, inv_inv, mul_comm]

theorem dKt_wS (c : ℂ) : dKt (wS c) = ((ι X) ^ 2)⁻¹ * (xS c ^ 2)⁻¹ := by
  rw [wS, Derivation.leibniz_inv, dKt_xS, smul_eq_mul]
  ring

theorem dKt_wS_ne (c : ℂ) : dKt (wS c) ≠ 0 := by
  rw [dKt_wS]
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ X_ne_zeroK)) (inv_ne_zero (pow_ne_zero _ (xS_ne c)))

theorem isU0_oneCS_inv (c : ℂ) : IsU0 (lser (ι (oneCS c)))⁻¹ :=
  (isU0_lser_ι (by rw [oneCS_eval]; exact one_ne_zero)).inv

theorem lser_wS (c : ℂ) : lser (wS c) = HahnSeries.single 1 1 * (lser (ι (oneCS c)))⁻¹ := by
  rw [wS_eq, map_mul, map_inv₀, lser_X]

theorem lser_wS_mem (c : ℂ) : lser (wS c) ∈ ballLS 1 := by
  rw [lser_wS]
  have := mul_mem_ballLS (single_mem_ballLS (le_refl (1 : ℤ)) (1 : ℂ)) (isU0_oneCS_inv c).1
  rwa [add_zero] at this

theorem lser_wS_hasOrd (c : ℂ) : HasOrd (lser (wS c)) 1 := by
  rw [lser_wS]
  have h1 : HasOrd (HahnSeries.single (1 : ℤ) (1 : ℂ)) 1 :=
    hasOrd_of_coeff (single_mem_ballLS le_rfl 1) (by simp)
  have h2 : HasOrd (lser (ι (oneCS c)))⁻¹ 0 :=
    hasOrd_of_coeff (isU0_oneCS_inv c).1 (isU0_oneCS_inv c).2
  have := hasOrd_mul h1 h2
  rwa [add_zero] at this

theorem lser_wS_ne (c : ℂ) : lser (wS c) ≠ 0 := (lser_wS_hasOrd c).ne_zero

theorem lser_wS_coeff (c : ℂ) : (lser (wS c)).coeff 1 ≠ 0 := (lser_wS_hasOrd c).coeff_ne

theorem compK_wS_Xinv (c : ℂ) : compK (wS c) (dKt_wS_ne c) (ι X)⁻¹ = xS c := by
  rw [map_inv₀, compK_X, wS, inv_inv]

theorem compK_xS_eq (c : ℂ) (f : Kt) :
    compK (xS c) (dKt_xS_ne c) f = compK (wS c) (dKt_wS_ne c) (ThmX.invK f) := by
  rw [invK_eq_compK, compK_comp]
  exact compK_congr (compK_wS_Xinv c).symm _ _ f

theorem zPull_xS_eq (c : ℂ) (P : Rt) :
    zPull (xS c) (dKt_xS_ne c) P = zPull (wS c) (dKt_wS_ne c) (ThmX.ιInf P) := by
  rw [ιInf_eq_zPull, zPull_comp]
  exact zPull_congr (compK_wS_Xinv c).symm _ _ P

/-- `lser (compK wS f) = ψ (lser f)`. -/
theorem lser_compK_wS (c : ℂ) (f : Kt) :
    lser (compK (wS c) (dKt_wS_ne c) f) = psi (lser (wS c)) (lser_wS_mem c) (lser_wS_ne c) (lser f) :=
  (psi_lser_compK (dKt_wS_ne c) (lser_wS_mem c) (lser_wS_ne c) f).symm

/-! ## The two gauges -/

theorem lser_Xinv_sq : lser (((ι X) ^ 2)⁻¹) = HahnSeries.single (-2) 1 := by
  rw [map_inv₀, map_pow, lser_X, HahnSeries.single_pow, one_pow]
  refine inv_eq_of_mul_eq_one_left ?_
  rw [HahnSeries.single_mul_single]; simp

/-- `ν = xS' · μ₀(xS) = O(1/s)`. -/
theorem nu_bound {y : CElt} {a b a' b' : ℕ} (X : XSide y a b a' b') (ha : 1 ≤ a) (c : ℂ) :
    lser (dKt (xS c) * compK (xS c) (dKt_xS_ne c) (muZero X)) ∈ ballLS (-1) := by
  rw [map_mul, dKt_xS, map_neg, lser_Xinv_sq, compK_xS_eq, lser_compK_wS, lser_invK]
  have h1 := (psi_mem_ballLS_iff (lser_wS_mem c) (lser_wS_ne c) (lser_wS_coeff c) 1 _).2
    (Ψ_muZero X ha)
  have := mul_mem_ballLS (Submodule.neg_mem _ (single_mem_ballLS (le_refl (-2 : ℤ)) (1 : ℂ))) h1
  rwa [show (-2 : ℤ) + 1 = -1 by norm_num] at this

theorem lser_betaT' (β : ℂ) : lser (betaT β) = HahnSeries.single (-1) β := by
  rw [lser_betaT, tinv, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

/-- `wS' · (β/t)(wS) = β/s - βc/(1 + cs)`. -/
theorem g1_eq (c β : ℂ) :
    dKt (wS c) * compK (wS c) (dKt_wS_ne c) (betaT β) =
      betaT β - algebraMap ℂ Kt (β * c) * (ι (oneCS c))⁻¹ := by
  rw [betaT, map_mul, AlgHom.commutes, map_inv₀, compK_X, dKt_wS, wS, inv_inv, xS_eq]
  have h1 := oneCS_ne c
  rw [ι_oneCS] at h1 ⊢
  rw [map_mul]
  have h1' : 1 + ι X * algebraMap ℂ Kt c ≠ 0 := by rwa [mul_comm]
  have hX := X_ne_zeroK
  field_simp
  ring

theorem g1_bound (c β : ℂ) :
    lser (dKt (wS c) * compK (wS c) (dKt_wS_ne c) (betaT β)) - HahnSeries.single (-1) β ∈
      ballLS 0 := by
  rw [g1_eq, map_sub, lser_betaT', sub_sub_cancel_left, map_mul, lser_algebraMap_C]
  refine Submodule.neg_mem _ ?_
  have := mul_mem_ballLS (C_mem_ballLS (β * c)) (isU0_oneCS_inv c).1
  rw [map_inv₀]
  rwa [add_zero] at this

end DC1.H1C
