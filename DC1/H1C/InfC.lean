import DC1.H1C.InfB
import DC1.ThmX.InfMap

/-!
# Changes of variables for the lattice at `z = 0`

* `zPull_comp` : `w^* (z^* P) = (z ∘ w)^* P` (chain rule).
* `invK = (1/x)^*`, `ιInf = zPull (1/x)`.
* `psi_lser_compK`, `intertwine_gen` : for `w ∈ ℂ(s)` with `w(0) = 0`, the substitution
  `ψ_w : ℂ((t)) → ℂ((s))` intertwines `P` and `w^* P`.
* `gauge_space` : a gauge `ν = k/s + (regular)` is absorbed by `h = s^k E`.
-/

noncomputable section

namespace DC1.H1C

open DC1 DC1.HalfInt DC1.H1Band DC1.H1B AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity
  OreLocalization Polynomial
open scoped nonZeroDivisors

local notation "ι" => algebraMap ℂ[X] Kt

set_option synthInstance.maxHeartbeats 400000

/-! ## Composition of pull-backs -/

theorem compK_congr {z z' : Kt} (h : z = z') (hz : dKt z ≠ 0) (hz' : dKt z' ≠ 0) (f : Kt) :
    compK z hz f = compK z' hz' f := by subst h; rfl

theorem zPull_congr {z z' : Kt} (h : z = z') (hz : dKt z ≠ 0) (hz' : dKt z' ≠ 0) (P : Rt) :
    zPull z hz P = zPull z' hz' P := by subst h; rfl

theorem dKt_compK_ne {z w : Kt} (hz : dKt z ≠ 0) (hw : dKt w ≠ 0) :
    dKt (compK w hw z) ≠ 0 := by
  rw [dKt_compK]
  exact mul_ne_zero ((_root_.map_ne_zero _).2 hz) hw

theorem compK_comp {z w : Kt} (hz : dKt z ≠ 0) (hw : dKt w ≠ 0) (f : Kt) :
    compK w hw (compK z hz f) = compK (compK w hw z) (dKt_compK_ne hz hw) f := by
  have key : (compK w hw).comp (compK z hz) = compK (compK w hw z) (dKt_compK_ne hz hw) := by
    apply Kt_algHom_ext
    rw [AlgHom.comp_apply, compK_X, compK_X]
  exact congrArg (fun F : Kt →ₐ[ℂ] Kt => F f) key

theorem zPull_comp {z w : Kt} (hz : dKt z ≠ 0) (hw : dKt w ≠ 0) (P : Rt) :
    zPull w hw (zPull z hz P) = zPull (compK w hw z) (dKt_compK_ne hz hw) P := by
  have := congrArg (fun F : Rt →+* Rt => F P)
    (Rt_hom_ext (f := (zPull w hw).comp (zPull z hz))
      (g := zPull (compK w hw z) (dKt_compK_ne hz hw)) ?_ ?_)
  · exact this
  · intro c
    simp only [RingHom.comp_apply]
    rw [zPull_ncR, zPull_ncR, zPull_ncR, compK_comp]
  · simp only [RingHom.comp_apply]
    rw [zPull_dR, map_mul, zPull_ncR, zPull_dR, zPull_dR, ← mul_assoc, ← map_mul, map_inv₀,
      dKt_compK, mul_inv]

/-! ## `x ↦ 1/x` -/

theorem dKt_X : dKt (ι X) = 1 := by rw [dKt_poly, derivative_X, map_one]

theorem X_ne_zeroK : (ι X : Kt) ≠ 0 := Found.algebraMap_ne_zero X_ne_zero

theorem dKt_Xinv : dKt (ι X)⁻¹ = -((ι X) ^ 2)⁻¹ := by
  rw [Derivation.leibniz_inv, dKt_X, smul_eq_mul, mul_one, inv_pow]

theorem dKt_Xinv_ne : dKt (ι X)⁻¹ ≠ 0 := by
  rw [dKt_Xinv]; exact neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ X_ne_zeroK))

theorem invK_eq_compK (f : Kt) : ThmX.invK f = compK (ι X)⁻¹ dKt_Xinv_ne f := by
  have key : ThmX.invK = ((compK (ι X)⁻¹ dKt_Xinv_ne : Kt →ₐ[ℂ] Kt) : Kt →+* Kt) := by
    apply IsLocalization.ringHom_ext ℂ[X]⁰
    apply Polynomial.ringHom_ext
    · intro a
      show ThmX.invK (ι (C a)) = compK (ι X)⁻¹ dKt_Xinv_ne (ι (C a))
      rw [ThmX.invK_poly, compK_algebraMap]
      simp [ThmX.φ0]
    · show ThmX.invK (ι X) = compK (ι X)⁻¹ dKt_Xinv_ne (ι X)
      rw [ThmX.invK_poly, compK_X]
      simp [ThmX.φ0]
  exact congrArg (fun F : Kt →+* Kt => F f) key

theorem ιInf_eq_zPull (L : Rt) : ThmX.ιInf L = zPull (ι X)⁻¹ dKt_Xinv_ne L := by
  have := congrArg (fun F : Rt →+* Rt => F L)
    (Rt_hom_ext (f := ThmX.ιInf) (g := zPull (ι X)⁻¹ dKt_Xinv_ne) ?_ ?_)
  · exact this
  · intro c
    rw [zPull_ncR, ← invK_eq_compK]
    exact ThmX.ιInf_coeff c
  · have h1 : (dKt (ι X)⁻¹)⁻¹ = -((ι X) ^ 2) := by
      rw [inv_eq_iff_eq_inv, dKt_Xinv, neg_inv]
    rw [ThmX.ιInf_dR, zPull_dR, h1, map_neg, neg_mul]
    rfl

/-! ## Substitutions -/

section Subst

variable {w : Kt} (hw : dKt w ≠ 0) (hη1 : lser w ∈ ballLS 1) (hη0 : lser w ≠ 0)

theorem psi_lser_compK (f : Kt) : psi (lser w) hη1 hη0 (lser f) = lser (compK w hw f) := by
  have key : (psi (lser w) hη1 hη0).comp lser =
      lser.comp ((compK w hw : Kt →ₐ[ℂ] Kt) : Kt →+* Kt) := by
    apply IsLocalization.ringHom_ext ℂ[X]⁰
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      show psi (lser w) hη1 hη0 (lser (algebraMap ℂ Kt c)) = lser (compK w hw (algebraMap ℂ Kt c))
      rw [AlgHom.commutes, lser_algebraMap_C, psi_C]
    · simp only [RingHom.comp_apply]
      show psi (lser w) hη1 hη0 (lser (ι X)) = lser (compK w hw (ι X))
      rw [compK_X, lser_X, psi_X]
  exact congrArg (fun φ : Kt →+* LS => φ f) key

/-- `ψ_w ∘ P = (w^* P) ∘ ψ_w`. -/
theorem intertwine_gen (P : Rt) (v : LS) :
    psi (lser w) hη1 hη0 (actL P v) = actL (zPull w hw P) (psi (lser w) hη1 hη0 v) := by
  let S : Rt → Prop := fun P => ∀ v, psi (lser w) hη1 hη0 (actL P v) =
      actL (zPull w hw P) (psi (lser w) hη1 hη0 v)
  have hadd : ∀ P Q, S P → S Q → S (P + Q) := by
    intro P Q hP hQ v
    simp only [map_add, actL_add, LinearMap.add_apply, hP v, hQ v]
  have hmul : ∀ P Q, S P → S Q → S (P * Q) := by
    intro P Q hP hQ v
    simp only [map_mul, actL_mul, LinearMap.comp_apply]
    rw [hP, hQ]
  have hc : ∀ c, S (ncR c) := by
    intro c v
    rw [zPull_ncR, actL_ncR, actL_ncR, map_mul, psi_lser_compK hw hη1 hη0]
  have hd : S dR := by
    intro v
    rw [zPull_dR, actL_mul, LinearMap.comp_apply, actL_dR, actL_dR, actL_ncR, dLS_psi, map_inv₀,
      lser_dKt]
    have hne : dLS (lser w) ≠ 0 := by
      rw [← lser_dKt]; exact (_root_.map_ne_zero lser).2 hw
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hmono : ∀ (n : ℕ) (c : Kt), S (ncR c * dR ^ n) := by
    intro n c
    refine hmul _ _ (hc c) ?_
    induction n with
    | zero => rw [pow_zero, ← map_one ncR]; exact hc 1
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hd
  exact Found.Rt_induction hadd hmono P v

end Subst

/-! ## Exact orders -/

/-- `u` has order exactly `n`. -/
def HasOrd (u : LS) (n : ℤ) : Prop := u ∈ ballLS n ∧ u ∉ ballLS (n + 1)

theorem HasOrd.coeff_ne {u : LS} {n : ℤ} (h : HasOrd u n) : u.coeff n ≠ 0 := by
  intro h0
  apply h.2
  intro m hm
  rcases (show m < n ∨ m = n by omega) with h1 | h1
  · exact h.1 m h1
  · rw [h1]; exact h0

theorem HasOrd.ne_zero {u : LS} {n : ℤ} (h : HasOrd u n) : u ≠ 0 := by
  rintro rfl; exact h.2 (zero_mem_ballLS _)

theorem hasOrd_of_coeff {u : LS} {n : ℤ} (h : u ∈ ballLS n) (hc : u.coeff n ≠ 0) : HasOrd u n :=
  ⟨h, fun h' => hc (h' n (by omega))⟩

theorem hasOrd_order {u : LS} (hu : u ≠ 0) : HasOrd u u.order :=
  hasOrd_of_coeff ((mem_ballLS_iff hu).2 le_rfl) (coeff_order_ne hu)

theorem hasOrd_mul {u v : LS} {m n : ℤ} (hu : HasOrd u m) (hv : HasOrd v n) : HasOrd (u * v) (m + n) := by
  refine hasOrd_of_coeff (mul_mem_ballLS hu.1 hv.1) ?_
  have hu0 := hu.ne_zero
  have hv0 := hv.ne_zero
  have hmo : u.order = m := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hu.coeff_ne)
    ((mem_ballLS_iff hu0).1 hu.1)
  have hno : v.order = n := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hv.coeff_ne)
    ((mem_ballLS_iff hv0).1 hv.1)
  rw [← hmo, ← hno, ← HahnSeries.order_mul hu0 hv0]
  exact coeff_order_ne (mul_ne_zero hu0 hv0)

theorem hasOrd_psi {w : LS} (hw : w ∈ ballLS 1) (hw0 : w ≠ 0) (hw1 : w.coeff 1 ≠ 0) {u : LS} {n : ℤ}
    (hu : HasOrd u n) : HasOrd (psi w hw hw0 u) n :=
  ⟨(psi_mem_ballLS_iff hw hw0 hw1 n u).2 hu.1,
    fun h => hu.2 ((psi_mem_ballLS_iff hw hw0 hw1 _ u).1 h)⟩

/-! ## Absorbing a gauge `k/s + (regular)` -/

/-- A gauge `ν` with `lser ν = k/s + O(1)` transports a stable subspace (multiplication by `h⁻¹`,
`h = s^k E`). -/
theorem gauge_space (ν : Kt) (k : ℤ) (hν : lser ν - HahnSeries.single (-1) (k : ℂ) ∈ ballLS 0) :
    ∃ h : LS, h ≠ 0 ∧ HasOrd h k ∧ HasOrd h⁻¹ (-k) ∧
      ∀ P : Rt, ∀ v, actL (gaugeR ν P) (h⁻¹ * v) = h⁻¹ * actL P v := by
  obtain ⟨E, hE0, hE1, hEd⟩ := exists_exp hν
  have hEu : IsU0 E := ⟨hE0, by rw [hE1]; exact one_ne_zero⟩
  set h : LS := HahnSeries.single k 1 * E
  have hs0 : (HahnSeries.single k (1 : ℂ) : LS) ≠ 0 := by simp
  have hh0 : h ≠ 0 := mul_ne_zero hs0 hEu.ne_zero
  have hhd : dLS h = lser (transK 0 ν) * h := by
    simp only [h]
    rw [transK_zero, dLS_mul, dLS_single, hEd]
    have : (HahnSeries.single (k - 1) ((k : ℂ) * 1) : LS) =
        HahnSeries.single (-1) (k : ℂ) * HahnSeries.single k 1 := by
      rw [HahnSeries.single_mul_single, show (-1 : ℤ) + k = k - 1 by ring, mul_one]
    rw [this]; ring
  have hE : HasOrd E 0 := hasOrd_of_coeff hE0 (by rw [hE1]; exact one_ne_zero)
  have hEi : HasOrd E⁻¹ 0 := hasOrd_of_coeff hEu.inv.1 hEu.inv.2
  have hsk : ∀ m : ℤ, HasOrd (HahnSeries.single m (1 : ℂ)) m := fun m =>
    hasOrd_of_coeff (single_mem_ballLS le_rfl 1) (by simp)
  have hinv : h⁻¹ = HahnSeries.single (-k) 1 * E⁻¹ := by
    simp only [h]
    rw [mul_inv]
    congr 1
    rw [inv_eq_of_mul_eq_one_left]
    rw [HahnSeries.single_mul_single]; simp
  refine ⟨h, hh0, ?_, ?_, fun P v => ?_⟩
  · have := hasOrd_mul (hsk k) hE; rwa [add_zero] at this
  · rw [hinv]; have := hasOrd_mul (hsk (-k)) hEi; rwa [add_zero] at this
  · have := actL_gauge 0 ν hh0 hhd P v
    rwa [transR_zero, transR_zero] at this

end DC1.H1C
