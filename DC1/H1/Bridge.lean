import DC1.H1.LemC
import DC1.HalfInt.FourierLow

/-!
# Bridge: the order in `𝒮_x` is the valuation `ν_∞` (lowest shift at `y = 0`)

* `cf_ιS_eq_shiftPolyInf`: `cf (ιS L) k = shiftPolyInf L k` (as an element of `ℂ(θ)`).
* `ord_ιS`: `ord (ιS L) = lowShiftInf L` for `L ≠ 0`.
* `ord_ιD`: `ord (ιD x) = extendD lowShiftInf x` for `x ≠ 0`.
-/

noncomputable section

namespace DC1.H1Skew

open Polynomial

theorem pj_eq_desc (j : ℕ) : pj j = descPochhammer ℂ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pj, ih, descPochhammer_succ_left, mul_comm]
    congr 2
    simp [sub_eq_add_neg]

theorem cf_ιS_eq_shiftPolyInf (L : Rt) (k : ℤ) :
    cf (ιS L) k = algebraMap ℂ[X] Kt (shiftPolyInf L k) := by
  rw [cf_ιS, HalfInt.shiftPolyInf_eq]
  simp only [pj_eq_desc]

theorem ord_ιS {L : Rt} (hL : L ≠ 0) : ord (ιS L) = HalfInt.lowShiftInf L := by
  have h := HalfInt.lowShiftInf_spec hL
  have hinj := IsFractionRing.injective ℂ[X] Kt
  refine ord_of_low (fun i hi => ?_) ?_
  · rw [cf_ιS_eq_shiftPolyInf, h.2 i hi, map_zero]
  · rw [cf_ιS_eq_shiftPolyInf]
    intro h0
    exact h.1 (hinj (by rw [h0, map_zero]))

theorem ιS_ne_zero {L : Rt} (hL : L ≠ 0) : ιS L ≠ 0 := fun h =>
  hL (ιS_injective (by rw [h, map_zero]))

theorem ord_ιD {x : 𝒟} (hx : x ≠ 0) : ord (ιD x) = extendD HalfInt.lowShiftInf x := by
  obtain ⟨L, M, hM, rfl⟩ := exists_rep x
  have hL : L ≠ 0 := by
    rintro rfl; rw [map_zero, mul_zero] at hx; exact hx rfl
  rw [Found.extendD_eq _ HalfInt.lowShiftInf_mul ⟨hM, rfl⟩ hL, map_mul, map_inv₀, ιD_ιR, ιD_ιR,
    ord_mul (inv_ne_zero (ιS_ne_zero hM)) (ιS_ne_zero hL), ord_ιS hL, ← ord_ιS hM]
  have := ord_mul (inv_ne_zero (ιS_ne_zero hM)) (ιS_ne_zero hM)
  rw [inv_mul_cancel₀ (ιS_ne_zero hM), ord_one] at this
  omega

end DC1.H1Skew
