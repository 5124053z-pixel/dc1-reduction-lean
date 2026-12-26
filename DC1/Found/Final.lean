import DC1.Found.Low

/-!
# The functions `vD`, `ν0D` on `𝒟`

Proofs of the remaining statements of `DC1/Found/API.lean` (primed names).
-/

noncomputable section

namespace DC1.Found

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open scoped nonZeroDivisors

theorem Rt_one_ne_zero : (1 : Rt) ≠ 0 := by
  intro h
  have := congrArg ιR h
  rw [map_one, map_zero] at this
  exact one_ne_zero this

theorem _root_.DC1.vD_eq' (ρ σ : ℕ) {x : 𝒟} {L M : Rt} (h : IsRep x L M) (hL : L ≠ 0) :
    vD ρ σ x = vR ρ σ L - vR ρ σ M :=
  extendD_eq (vR ρ σ) (fun L M hL hM => vR_mul' ρ σ L M hL hM) h hL

theorem _root_.DC1.vD_ιR' (ρ σ : ℕ) {L : Rt} (hL : L ≠ 0) : vD ρ σ (ιR L) = vR ρ σ L := by
  have h : IsRep (ιR L) L 1 := ⟨Rt_one_ne_zero, by rw [map_one, inv_one, one_mul]⟩
  rw [vD_eq' ρ σ h hL, vR_one, sub_zero]

theorem _root_.DC1.vD_mul' (ρ σ : ℕ) {x y : 𝒟} (hx : x ≠ 0) (hy : y ≠ 0) :
    vD ρ σ (x * y) = vD ρ σ x + vD ρ σ y :=
  extendD_mul (vR ρ σ) (fun L M hL hM => vR_mul' ρ σ L M hL hM) hx hy

theorem _root_.DC1.ν0D_eq' {x : 𝒟} {L M : Rt} (h : IsRep x L M) (hL : L ≠ 0) :
    ν0D x = lowShift L - lowShift M :=
  extendD_eq lowShift (fun L M hL hM => lowShift_mul' L M hL hM) h hL

theorem _root_.DC1.ν0D_mul' {x y : 𝒟} (hx : x ≠ 0) (hy : y ≠ 0) :
    ν0D (x * y) = ν0D x + ν0D y :=
  extendD_mul lowShift (fun L M hL hM => lowShift_mul' L M hL hM) hx hy

end DC1.Found
