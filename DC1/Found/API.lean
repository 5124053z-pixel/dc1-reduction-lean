import DC1.Found.Final

/-!
# Basic API for `𝒟`, `ℂ(t)[∂]`, and the functions `vD`, `ν0D`

Statements fixed by the coordinator; proofs by the foundation agent.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open scoped nonZeroDivisors

/-! `tR`, `dR` are defined in `DC1/Found/Gen.lean`; the proofs are in
`DC1/Found/{Basic,VR,Low,Final}.lean`. -/

theorem ιR_injective : Function.Injective ιR := ιR_injective'

theorem ιR_tR : ιR tR = ιA tA :=
  ιR_tR'

theorem ιR_dR : ιR dR = ιA dA :=
  ιR_dR'

/-- Every element of `𝒟` is `M⁻¹ L` with `L, M ∈ ℂ(t)[∂]` (indeed in the image of `A`). -/
theorem exists_rep (x : 𝒟) : ∃ L M : Rt, IsRep x L M := by
  apply exists_rep' <;> assumption

theorem vR_mul (ρ σ : ℕ) (L M : Rt) (hL : L ≠ 0) (hM : M ≠ 0) :
    vR ρ σ (L * M) = vR ρ σ L + vR ρ σ M := by
  apply vR_mul' <;> assumption

theorem vD_eq (ρ σ : ℕ) {x : 𝒟} {L M : Rt} (h : IsRep x L M) (hL : L ≠ 0) :
    vD ρ σ x = vR ρ σ L - vR ρ σ M := by
  apply vD_eq' <;> assumption

theorem vD_ιR (ρ σ : ℕ) {L : Rt} (hL : L ≠ 0) : vD ρ σ (ιR L) = vR ρ σ L := by
  apply vD_ιR' <;> assumption

theorem vD_mul (ρ σ : ℕ) {x y : 𝒟} (hx : x ≠ 0) (hy : y ≠ 0) :
    vD ρ σ (x * y) = vD ρ σ x + vD ρ σ y := by
  apply vD_mul' <;> assumption

theorem lowShift_mul (L M : Rt) (hL : L ≠ 0) (hM : M ≠ 0) :
    lowShift (L * M) = lowShift L + lowShift M := by
  apply lowShift_mul' <;> assumption

theorem ν0D_eq {x : 𝒟} {L M : Rt} (h : IsRep x L M) (hL : L ≠ 0) :
    ν0D x = lowShift L - lowShift M := by
  apply ν0D_eq' <;> assumption

theorem ν0D_mul {x y : 𝒟} (hx : x ≠ 0) (hy : y ≠ 0) : ν0D (x * y) = ν0D x + ν0D y := by
  apply ν0D_mul' <;> assumption

end DC1
