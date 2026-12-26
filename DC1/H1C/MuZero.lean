import DC1.H1.Defs
import DC1.H1C.Rotc

/-!
# `μ₀ = -r/(aσ)`

`r` the coefficient of `∂^{a-1}` of `T`, `σ` its leading coefficient (moved here from `Renorm` so
that the proofs of the sub-nodes can import it).
-/

noncomputable section

namespace DC1.H1C

open DC1 DC1.HalfInt AlgebraicAnalysis Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

/-- `μ₀ = -r/(aσ)`. -/
def muZero {y : CElt} {a b a' b' : ℕ} (X : XSide y a b a' b') : Kt :=
  -((coeffs X.T).coeff (a - 1)) / ((a : Kt) * ι X.σ)

theorem xside_sigma_ne_zero {y : CElt} {a b a' b' : ℕ} (X : XSide y a b a' b') (ha : 1 ≤ a) :
    X.σ ≠ 0 := by
  intro h
  have h1 := X.lcT
  rw [h, map_zero] at h1
  have h2 : coeffs X.T ≠ 0 := by
    intro h0; have := X.ordT; rw [ordR, h0, natDegree_zero] at this; omega
  have := leadingCoeff_ne_zero.2 h2
  rw [leadingCoeff, ← ordR, X.ordT, h1] at this
  exact this rfl

end DC1.H1C
