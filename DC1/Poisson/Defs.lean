import Mathlib

/-!
# `ℂ[t, ξ]` with weights `(ρ, σ)` and the Poisson bracket (§`C:ssec:GGV`, before Lemma `C:lem:B1`)

* `Pol = ℂ[t, ξ]` as `MvPolynomial (Fin 2) ℂ`, `t = X 0`, `ξ = X 1`;
* `wt ρ σ` : the weight `t ↦ ρ`, `ξ ↦ σ`; homogeneity is `MvPolynomial.IsWeightedHomogeneous (wt ρ σ)`;
* `pb f g = ∂_ξ f ∂_t g - ∂_t f ∂_ξ g`, so `{ξ, t} = 1`.
-/

noncomputable section

namespace DC1.Poisson

open MvPolynomial

/-- `ℂ[t, ξ]`. -/
abbrev Pol : Type := MvPolynomial (Fin 2) ℂ

/-- `t`. -/
abbrev tP : Pol := X 0

/-- `ξ`. -/
abbrev ξP : Pol := X 1

/-- The weight `w(t) = ρ`, `w(ξ) = σ`. -/
def wt (ρ σ : ℕ) : Fin 2 → ℕ := ![ρ, σ]

/-- The Poisson bracket `{f, g} = ∂_ξ f ∂_t g - ∂_t f ∂_ξ g`. -/
def pb (f g : Pol) : Pol := pderiv 1 f * pderiv 0 g - pderiv 0 f * pderiv 1 g

theorem pb_ξ_t : pb ξP tP = 1 := by
  simp [pb, pderiv_X]

end DC1.Poisson
