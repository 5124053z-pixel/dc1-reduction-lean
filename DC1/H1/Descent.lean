import DC1.H1.Nodes
import DC1.H1.Rot
import DC1.H1.Gauge
import DC1.H1.Cyclic

/-!
# The descents: Theorems `C:thm:onerootdesc` and `C:thm:cyclic`

Each node is split as in the paper into
* a *gauge* step: after the gauge `∂ ↦ ∂ + μ` (`μ = h'/h ∈ ℂ(x)`), `T` and `V` are invariant under
  the rotation `x - c ↦ ζ (x - c)` (`ζ` a primitive `e`-th root of unity), and
* an *exit* step: the invariant pair descends along `z = (x - c)^{-e}` (resp. `z = z₁ + κ(x-c)^{-e}`),
  local lattices are constructed at every finite `z_*`, and the descended pair is an element of `𝒞`
  of index `N/e`.

The Hilbert 90 input of the gauge step (Lemma `C:lem:gauge`) is `DC1.hilbert90_rot` (proved).
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open scoped nonZeroDivisors

/-- **D1** (Propositions `C:prop:W2`, `roots:prop:rot`, Lemma `C:lem:gauge`): one root
`σ = σ₀ (x - c)^b`; the normal form gives `Γ̂ = m R` with `χ(x) = ζ⁻¹ x`, and the gauge
`h = e^{q₀(1/x)} R₀(x)` (Hilbert 90: `hilbert90_rot`) makes `T, V` rotation invariant. -/
theorem onerootdesc_gauge (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) (X : XSide y a b a' b') (hη : Heta X.phiHat e)
    (hn : nRoots X.σ = 1) :
    ∃ (c σ₀ ζ : ℂ) (μ : Kt), X.σ = C σ₀ * (Polynomial.X - C c) ^ b ∧ GaugeInv X e c ζ μ :=
  H1Skew.onerootdesc_gauge' y a b a' b' e hy X hη hn

end DC1
