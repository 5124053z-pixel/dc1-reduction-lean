import DC1.H1.NormalForm
import DC1.H1.Rot

/-!
# The one-root gauge: statements handed to `DC1/H1D`

Input: the normal form (`DC1.H1NF.normal_form_symbol`): `T · Π = Π · γ(T)` in `𝒮_x` with
`Π = subst m h = m χ̃*`, `χ̃ = x + h(x⁻¹)`, `γ = rotS ζ`, and `σ(χ) = σ χ'^a`, `χ = ζ⁻¹ χ̃`.

* (G1) `symbol_one_root` (Proposition `roots:prop:rot`): if `σ = σ₀ (x - c)^b` then `h` is the
  constant `(ζ - 1) c`, i.e. `χ(x) = ζ⁻¹ (x - c) + c`.
* (G2) `mu_rational` (first step of Lemma `C:lem:gauge`): if `χ̃` is a translation, `μ = m'/m` is
  rational (compare the `∂^{a-1}` coefficients).
* (G3) `rotInv_of_comm`: if `μ - χ'·μ∘χ = m'/m` (`μ = h'/h`, `m = h / h∘χ`), then `gaugeR μ L = h⁻¹ L h`
  is invariant under `x - c ↦ ζ (x - c)`.
* (G4) `trace_mu_zero`: the twisted trace of `m'/m` vanishes (`𝒩(m)` commutes with `T`, so it is
  constant). The additive Hilbert 90 step (`μ` from `m'/m`) is done in `DC1/H1` itself.

The statements marked `sorry` are proved in `DC1/H1D` with identical types (primed names).
-/

noncomputable section

namespace DC1

/-- The conclusion of the gauge step: `σ` has the stated form, and `gaugeR μ T`, `gaugeR μ V` are
invariant under the rotation by `ζ` about `c`. -/
def GaugeInv {y : CElt} {a b a' b' : ℕ} (X : XSide y a b a' b') (e : ℕ) (c ζ : ℂ) (μ : Kt) :
    Prop :=
  IsPrimitiveRoot ζ e ∧ ∃ hζ0 : ζ ≠ 0,
    RotInvAt ζ c hζ0 (gaugeR μ X.T) ∧ RotInvAt ζ c hζ0 (gaugeR μ X.V)

end DC1

namespace DC1.H1Skew

open DC1 Polynomial
open DC1.HalfInt (Ψ Dinf)

/-- `ρ f = f ∘ χ`, `χ(x) = ζ⁻¹ (x - c) + c`. -/
abbrev rhoK (ζ c : ℂ) (hζ0 : ζ ≠ 0) : Kt ≃ₐ[ℂ] Kt := affK ζ⁻¹ (c - ζ⁻¹ * c) (inv_ne_zero hζ0)

end DC1.H1Skew
