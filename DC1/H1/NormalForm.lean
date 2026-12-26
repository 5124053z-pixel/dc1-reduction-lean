import DC1.H1.SkewEmb
import DC1.H1.Wcore
import DC1.H1.Nodes
import DC1.H1.NFsymbol

/-!
# The normal form at `x = ∞` (Propositions `C:prop:W1`, `C:prop:W2`, Theorem `rot:thm:normal`)

Stated inside `𝒮_x = ℂ(θ_x)((x⁻¹))` (`DC1.H1Skew.SX`): with `ιS : ℂ(x)[∂_x] → 𝒮_x`, the rotation
`γ = rotS ζ` and the substitution element `subst m h = m χ̃*` (`χ̃ = x + h(x⁻¹)`),
`T · m χ̃* = m χ̃* · γ(T)` and likewise for `V`; i.e. `Γ̂ = m χ̃* R` commutes with `T` and `V`.

Sub-nodes (see `PLAN.md` §7): `Cx_exists` (Lemmas `lem:Lfield`, `lem:C`, `rot:lem:Cchoice`),
W1 (polynomial core `DC1.H1W.W1_core`, proved), W2 (degree core `DC1.H1W.W2_degree`, proved),
the limit `Π_k → Ω`.
-/

noncomputable section

namespace DC1.H1NF

open DC1 DC1.H1Skew Polynomial

/-- `χ(x) = ζ⁻¹ (x + h(x⁻¹))` as a Laurent series in `y = x⁻¹`. -/
def chiLS (ζ : ℂ) (h : PowerSeries ℂ) : LaurentSeries ℂ :=
  ζ⁻¹ • (HahnSeries.single (-1 : ℤ) (1 : ℂ) + psLS h)

/-- `χ'(x) = dχ/dx = ζ⁻¹ (1 - y² h_y(y))` (`d/dx = -y² d/dy`). -/
def chiDerLS (ζ : ℂ) (h : PowerSeries ℂ) : LaurentSeries ℂ :=
  ζ⁻¹ • (1 - HahnSeries.single (2 : ℤ) (1 : ℂ) * psLS (PowerSeries.derivative h))

/-- **`rot:thm:normal` / `C:prop:W2`, with the symbol identity** (x-side normal form, inside
`𝒮_x`): there are a primitive `e`-th root of unity `ζ`, `m ∈ 1 + x⁻¹ℂ[[x⁻¹]]` and `h ∈ ℂ[[x⁻¹]]`
(`χ̃ = x + h`, `χ = ζ⁻¹ χ̃`) with
* `T · m χ̃* = m χ̃* · γ(T)` and `V · m χ̃* = m χ̃* · γ(V)` in `𝒮_x` (i.e. `Γ̂ = m χ̃* R` commutes
  with `T` and `V`), and
* `σ(χ(x)) = σ(x) · χ'(x)^a`, as Laurent series in `y = x⁻¹`
  (`σ(χ)` is `σ` evaluated at `chiLS ζ h`, `σ(x)` is `Ψ σ = σ(y⁻¹)`).

Exported for `DC1/H1B` (`caseA_steps_core'`). -/
theorem normal_form_symbol (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (X : XSide y a b a' b') (hη : Heta X.phiHat e) :
    ∃ ζ : ℂ, IsPrimitiveRoot ζ e ∧ ∃ hζ0 : ζ ≠ 0, ∃ m h : PowerSeries ℂ,
      PowerSeries.constantCoeff m = 1 ∧
      ιS X.T * subst m h = subst m h * rotS ζ hζ0 (ιS X.T) ∧
      ιS X.V * subst m h = subst m h * rotS ζ hζ0 (ιS X.V) ∧
      Polynomial.eval₂ HahnSeries.C (chiLS ζ h) X.σ =
        HalfInt.Ψ (algebraMap ℂ[X] Kt X.σ) * chiDerLS ζ h ^ a := by
  obtain ⟨ζ, hζ, hζ0, m, h, hm, hT, hV⟩ := normal_form_comm hy X hη
  refine ⟨ζ, hζ, hζ0, m, h, hm, hT, hV, ?_⟩
  have htop := top_identity m h hm ζ hζ0 X.T X.ordT hT
  rw [X.lcT, HalfInt.Ψ_poly] at htop
  have hCcomp : (compHom m h hm).comp HahnSeries.C = HahnSeries.C :=
    RingHom.ext fun c => compLS_C c h
  have hchi : compHom m h hm (HahnSeries.single (-1 : ℤ) ζ⁻¹) = chiLS ζ h := by
    rw [chiLS, ← HahnSeries.C_mul_eq_smul,
      show HahnSeries.single (-1 : ℤ) ζ⁻¹ = HahnSeries.C ζ⁻¹ * HalfInt.yinv by
        rw [HalfInt.yinv, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one],
      map_mul, compHom_apply, compHom_apply, compLS_C, compLS_yinv, HalfInt.yinv]
  have hcomp : compLS (ζ ^ a • rotLS ζ (HalfInt.φinf X.σ)) h =
      HahnSeries.C (ζ ^ a) * Polynomial.eval₂ HahnSeries.C (chiLS ζ h) X.σ := by
    rw [← HahnSeries.C_mul_eq_smul, ← compHom_apply m h hm, map_mul, compHom_apply, compLS_C,
      rotLS_φinf, Polynomial.hom_eval₂, hCcomp, hchi]
  rw [hcomp] at htop
  have hD := one_add_Dinf_psLS_ne h
  have hder : chiDerLS ζ h = HahnSeries.C ζ⁻¹ * (1 + HalfInt.Dinf (psLS h)) := by
    rw [chiDerLS, one_add_Dinf_psLS, HahnSeries.C_mul_eq_smul]
  rw [HalfInt.Ψ_poly, htop, hder]
  set E := Polynomial.eval₂ HahnSeries.C (chiLS ζ h) X.σ
  set D := 1 + HalfInt.Dinf (psLS h)
  have h1 : HahnSeries.C (ζ ^ a) * HahnSeries.C (ζ⁻¹) ^ a = (1 : LaurentSeries ℂ) := by
    rw [← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ hζ0, one_pow, map_one]
  have h2 : D⁻¹ ^ a * D ^ a = 1 := by rw [← mul_pow, inv_mul_cancel₀ hD, one_pow]
  calc E = E * (HahnSeries.C (ζ ^ a) * HahnSeries.C (ζ⁻¹) ^ a) * (D⁻¹ ^ a * D ^ a) := by
        rw [h1, h2, mul_one, mul_one]
    _ = _ := by rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]

/-- **`rot:thm:normal` / `C:prop:W2`** (commutation part). -/
theorem normal_form (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (X : XSide y a b a' b') (hη : Heta X.phiHat e) :
    ∃ ζ : ℂ, IsPrimitiveRoot ζ e ∧ ∃ hζ0 : ζ ≠ 0, ∃ m h : PowerSeries ℂ,
      PowerSeries.constantCoeff m = 1 ∧
      ιS X.T * subst m h = subst m h * rotS ζ hζ0 (ιS X.T) ∧
      ιS X.V * subst m h = subst m h * rotS ζ hζ0 (ιS X.V) := by
  obtain ⟨ζ, hζ, hζ0, m, h, hm, hT, hV, -⟩ := normal_form_symbol y a b a' b' e hy X hη
  exact ⟨ζ, hζ, hζ0, m, h, hm, hT, hV⟩

end DC1.H1NF
