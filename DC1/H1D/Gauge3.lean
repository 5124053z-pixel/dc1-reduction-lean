import DC1.H1D.GaugeRt

/-!
# H1D: (G3) `rotInv_of_comm`

`comm_to_rt` gives `σ T = G_ν T` (`ν = μ - ζ⁻¹ ρ(μ)`), so
`σ (G_μ T) = G_{ζ⁻¹ ρ(μ)} (σ T) = G_{ζ⁻¹ ρ(μ) + ν} T = G_μ T`: the coefficients `ℓ_j` of `G_μ T`
satisfy `ζ^j ℓ_j ∘ ρ = ℓ_j`, i.e. `RotInvAt ζ c`.
-/

set_option maxHeartbeats 400000

noncomputable section

namespace DC1.H1Skew

open DC1 Polynomial AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity
open DC1.HalfInt (Ψ Dinf)

/-- `x ↦ ζ x + (c - ζ c)` undoes `x ↦ ζ⁻¹ x + (c - ζ⁻¹ c)`. -/
theorem affK_rho_inv (ζ : ℂ) (hζ0 : ζ ≠ 0) (c : ℂ) (f : Kt) :
    affK ζ (c - ζ * c) hζ0 (affK ζ⁻¹ (c - ζ⁻¹ * c) (inv_ne_zero hζ0) f) = f := by
  have := Kt_algHom_ext (f := (affK ζ (c - ζ * c) hζ0 : Kt →ₐ[ℂ] Kt).comp
      (affK ζ⁻¹ (c - ζ⁻¹ * c) (inv_ne_zero hζ0) : Kt →ₐ[ℂ] Kt)) (g := AlgHom.id ℂ Kt) (by
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.id_apply]
    rw [affK_algebraMap, affK_algebraMap]
    congr 1
    simp only [X_comp, add_comp, mul_comp, C_comp]
    have h1 : C ζ⁻¹ * C ζ = (1 : ℂ[X]) := by rw [← C_mul, inv_mul_cancel₀ hζ0, C_1]
    have h2 : C ζ⁻¹ * C (c - ζ * c) + C (c - ζ⁻¹ * c) = (0 : ℂ[X]) := by
      rw [← C_mul, ← C_add, show ζ⁻¹ * (c - ζ * c) + (c - ζ⁻¹ * c) = 0 by field_simp; ring, C_0]
    linear_combination X * h1 + h2)
  exact congrArg (fun φ : Kt →ₐ[ℂ] Kt => φ f) this

theorem rotInv_of_comm' (ζ : ℂ) (hζ0 : ζ ≠ 0) (m : PowerSeries ℂ)
    (hm : PowerSeries.constantCoeff m = 1) (c : ℂ) (μ : Kt)
    (hμ : Ψ μ - ζ⁻¹ • Ψ (rhoK ζ c hζ0 μ) = Dinf (psLS m) * (psLS m)⁻¹) (L : Rt)
    (hc : ιS L * subst m (PowerSeries.C ((ζ - 1) * c)) =
      subst m (PowerSeries.C ((ζ - 1) * c)) * rotS ζ hζ0 (ιS L)) :
    RotInvAt ζ c hζ0 (gaugeR μ L) := by
  set β := c - ζ⁻¹ * c
  set ν := μ - ζ⁻¹ • rhoA ζ hζ0 β μ
  have hν : Ψ ν = nuLS m := by
    simp only [ν, map_sub, Ψ_smul, HahnSeries.C_mul_eq_smul]
    exact hμ
  have hL := comm_to_rt ζ hζ0 m hm c ν hν L hc
  have hσL : sigR ζ hζ0 β L = gaugeR ν L := by
    conv_rhs => rw [← hL]
    rw [gaugeR_gaugeR, add_neg_cancel, gaugeR_zero]
  have hfix : sigR ζ hζ0 β (gaugeR μ L) = gaugeR μ L := by
    rw [sigR_gaugeR, hσL, gaugeR_gaugeR]
    congr 1
    simp only [ν]; abel
  intro j
  have := congrArg (fun M => (coeffs M).coeff j) hfix
  simp only [coeffs_sigR] at this
  conv_lhs => rw [← this]
  rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, affK_rho_inv, ← Algebra.smul_def]

end DC1.H1Skew
