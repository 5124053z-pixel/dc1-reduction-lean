import DC1.H1D.GaugeCommon

/-!
# H1D: the rotation about `c` and the gauge on `ℂ(x)[∂]`

* `chain_affK`: `ζ · (f ∘ ρ)' = f' ∘ ρ` for `ρ(x) = ζ⁻¹ x + β` (from `XiHom` with `m = 1`).
* `sigR ζ β`: `f ↦ f ∘ ρ`, `∂ ↦ ζ ∂` on `ℂ(x)[∂]`.
* `gaugeR` composition rules, `σ ∘ G_μ = G_{ζ⁻¹ ρ(μ)} ∘ σ`, the coefficients of `σ L`.
* `comm_to_rt`: `T Π = Π γ(T)` with `Π = subst m (C ((ζ - 1) c))` and `Ψ ν = m'/m` give
  `T = G_{-ν} (σ T)` in `ℂ(x)[∂]`.
-/

set_option maxHeartbeats 400000

noncomputable section

namespace DC1.H1Skew

open DC1 Polynomial AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity
open DC1.HalfInt (Ψ Dinf)

theorem affK_congr {α β β' : ℂ} (hα : α ≠ 0) (h : β = β') (f : Kt) :
    affK α β hα f = affK α β' hα f := by subst h; rfl

theorem nuLS_one : nuLS 1 = 0 := by
  simp only [nuLS, map_one]
  rw [← HahnSeries.C_one, Dinf_C, zero_mul]

/-- The chain rule for `ρ(x) = ζ⁻¹ x + β`. -/
theorem chain_affK (ζ : ℂ) (hζ : ζ ≠ 0) (β : ℂ) (f : Kt) :
    ζ • oreD (affK ζ⁻¹ β (inv_ne_zero hζ) f) = affK ζ⁻¹ β (inv_ne_zero hζ) (oreD f) := by
  have hm : PowerSeries.constantCoeff (1 : PowerSeries ℂ) = 1 := map_one _
  have hβ : ζ⁻¹ * (ζ * β) = β := by field_simp
  set ρ := affK ζ⁻¹ β (inv_ne_zero hζ)
  have hX : ∀ g : Kt, XiHom ζ hζ 1 (ζ * β) hm (ofLS (Ψ g)) = ofLS (Ψ (ρ g)) := fun g => by
    rw [XiHom_ofLS, comp_rot_Ψ ζ hζ]; exact congrArg (fun z => ofLS (Ψ z)) (affK_congr _ hβ g)
  have hXd : XiHom ζ hζ 1 (ζ * β) hm dX = ofLS (HahnSeries.C ζ) * dX := by
    rw [XiHom_dX, nuLS_one, map_zero, sub_zero]
  have e := congrArg (XiHom ζ hζ 1 (ζ * β) hm) (dX_mul_ofLS (Ψ f))
  rw [map_mul, map_add, map_mul, hXd, hX, ← HalfInt.Ψ_oreD, hX] at e
  have e' : ofLS (HahnSeries.C ζ) * dX * ofLS (Ψ (ρ f)) = ofLS (Ψ (ρ f)) * (ofLS (HahnSeries.C ζ) * dX) +
      ofLS (HahnSeries.C ζ * Ψ (oreD (ρ f))) := by
    rw [mul_assoc, dX_mul_ofLS, ← HalfInt.Ψ_oreD, mul_add, map_mul, ← mul_assoc, ofLS_comm, mul_assoc]
  have e3 := add_left_cancel (e'.symm.trans e)
  apply Ψ_injective
  apply ofLS_injective
  rw [Ψ_smul, e3]

/-! ## `σ` -/

section sig

variable (ζ : ℂ) (hζ : ζ ≠ 0) (β : ℂ)

/-- `ρ(x) = ζ⁻¹ x + β`. -/
abbrev rhoA : Kt ≃ₐ[ℂ] Kt := affK ζ⁻¹ β (inv_ne_zero hζ)

theorem nc_const_comm (c : ℂ) :
    dR * normalCoefficient oreD (algebraMap ℂ Kt c) = normalCoefficient oreD (algebraMap ℂ Kt c) * dR := by
  rw [dR, normalVariable_mul_coefficient, add_eq_left]
  show normalCoefficient oreD (oreD (algebraMap ℂ Kt c)) = 0
  rw [Found.oreD_algebraMap, map_zero]

/-- `f ↦ f ∘ ρ`, `∂ ↦ ζ ∂`. -/
def sigR : Rt →+* Rt :=
  oreLift oreD ⟨(normalCoefficient oreD).comp (rhoA ζ hζ β : Kt →+* Kt),
    normalCoefficient oreD (algebraMap ℂ Kt ζ) * dR, fun b => by
      simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [mul_assoc, dR, normalVariable_mul_coefficient, ← dR, mul_add, ← mul_assoc, ← map_mul,
        ← map_mul, ← chain_affK ζ hζ β b, Algebra.smul_def, mul_comm (algebraMap ℂ Kt ζ), map_mul,
        mul_assoc]⟩

theorem sigR_coeff (b : Kt) : sigR ζ hζ β (normalCoefficient oreD b) =
    normalCoefficient oreD (rhoA ζ hζ β b) := oreLift_coefficient _ _ b

theorem sigR_dR : sigR ζ hζ β dR = normalCoefficient oreD (algebraMap ℂ Kt ζ) * dR :=
  oreLift_variable _ _

end sig

/-! ## The gauge -/

theorem gaugeR_coeff (μ b : Kt) : gaugeR μ (normalCoefficient oreD b) = normalCoefficient oreD b :=
  oreLift_coefficient _ _ b

theorem gaugeR_dR (μ : Kt) : gaugeR μ dR = dR + normalCoefficient oreD μ :=
  oreLift_variable _ _

theorem gaugeR_gaugeR (μ μ' : Kt) (L : Rt) : gaugeR μ (gaugeR μ' L) = gaugeR (μ + μ') L := by
  have := rt_hom_ext (f := (gaugeR μ).comp (gaugeR μ')) (g := gaugeR (μ + μ'))
    (fun b => by simp only [RingHom.comp_apply, gaugeR_coeff])
    (by simp only [RingHom.comp_apply, gaugeR_dR, map_add, gaugeR_coeff]; rw [add_assoc])
  exact congrArg (fun φ : Rt →+* Rt => φ L) this

theorem gaugeR_zero (L : Rt) : gaugeR 0 L = L := by
  have := rt_hom_ext (f := gaugeR 0) (g := RingHom.id Rt)
    (fun b => by simp only [RingHom.id_apply, gaugeR_coeff])
    (by simp only [RingHom.id_apply, gaugeR_dR, map_zero, add_zero])
  exact congrArg (fun φ : Rt →+* Rt => φ L) this

theorem sigR_gaugeR (ζ : ℂ) (hζ : ζ ≠ 0) (β : ℂ) (μ : Kt) (L : Rt) :
    sigR ζ hζ β (gaugeR μ L) = gaugeR (ζ⁻¹ • rhoA ζ hζ β μ) (sigR ζ hζ β L) := by
  have := rt_hom_ext (f := (sigR ζ hζ β).comp (gaugeR μ))
    (g := (gaugeR (ζ⁻¹ • rhoA ζ hζ β μ)).comp (sigR ζ hζ β))
    (fun b => by simp only [RingHom.comp_apply, gaugeR_coeff, sigR_coeff])
    (by
      simp only [RingHom.comp_apply, gaugeR_dR, sigR_dR, map_add, map_mul, gaugeR_coeff, sigR_coeff]
      rw [mul_add, ← map_mul, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hζ,
        map_one, one_mul])
  exact congrArg (fun φ : Rt →+* Rt => φ L) this

/-- The coefficients of `σ L`. -/
theorem coeffs_sigR (ζ : ℂ) (hζ : ζ ≠ 0) (β : ℂ) (L : Rt) (j : ℕ) :
    (coeffs (sigR ζ hζ β L)).coeff j = ζ ^ j • rhoA ζ hζ β ((coeffs L).coeff j) := by
  set N := ordR L + 1
  have hS : sigR ζ hζ β L = normalForm oreD
      (∑ i ∈ Finset.range N, monomial i (ζ ^ i • rhoA ζ hζ β ((coeffs L).coeff i))) := by
    rw [show normalForm oreD (∑ i ∈ Finset.range N,
        monomial i (ζ ^ i • rhoA ζ hζ β ((coeffs L).coeff i))) = normalFormAddHom oreD
        (∑ i ∈ Finset.range N, monomial i (ζ ^ i • rhoA ζ hζ β ((coeffs L).coeff i))) from rfl,
      map_sum]
    conv_lhs => rw [rt_sum L N (Nat.lt_succ_self _)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = normalForm oreD _
    rw [normalForm_monomial, map_mul, map_pow, sigR_coeff, sigR_dR,
      (show Commute (normalCoefficient oreD (algebraMap ℂ Kt ζ)) dR from (nc_const_comm ζ).symm).mul_pow i,
      ← mul_assoc, ← map_pow, ← map_mul, Algebra.smul_def, map_pow, mul_comm (rhoA ζ hζ β _)]
    rfl
  rw [hS, Found.coeffs_normalForm', Polynomial.finset_sum_coeff]
  by_cases hj : j < N
  · rw [Finset.sum_eq_single j (fun i _ hi => by rw [coeff_monomial, if_neg hi])
      (fun h => absurd (Finset.mem_range.2 hj) h), coeff_monomial, if_pos rfl]
  · rw [Finset.sum_eq_zero (fun i hi => by
      rw [coeff_monomial, if_neg (by rw [Finset.mem_range] at hi; omega)]),
      coeff_eq_zero_of_natDegree_lt (show ordR L < j by omega), map_zero, smul_zero]

/-! ## From the commutation in `𝒮_x` to `ℂ(x)[∂]` -/

theorem comm_to_rt (ζ : ℂ) (hζ0 : ζ ≠ 0) (m : PowerSeries ℂ)
    (hm : PowerSeries.constantCoeff m = 1) (c : ℂ) (ν : Kt) (hν : Ψ ν = nuLS m) (L : Rt)
    (hc : ιS L * subst m (PowerSeries.C ((ζ - 1) * c)) =
      subst m (PowerSeries.C ((ζ - 1) * c)) * rotS ζ hζ0 (ιS L)) :
    gaugeR (-ν) (sigR ζ hζ0 (c - ζ⁻¹ * c) L) = L := by
  set k := (ζ - 1) * c
  have hk : ζ⁻¹ * k = c - ζ⁻¹ * c := by simp only [k]; field_simp
  have hXi : XiHom ζ hζ0 m k hm (ιS L) = ιS L := by
    have := XiHom_mul_subst ζ hζ0 m k hm (ιS L)
    rw [← hc] at this
    exact mul_right_cancel₀ (subst_ne_zero m _ hm) this
  have hhom := rt_hom_ext (f := (XiHom ζ hζ0 m k hm).comp ιS)
    (g := ιS.comp ((gaugeR (-ν)).comp (sigR ζ hζ0 (c - ζ⁻¹ * c))))
    (fun b => by
      simp only [RingHom.comp_apply, sigR_coeff, gaugeR_coeff, ιS_coeff]
      rw [← ιS_coeff, XiHom_ιS_coeff]
      exact congrArg (fun z => ofLS (Ψ z)) (affK_congr _ hk b))
    (by
      simp only [RingHom.comp_apply, sigR_dR, map_mul, gaugeR_coeff, gaugeR_dR, map_add, ιS_coeff]
      rw [XiHom_ιS_dR, dR, ιS_var, Ψ_const, map_neg, hν, map_neg, sub_eq_add_neg])
  have := congrArg (fun φ : Rt →+* SX => φ L) hhom
  simp only [RingHom.comp_apply] at this
  rw [hXi] at this
  exact ιS_injective this.symm

end DC1.H1Skew
