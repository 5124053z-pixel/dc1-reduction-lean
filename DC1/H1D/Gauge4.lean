import DC1.H1D.Gauge3

/-!
# H1D: (G4) `trace_mu_zero`

`comm_to_rt` gives `σ T = G_ν T`; iterating, `σ^i T = G_{t_i} T` with
`t_i = Σ_{j<i} ζ^{-j} ρ^j(ν)`. As `σ^e = id`, `G_{t_e} T = T`, and the `∂^{a-1}` coefficient
gives `a ℓ_a t_e = 0`.
-/

set_option maxHeartbeats 400000

noncomputable section

namespace DC1.H1Skew

open DC1 Polynomial AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity
open DC1.HalfInt (Ψ Dinf)

/-- `ρ^i(x) = ζ^{-i}(x - c) + c`. -/
theorem rho_iter_X (ζ : ℂ) (hζ0 : ζ ≠ 0) (c : ℂ) (i : ℕ) :
    (rhoA ζ hζ0 (c - ζ⁻¹ * c))^[i] (algebraMap ℂ[X] Kt X) =
      algebraMap ℂ[X] Kt (C (ζ⁻¹ ^ i) * (X - C c) + C c) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, rhoA, affK_algebraMap]
    congr 1
    simp only [add_comp, mul_comp, sub_comp, C_comp, X_comp]
    have h1 : C (c - ζ⁻¹ * c) = C c - C ζ⁻¹ * C c := by rw [C_sub, C_mul]
    rw [h1, pow_succ, C_mul]
    ring

theorem rho_iter_e {e : ℕ} (ζ : ℂ) (hζ : IsPrimitiveRoot ζ e) (hζ0 : ζ ≠ 0) (c : ℂ) (f : Kt) :
    (rhoA ζ hζ0 (c - ζ⁻¹ * c))^[e] f = f := by
  have := Kt_algHom_ext (f := ((rhoA ζ hζ0 (c - ζ⁻¹ * c) : Kt →ₐ[ℂ] Kt)) ^ e)
    (g := AlgHom.id ℂ Kt) (by
      rw [AlgHom.coe_pow, AlgEquiv.coe_toAlgHom, rho_iter_X, inv_pow, hζ.pow_eq_one, inv_one, C_1,
        one_mul, sub_add_cancel, AlgHom.id_apply])
  have h := congrArg (fun φ : Kt →ₐ[ℂ] Kt => φ f) this
  simp only [AlgHom.coe_pow, AlgEquiv.coe_toAlgHom, AlgHom.id_apply] at h
  exact h

theorem sigR_pow_coeff (ζ : ℂ) (hζ0 : ζ ≠ 0) (β : ℂ) (i : ℕ) (b : Kt) :
    (sigR ζ hζ0 β ^ i) (normalCoefficient oreD b) = normalCoefficient oreD ((rhoA ζ hζ0 β)^[i] b) := by
  induction i generalizing b with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, sigR_coeff, ← Function.iterate_succ_apply' (rhoA ζ hζ0 β)]

theorem sigR_pow_dR (ζ : ℂ) (hζ0 : ζ ≠ 0) (β : ℂ) (i : ℕ) :
    (sigR ζ hζ0 β ^ i) dR = normalCoefficient oreD (algebraMap ℂ Kt (ζ ^ i)) * dR := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, map_mul, sigR_coeff, sigR_dR, AlgEquiv.commutes,
      ← mul_assoc, ← map_mul, ← map_mul, pow_succ]

theorem sigR_pow_e {e : ℕ} (ζ : ℂ) (hζ : IsPrimitiveRoot ζ e) (hζ0 : ζ ≠ 0) (c : ℂ) (L : Rt) :
    (sigR ζ hζ0 (c - ζ⁻¹ * c))^[e] L = L := by
  have := rt_hom_ext (f := sigR ζ hζ0 (c - ζ⁻¹ * c) ^ e) (g := RingHom.id Rt)
    (fun b => by rw [sigR_pow_coeff, rho_iter_e ζ hζ hζ0, RingHom.id_apply])
    (by rw [sigR_pow_dR, hζ.pow_eq_one, map_one, map_one, one_mul, RingHom.id_apply])
  have h := congrArg (fun φ : Rt →+* Rt => φ L) this
  simp only [RingHom.coe_pow, RingHom.id_apply] at h
  exact h

/-- `G_T T = T` with `ord T ≥ 1` forces `T = 0`. -/
theorem gauge_fix_zero (L : Rt) (a : ℕ) (ha : 1 ≤ a) (hL : ordR L = a) (T : Kt)
    (hT : gaugeR T L = L) : T = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  have hsum : ∀ t : Kt, ιS (gaugeR t L) =
      ∑ j ∈ Finset.range (n + 2), ofLS (Ψ ((coeffs L).coeff j)) * (dX + ofLS (Ψ t)) ^ j := by
    intro t
    conv_lhs => rw [rt_sum L (n + 2) (by omega)]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, map_mul, map_pow, gaugeR_coeff, gaugeR_dR, map_add, ιS_coeff, ιS_coeff,
      dR, ιS_var]
  have e := congrArg ιS hT
  conv_rhs at e => rw [← gaugeR_zero L]
  rw [hsum, hsum] at e
  obtain ⟨R, hR, eR⟩ := sum_top2 (fun j => Ψ ((coeffs L).coeff j)) (Ψ T) n
  obtain ⟨R', hR', eR'⟩ := sum_top2 (fun j => Ψ ((coeffs L).coeff j)) (Ψ 0) n
  rw [eR, eR'] at e
  have h2 := (top2_unique hR hR' e).2
  rw [map_zero, mul_zero, mul_zero, add_zero, add_eq_left] at h2
  have hne : (coeffs L).coeff (n + 1) ≠ 0 := by
    have hco : coeffs L ≠ 0 := by
      intro h0; rw [ordR, h0, natDegree_zero] at hL; omega
    have := leadingCoeff_ne_zero.2 hco
    rwa [leadingCoeff, show (coeffs L).natDegree = n + 1 from hL] at this
  have hN : ((n + 1 : ℕ) : LaurentSeries ℂ) ≠ 0 := by
    rw [← map_natCast HahnSeries.C, Ne, map_eq_zero_iff _ HahnSeries.C_injective]
    exact_mod_cast Nat.succ_ne_zero n
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd ((map_eq_zero_iff _ Ψ_injective).1 h) hne
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h hN
    · exact (map_eq_zero_iff _ Ψ_injective).1 h

theorem trace_mu_zero' {e : ℕ} (ζ : ℂ) (hζ : IsPrimitiveRoot ζ e) (hζ0 : ζ ≠ 0)
    (m : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1) (c : ℂ) (ν : Kt)
    (hν : Ψ ν = Dinf (psLS m) * (psLS m)⁻¹) (L : Rt) (a : ℕ) (ha : 1 ≤ a) (hL : ordR L = a)
    (hc : ιS L * subst m (PowerSeries.C ((ζ - 1) * c)) =
      subst m (PowerSeries.C ((ζ - 1) * c)) * rotS ζ hζ0 (ιS L)) :
    ∑ i ∈ Finset.range e, (ζ⁻¹) ^ i • (rhoK ζ c hζ0)^[i] ν = 0 := by
  set β := c - ζ⁻¹ * c
  set ρ := rhoA ζ hζ0 β
  set t : ℕ → Kt := fun i => ∑ j ∈ Finset.range i, (ζ⁻¹) ^ j • ρ^[j] ν
  have hρs : ∀ (r : ℂ) (x : Kt), ρ (r • x) = r • ρ x := fun r x => by
    rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, ← Algebra.smul_def]
  have hL0 := comm_to_rt ζ hζ0 m hm c ν hν L hc
  have hσL : sigR ζ hζ0 β L = gaugeR ν L := by
    conv_rhs => rw [← hL0]
    rw [gaugeR_gaugeR, add_neg_cancel, gaugeR_zero]
  have hit : ∀ i, (sigR ζ hζ0 β)^[i] L = gaugeR (t i) L := by
    intro i
    induction i with
    | zero => simp [t, gaugeR_zero]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, sigR_gaugeR, hσL, gaugeR_gaugeR]
      congr 2
      show ζ⁻¹ • ρ (t i) + ν = t (i + 1)
      simp only [t]
      rw [Finset.sum_range_succ', pow_zero, one_smul, Function.iterate_zero, id_eq, map_sum,
        Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hρs, smul_smul, ← pow_succ', Function.iterate_succ_apply']
  have hfix : gaugeR (t e) L = L := by rw [← hit, sigR_pow_e ζ hζ hζ0 c]
  exact gauge_fix_zero L a ha hL (t e) hfix

end DC1.H1Skew
