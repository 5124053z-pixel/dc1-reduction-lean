import DC1.H1D.GaugeCommon

/-!
# H1D: (G2) `mu_rational`

With `Π = subst m (C h₀)`, `Π γ(Z) Π⁻¹` sends `f ↦ f(ζ⁻¹(x + h₀))`, `∂ ↦ ζ (∂ - ν)`, `ν = m'/m`.
`T Π = Π γ(T)` gives `T = Σ ζ^j ℓ_j(ζ⁻¹(x + h₀)) (∂ - ν)^j`; the `∂^{a-1}` coefficients give
`a ℓ_a ν = ζ^{a-1} ℓ_{a-1}(ζ⁻¹(x + h₀)) - ℓ_{a-1}`.
-/

set_option maxHeartbeats 400000

noncomputable section

namespace DC1.H1Skew

open DC1 Polynomial AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity
open DC1.HalfInt (Ψ Dinf)

theorem ιS_eq_sum_range (L : Rt) (N : ℕ) (hN : ordR L < N) :
    ιS L = ∑ j ∈ Finset.range N, ofLS (Ψ ((coeffs L).coeff j)) * dX ^ j := by
  conv_lhs => rw [rt_sum L N hN]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, ιS_coeff, dR, ιS_var]

theorem commute_C_dX_sub (c : ℂ) (ν : LaurentSeries ℂ) :
    Commute (ofLS (HahnSeries.C c)) (dX - ofLS ν) := by
  have h1 : dX * ofLS (HahnSeries.C c) = ofLS (HahnSeries.C c) * dX := by
    rw [dX_mul_ofLS, Dinf_C, map_zero, add_zero]
  show ofLS (HahnSeries.C c) * (dX - ofLS ν) = (dX - ofLS ν) * ofLS (HahnSeries.C c)
  rw [mul_sub, sub_mul, h1, ofLS_comm]

theorem XiHom_ιS_eq_sum (ζ : ℂ) (hζ : ζ ≠ 0) (m : PowerSeries ℂ) (k : ℂ)
    (hm : PowerSeries.constantCoeff m = 1) (L : Rt) (N : ℕ) (hN : ordR L < N) :
    XiHom ζ hζ m k hm (ιS L) = ∑ j ∈ Finset.range N,
      ofLS (HahnSeries.C (ζ ^ j) * Ψ (affK ζ⁻¹ (ζ⁻¹ * k) (inv_ne_zero hζ) ((coeffs L).coeff j))) *
        (dX + ofLS (-nuLS m)) ^ j := by
  conv_lhs => rw [rt_sum L N hN]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_mul, map_pow, XiHom_ιS_coeff, XiHom_ιS_dR,
    (commute_C_dX_sub ζ (nuLS m)).mul_pow, map_neg, ← sub_eq_add_neg, ← mul_assoc, ← map_pow,
    ← map_mul, mul_comm (Ψ _), ← map_pow HahnSeries.C]

theorem mu_rational' (ζ : ℂ) (hζ0 : ζ ≠ 0) (m : PowerSeries ℂ)
    (hm : PowerSeries.constantCoeff m = 1) (h₀ : ℂ) (L : Rt) (a : ℕ) (ha : 1 ≤ a)
    (hL : ordR L = a)
    (hc : ιS L * subst m (PowerSeries.C h₀) = subst m (PowerSeries.C h₀) * rotS ζ hζ0 (ιS L)) :
    ∃ μ : Kt, Ψ μ = Dinf (psLS m) * (psLS m)⁻¹ := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  set ℓ := fun j => (coeffs L).coeff j
  set ρ := affK ζ⁻¹ (ζ⁻¹ * h₀) (inv_ne_zero hζ0)
  have hXi : XiHom ζ hζ0 m h₀ hm (ιS L) = ιS L := by
    have := XiHom_mul_subst ζ hζ0 m h₀ hm (ιS L)
    rw [← hc] at this
    exact mul_right_cancel₀ (subst_ne_zero m _ hm) this
  have e1 : ιS L = ∑ j ∈ Finset.range (n + 2), ofLS (Ψ (ℓ j)) * (dX + ofLS 0) ^ j := by
    rw [ιS_eq_sum_range L (n + 2) (by omega)]
    simp only [map_zero, add_zero, ℓ]
  have e2 := XiHom_ιS_eq_sum ζ hζ0 m h₀ hm L (n + 2) (by omega)
  obtain ⟨R, hR, eR⟩ := sum_top2 (fun j => Ψ (ℓ j)) 0 n
  obtain ⟨R', hR', eR'⟩ := sum_top2 (fun j => HahnSeries.C (ζ ^ j) * Ψ (ρ (ℓ j))) (-nuLS m) n
  rw [hXi, e1, eR, eR'] at e2
  obtain ⟨htop, hsub⟩ := top2_unique hR hR' e2
  simp only [mul_zero, add_zero, nuLS] at hsub
  have hne : ℓ (n + 1) ≠ 0 := by
    have hco : coeffs L ≠ 0 := by
      intro h0; rw [ordR, h0, natDegree_zero] at hL; omega
    have := leadingCoeff_ne_zero.2 hco
    rwa [leadingCoeff, show (coeffs L).natDegree = n + 1 from hL] at this
  have hΨne : Ψ (ℓ (n + 1)) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ Ψ_injective]; exact hne
  have hN : ((n + 1 : ℕ) : LaurentSeries ℂ) ≠ 0 := by
    rw [← map_natCast HahnSeries.C, Ne, map_eq_zero_iff _ HahnSeries.C_injective]
    exact_mod_cast Nat.succ_ne_zero n
  refine ⟨(algebraMap ℂ Kt (ζ ^ n) * ρ (ℓ n) - ℓ n) /
    (((n + 1 : ℕ) : Kt) * ℓ (n + 1)), ?_⟩
  rw [map_div₀, map_sub, map_mul, map_mul, Ψ_const, map_natCast]
  rw [div_eq_iff (mul_ne_zero hN hΨne)]
  rw [htop]
  linear_combination -hsub
