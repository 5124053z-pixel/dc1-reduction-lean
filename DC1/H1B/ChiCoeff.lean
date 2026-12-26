import DC1.H1B.ChiAd
import DC1.H1D.Gauge2

/-!
# `χ`-invariance of the `D_z`-coefficients (node N3d of `Descent.lean`, paper Step 2)

`T Π = Π γ(T)` says `Ad(T) = T` for `Ad = AdChi` (`f ↦ f ∘ χ`, `∂ ↦ χ'⁻¹ (∂ - μ)`, `μ = m'/m`).
* `W_fixed`: the `∂^{a-1}`-coefficients of `T = Ad(T)` give `μ + χ' (W ∘ χ) = W` for
  `W = Ψ ω` (the paper's "`h` is constant").
* `coeff_fixed`: with `T = gauge_{-ω}(Σ pᵢ D_z^i) = Σ pᵢ (z'⁻¹(∂ - W))^i` and
  `Ad(z'⁻¹(∂ - W)) = z'⁻¹(∂ - W)`, uniqueness of coefficients gives `pᵢ ∘ χ = pᵢ`.
-/

set_option maxHeartbeats 400000

noncomputable section

namespace DC1.H1B

open DC1 DC1.HalfInt DC1.H1Band DC1.H1Poly Polynomial
open DC1.H1Skew (ofLS dX subst rotS ιS OrdLt ofLS_injective ιS_coeff ιS_var ιS_eq_sum_range
  gaugeR_coeff gaugeR_dR gaugeR_gaugeR gaugeR_zero psLS sum_top2 top2_unique)

local notation "ι" => algebraMap ℂ[X] Kt

theorem Dinf_div' {x y : LS} (hy : y ≠ 0) :
    Dinf (x / y) = (Dinf x * y - x * Dinf y) / y ^ 2 := by
  have h := H1Skew.Dinf_mul (x / y) y
  rw [div_mul_cancel₀ x hy] at h
  have hxy : x / y * y = x := div_mul_cancel₀ x hy
  rw [eq_div_iff (pow_ne_zero 2 hy)]
  linear_combination (-y) * h - Dinf y * hxy

theorem Dinf_inv' {y : LS} (hy : y ≠ 0) : Dinf y⁻¹ = -(y⁻¹ ^ 2 * Dinf y) := by
  have := Dinf_div' (x := 1) hy
  rw [Dinf_one', one_div] at this
  rw [this]; field_simp; ring

theorem two_mul_choose (n : ℕ) : 2 * (n + 1).choose 2 = (n + 1) * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

theorem natCast_LS_ne (n : ℕ) (hn : n ≠ 0) : (n : LS) ≠ 0 := by
  rw [natCast_LS]; exact HahnSeries.C_ne_zero (Nat.cast_ne_zero.2 hn)

variable {ζ : ℂ} {hζ0 : ζ ≠ 0} {m h : PowerSeries ℂ} {hm : PowerSeries.constantCoeff m = 1}

theorem Dinf_chiHom_Ψ (f : Kt) :
    Dinf (chiHom ζ hζ0 m h hm (Ψ f)) =
      chiHom ζ hζ0 m h hm (Dinf (Ψ f)) * H1NF.chiDerLS ζ h := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) f
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hφq : φinf q ≠ 0 := fun h0 => hq0 (φinf_injective (by rw [h0, map_zero]))
  have hχq : chiHom ζ hζ0 m h hm (φinf q) ≠ 0 := (_root_.map_ne_zero _).2 hφq
  rw [map_div₀, Ψ_poly, Ψ_poly, map_div₀, Dinf_div' hχq, Dinf_div' hφq]
  simp only [map_div₀, map_sub, map_mul, map_pow, Dinf_φinf, chiHom_φinf, Dinf_eval₂, Dinf_chiLS]
  ring

theorem Ψ_omegaG (T : Rt) (σ : ℂ[X]) (a : ℕ) :
    Ψ (omegaG T σ a) = -Ψ ((coeffs T).coeff (a - 1)) / ((a : LS) * φinf σ) +
      ((a : LS) - 1) / (2 * a) * (Dinf (φinf σ) / φinf σ) := by
  simp only [omegaG, map_add, map_neg, map_div₀, map_mul, map_sub, map_natCast, map_one,
    map_ofNat, Ψ_poly, Dinf_φinf]

/-- The paper's "`h` is constant": `μ + χ' (W ∘ χ) = W`, `W = Ψ ω`. -/
theorem W_fixed {n : ℕ} {T : Rt} {σ : ℂ[X]} (hσ : σ ≠ 0) (hord : ordR T = n + 1)
    (hlc : (coeffs T).coeff (n + 1) = ι σ)
    (hT : ιS T * subst m h = subst m h * rotS ζ hζ0 (ιS T))
    (hsym : Polynomial.eval₂ HahnSeries.C (H1NF.chiLS ζ h) σ =
      φinf σ * H1NF.chiDerLS ζ h ^ (n + 1)) :
    Dinf (psLS m) * (psLS m)⁻¹ + H1NF.chiDerLS ζ h * chiHom ζ hζ0 m h hm (Ψ (omegaG T σ (n + 1))) =
      Ψ (omegaG T σ (n + 1)) := by
  set c := H1NF.chiDerLS ζ h
  set μ := Dinf (psLS m) * (psLS m)⁻¹
  have hc : c ≠ 0 := (chiDer_isU0 hζ0 h).1.ne_zero
  have hA := AdChi_fixed ζ hζ0 m h hm hT
  set φ : ℕ → LS := fun j => Ψ ((coeffs T).coeff j) with hφ
  have hsum := ιS_eq_sum_range T (n + 2) (by omega)
  obtain ⟨R1, hR1, e1⟩ := sum_top2 φ 0 n
  have hL : ιS T = ∑ j ∈ Finset.range (n + 2), ofLS (φ j) * (dX + ofLS 0) ^ j := by
    rw [hsum, map_zero, add_zero]
  have hR : ιS T = ∑ j ∈ Finset.range (n + 2),
      ofLS (chiHom ζ hζ0 m h hm (φ j)) * (ofLS c⁻¹ * (dX - ofLS μ)) ^ j := by
    conv_lhs => rw [← hA, hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, AdChi_ofLS, AdChi_dX]
  obtain ⟨R2, hR2, e2⟩ := sum_u_top2 (fun j => chiHom ζ hζ0 m h hm (φ j)) c⁻¹ μ n
  have heq := (hL.symm.trans hR)
  rw [e1, e2] at heq
  obtain ⟨-, hsec⟩ := top2_unique hR1 hR2 heq
  -- the data
  set S := φinf σ
  set r := φ n
  have hS : φ (n + 1) = S := by simp only [hφ, hlc, Ψ_poly, S]
  have hSχ : chiHom ζ hζ0 m h hm S = S * c ^ (n + 1) := by rw [chiHom_φinf, hsym]
  have hS0 : S ≠ 0 := fun h0 => hσ (φinf_injective (by rw [map_zero]; exact h0))
  rw [hS, hSχ, mul_zero, mul_zero, add_zero] at hsec
  have hd : Dinf (S * c ^ (n + 1)) = chiHom ζ hζ0 m h hm (Dinf S) * c := by
    rw [← hsym, Dinf_eval₂, Dinf_chiLS, Dinf_φinf, chiHom_φinf]
  rw [H1Skew.Dinf_mul, H1Skew.Dinf_pow] at hd
  set d := chiHom ζ hζ0 m h hm (Dinf S)
  have hsC : sCoef c⁻¹ μ n = (((n + 1).choose 2 : ℕ) : LS) * c⁻¹ ^ n * (-(c⁻¹ ^ 2 * Dinf c)) -
      ((n : LS) + 1) * μ * c⁻¹ ^ (n + 1) := by rw [sCoef, Dinf_inv' hc]
  rw [hsC] at hsec
  have hch : (2 : LS) * (((n + 1).choose 2 : ℕ) : LS) = ((n : LS) + 1) * n := by
    have := congrArg (Nat.cast : ℕ → LS) (two_mul_choose n); push_cast at this; exact this
  have h2 : (2 : LS) ≠ 0 := by exact_mod_cast natCast_LS_ne 2 (by norm_num)
  have hn1 : (n : LS) + 1 ≠ 0 := by exact_mod_cast natCast_LS_ne (n + 1) (by omega)
  -- the formula for `W`
  have hdc : d = (Dinf S * c ^ (n + 1) + S * (((n + 1 : ℕ) : LS) * (c ^ n * Dinf c))) / c := by
    rw [hd, mul_div_cancel_right₀ _ hc]
  have hSχ' : chiHom ζ hζ0 m h hm (φinf σ) = φinf σ * c ^ (n + 1) := hSχ
  have hdc' : chiHom ζ hζ0 m h hm (Dinf (φinf σ)) = (Dinf (φinf σ) * c ^ (n + 1) +
      φinf σ * (((n + 1 : ℕ) : LS) * (c ^ n * Dinf c))) / c := hdc
  have hr' : Ψ ((coeffs T).coeff n) = chiHom ζ hζ0 m h hm (Ψ ((coeffs T).coeff n)) * c⁻¹ ^ n +
      φinf σ * c ^ (n + 1) * ((((n + 1).choose 2 : ℕ) : LS) * c⁻¹ ^ n * (-(c⁻¹ ^ 2 * Dinf c)) -
        ((n : LS) + 1) * μ * c⁻¹ ^ (n + 1)) := hsec
  have hS0' : φinf σ ≠ 0 := hS0
  have hC2 : (((n + 1).choose 2 : ℕ) : LS) = ((n : LS) + 1) * n / 2 := by
    rw [eq_div_iff h2, mul_comm]; exact hch
  rw [Ψ_omegaG, Nat.add_sub_cancel]
  simp only [map_add, map_div₀, map_neg, map_mul, map_sub, map_natCast, map_one, map_ofNat]
  rw [hSχ', hdc']
  generalize chiHom ζ hζ0 m h hm (Ψ ((coeffs T).coeff n)) = rt at hr' ⊢
  simp only [inv_pow] at hr'
  rw [hr', hC2]
  push_cast
  field_simp
  ring

theorem ofLS_reassoc (a b μ w : LS) : ofLS a * (ofLS b * (dX - ofLS μ) - ofLS w) =
    ofLS (a * b) * dX - ofLS (a * b * μ + a * w) := by
  simp only [map_mul, map_add]; noncomm_ring

theorem ofLS_reassoc2 (v W : LS) : ofLS v * dX - ofLS (v * W) = ofLS v * (dX - ofLS W) := by
  rw [map_mul]; noncomm_ring

/-- `pᵢ ∘ χ = pᵢ` for the `D_z`-coefficients of the gauged operator. -/
theorem coeff_fixed {z : Kt} (hz : dKt z ≠ 0) (hzχ : chiHom ζ hζ0 m h hm (Ψ z) = Ψ z) {ω : Kt}
    (hW : Dinf (psLS m) * (psLS m)⁻¹ + H1NF.chiDerLS ζ h * chiHom ζ hζ0 m h hm (Ψ ω) = Ψ ω)
    {P : Rt} (hPfix : ιS P * subst m h = subst m h * rotS ζ hζ0 (ιS P))
    (p : Kt[X]) (hp : zsum z hz p = gaugeR ω P) (i : ℕ) :
    chiHom ζ hζ0 m h hm (Ψ (p.coeff i)) = Ψ (p.coeff i) := by
  set c := H1NF.chiDerLS ζ h
  set μ := Dinf (psLS m) * (psLS m)⁻¹
  have hc : c ≠ 0 := (chiDer_isU0 hζ0 h).1.ne_zero
  set W := Ψ ω
  set v := Ψ (dKt z)⁻¹
  have hP : P = gaugeR (-ω) (zsum z hz p) := by
    rw [hp, gaugeR_gaugeR, neg_add_cancel, gaugeR_zero]
  -- `v = 1/z'` and `v ∘ χ = v χ'`
  have hDz : Ψ (dKt z) = Dinf (Ψ z) := Ψ_oreD z
  have hDz0 : Dinf (Ψ z) ≠ 0 := by
    rw [← hDz]; exact (_root_.map_ne_zero _).2 hz
  have hv : v = (Dinf (Ψ z))⁻¹ := by simp only [v, map_inv₀, hDz]
  have hv0 : v ≠ 0 := by rw [hv]; exact inv_ne_zero hDz0
  have hchain := Dinf_chiHom_Ψ (ζ := ζ) (hζ0 := hζ0) (m := m) (h := h) (hm := hm) z
  rw [hzχ] at hchain
  have hcv : chiHom ζ hζ0 m h hm v * c⁻¹ = v := by
    rw [hv, map_inv₀, ← mul_inv, ← hchain]
  set B := ofLS v * (dX - ofLS W)
  -- expansion of `ιS P`
  set N := p.natDegree + 1
  have hexp : ιS P = ∑ j ∈ Finset.range N, ofLS (Ψ (p.coeff j)) * B ^ j := by
    have hg1 : ∀ f, gaugeR (-ω) (ncR f) = ncR f := fun f => gaugeR_coeff _ f
    have hg2 : gaugeR (-ω) dR = dR + ncR (-ω) := gaugeR_dR _
    have hnc : ∀ f, ιS (ncR f) = ofLS (Ψ f) := fun f => ιS_coeff f
    have hdR : ιS dR = dX := by rw [dR, ιS_var]
    rw [hP, zsum_eq, map_sum, map_sum]
    refine Finset.sum_subset (fun j hj => Finset.mem_range.2
      (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj))) (fun j _ hj => ?_) |>.trans
      (Finset.sum_congr rfl fun j _ => ?_)
    · simp only [Polynomial.notMem_support_iff.1 hj, map_zero, zero_mul]
    · simp only [map_mul, map_pow, map_add, hg1, hg2, hnc, hdR, map_neg, B, v, W]
      rw [sub_eq_add_neg]
  -- `Ad B = B`
  have hcv' : chiHom ζ hζ0 m h hm v = v * c := by
    calc chiHom ζ hζ0 m h hm v = chiHom ζ hζ0 m h hm v * c⁻¹ * c := by
          rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]
      _ = v * c := by rw [hcv]
  have h1 : chiHom ζ hζ0 m h hm v * c⁻¹ * μ + chiHom ζ hζ0 m h hm v * chiHom ζ hζ0 m h hm W =
      v * W := by
    rw [hcv']
    conv_rhs => rw [← hW]
    field_simp
  have hAB : AdChi ζ hζ0 m h hm B = B := by
    show AdChi ζ hζ0 m h hm (ofLS v * (dX - ofLS W)) = ofLS v * (dX - ofLS W)
    rw [map_mul, map_sub, AdChi_ofLS, AdChi_dX, AdChi_ofLS, ofLS_reassoc, h1, hcv, ofLS_reassoc2]
  have hAd : ιS P = ∑ j ∈ Finset.range N, ofLS (chiHom ζ hζ0 m h hm (Ψ (p.coeff j))) * B ^ j := by
    conv_lhs => rw [← AdChi_fixed ζ hζ0 m h hm hPfix, hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, AdChi_ofLS, hAB]
  by_cases hi : i < N
  · exact basis_unique hv0 W _ _ N (hAd.symm.trans hexp) i hi
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, map_zero]

/-- **N3d** (paper Step 2): the `D_z`-coefficients of `T⁰ = gaugeR ω T` and `V⁰` are
`χ`-invariant. -/
theorem chi_coeff' (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) (X : XSide y a b a' b')
    (G : ℂ[X]) (hG : LemGEq X.σ G a) (hz : dKt (zfun G X.σ a) ≠ 0)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ e) (hζ0 : ζ ≠ 0) {m h : PowerSeries ℂ}
    (hm : PowerSeries.constantCoeff m = 1)
    (hT : H1Skew.ιS X.T * H1Skew.subst m h = H1Skew.subst m h * H1Skew.rotS ζ hζ0 (H1Skew.ιS X.T))
    (hV : H1Skew.ιS X.V * H1Skew.subst m h = H1Skew.subst m h * H1Skew.rotS ζ hζ0 (H1Skew.ιS X.V))
    (hsym : Polynomial.eval₂ HahnSeries.C (H1NF.chiLS ζ h) X.σ =
      Ψ (ι X.σ) * H1NF.chiDerLS ζ h ^ a)
    (P : Rt) (hP : P = X.T ∨ P = X.V) (p : Kt[X])
    (hp : zsum (zfun G X.σ a) hz p = gaugeR (omegaG X.T X.σ a) P) (i : ℕ) :
    chiHom ζ hζ0 m h hm (Ψ (p.coeff i)) = Ψ (p.coeff i) := by
  obtain ⟨-, -, -, -, -, -, -, ha0, hab, -, -, -, -, -, -, -⟩ := hy
  have hb : b = a * (e + 1) := H1Poly.b_eq_of_H1 hab hH
  have hσdeg : X.σ.natDegree = a * (e + 1) := X.degσ.trans hb
  have hσ : X.σ ≠ 0 := by
    rintro h0; rw [h0, natDegree_zero] at hσdeg
    exact absurd hσdeg.symm (Nat.mul_ne_zero ha0.ne' (by omega))
  have hzχ := z_chi' ha0.ne' hσdeg hG hζ hζ0 hm hsym
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  rw [Ψ_poly] at hsym
  have hW := W_fixed (hm := hm) hσ X.ordT X.lcT hT hsym
  have hPfix : ιS P * subst m h = subst m h * rotS ζ hζ0 (ιS P) := by
    rcases hP with rfl | rfl
    · exact hT
    · exact hV
  exact coeff_fixed hz hzχ hW hPfix p hp i

end DC1.H1B
