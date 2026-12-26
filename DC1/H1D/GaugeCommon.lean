import DC1.H1.GaugeAPI

/-!
# H1D: common tools for (G2)–(G4)

* `rt_sum`, `rt_hom_ext`: `L = Σ ℓ_j ∂^j`; ring maps out of `ℂ(x)[∂]` are determined on
  `ℂ(x)` and `∂`.
* `Kt_ringHom_ext_LS`, `rotLSHom`, `comp_rot_Ψ`: `(Ψ f)(ζ⁻¹ (x + k)) = Ψ (f(ζ⁻¹ x + ζ⁻¹ k))`.
* `XiHom m k`: `Z ↦ Π γ(Z) Π⁻¹` for `Π = subst m (C k)` (a translation), with its values on
  `ofLS` and `∂`.
* `top2`: the two top coefficients of `Σ_j φ_j (∂ + t)^j`, and their uniqueness.
-/

set_option maxHeartbeats 400000

noncomputable section

namespace DC1.H1Skew

open DC1 Polynomial AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity
open DC1.HalfInt (Ψ Dinf)

/-! ## Normal forms in `ℂ(x)[∂]` -/

theorem rt_sum (L : Rt) (N : ℕ) (hN : ordR L < N) :
    L = ∑ j ∈ Finset.range N, normalCoefficient oreD ((coeffs L).coeff j) * dR ^ j := by
  conv_lhs => rw [← Found.normalForm_coeffs L, (coeffs L).as_sum_range' N hN]
  rw [show normalForm oreD (∑ i ∈ Finset.range N, monomial i ((coeffs L).coeff i)) =
      normalFormAddHom oreD (∑ i ∈ Finset.range N, monomial i ((coeffs L).coeff i)) from rfl,
    map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact normalForm_monomial oreD j _

theorem rt_hom_ext {A : Type*} [Ring A] {f g : Rt →+* A}
    (hc : ∀ b, f (normalCoefficient oreD b) = g (normalCoefficient oreD b))
    (hd : f dR = g dR) : f = g := by
  ext L
  rw [rt_sum L (ordR L + 1) (Nat.lt_succ_self _), map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, hc, hd]

/-! ## `Ψ` -/

theorem Ψ_injective : Function.Injective Ψ := Ψ.injective

theorem Ψ_const (c : ℂ) : Ψ (algebraMap ℂ Kt c) = HahnSeries.C c := by
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, HalfInt.Ψ_poly, Polynomial.algebraMap_eq]
  simp [HalfInt.φinf]

theorem Ψ_X : Ψ (algebraMap ℂ[X] Kt X) = HalfInt.yinv := by
  rw [HalfInt.Ψ_poly]; simp [HalfInt.φinf]

theorem Ψ_smul (c : ℂ) (f : Kt) : Ψ (c • f) = HahnSeries.C c * Ψ f := by
  rw [Algebra.smul_def, map_mul, Ψ_const]

theorem Kt_ringHom_ext_LS {f g : Kt →+* LaurentSeries ℂ}
    (hC : ∀ c : ℂ, f (algebraMap ℂ Kt c) = g (algebraMap ℂ Kt c))
    (hX : f (algebraMap ℂ[X] Kt X) = g (algebraMap ℂ[X] Kt X)) : f = g := by
  have hp : ∀ p : ℂ[X], f (algebraMap ℂ[X] Kt p) = g (algebraMap ℂ[X] Kt p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, hX]
      congr 1
      have hCa : algebraMap ℂ[X] Kt (C a) = algebraMap ℂ Kt a := by
        rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_eq]
      rw [hCa, hC]
  refine RingHom.ext fun x => ?_
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) x
  simp only [map_div₀, hp]

/-! ## `rotLS` is a ring map -/

theorem rotS_ofLS (ζ : ℂ) (hζ : ζ ≠ 0) (F : LaurentSeries ℂ) :
    rotS ζ hζ (ofLS F) = ofLS (rotLS ζ F) := by
  have := rotS_ofLS_mul_dX_pow ζ hζ F 0
  simpa using this

theorem rotLS_one (ζ : ℂ) : rotLS ζ 1 = 1 := by
  ext n
  show ζ ^ n * (1 : LaurentSeries ℂ).coeff n = (1 : LaurentSeries ℂ).coeff n
  rw [← HahnSeries.C_one, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs with h
  · rw [h]; simp
  · simp

theorem rotS_dX (ζ : ℂ) (hζ : ζ ≠ 0) : rotS ζ hζ dX = ofLS (HahnSeries.C ζ) * dX := by
  have := rotS_ofLS_mul_dX_pow ζ hζ 1 1
  rw [map_one, one_mul, pow_one, pow_one] at this
  rw [this, ← HahnSeries.C_mul_eq_smul, rotLS_one, mul_one]

/-- `rotLS ζ` as a ring map. -/
def rotLSHom (ζ : ℂ) (hζ : ζ ≠ 0) : LaurentSeries ℂ →+* LaurentSeries ℂ where
  toFun := rotLS ζ
  map_one' := ofLS_injective (by rw [← rotS_ofLS ζ hζ, map_one, map_one])
  map_mul' F G := ofLS_injective (by rw [← rotS_ofLS ζ hζ, map_mul, map_mul, map_mul, rotS_ofLS,
    rotS_ofLS])
  map_zero' := ofLS_injective (by rw [← rotS_ofLS ζ hζ, map_zero, map_zero])
  map_add' F G := ofLS_injective (by rw [← rotS_ofLS ζ hζ, map_add, map_add, map_add, rotS_ofLS,
    rotS_ofLS])

theorem rotLSHom_apply (ζ : ℂ) (hζ : ζ ≠ 0) (F : LaurentSeries ℂ) :
    rotLSHom ζ hζ F = rotLS ζ F := rfl

theorem psLS_C (k : ℂ) : psLS (PowerSeries.C k) = HahnSeries.C k :=
  HahnSeries.ofPowerSeries_C k

/-- `(Ψ f)(ζ⁻¹ (x + k)) = Ψ (f (ζ⁻¹ x + ζ⁻¹ k))`. -/
theorem comp_rot_Ψ (ζ : ℂ) (hζ : ζ ≠ 0) (k : ℂ) (f : Kt) :
    compLS (rotLS ζ (Ψ f)) (PowerSeries.C k) = Ψ (affK ζ⁻¹ (ζ⁻¹ * k) (inv_ne_zero hζ) f) := by
  have hm : PowerSeries.constantCoeff (1 : PowerSeries ℂ) = 1 := map_one _
  have := Kt_ringHom_ext_LS (f := ((compHom 1 (PowerSeries.C k) hm).comp (rotLSHom ζ hζ)).comp Ψ)
    (g := Ψ.comp (affK ζ⁻¹ (ζ⁻¹ * k) (inv_ne_zero hζ) : Kt →+* Kt)) (fun c => by
      simp only [RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.commutes, Ψ_const, rotLSHom_apply,
        compHom_apply]
      rw [HahnSeries.C_apply, rotLS_single, zpow_zero, one_mul, ← HahnSeries.C_apply, compLS_C]) (by
      simp only [RingHom.comp_apply, RingHom.coe_coe, Ψ_X, rotLSHom_apply, compHom_apply]
      rw [affK_algebraMap, HalfInt.Ψ_poly]
      rw [HalfInt.yinv, rotLS_single, zpow_neg, zpow_one, mul_one,
        show HahnSeries.single (-1 : ℤ) ζ⁻¹ = HahnSeries.C ζ⁻¹ * HalfInt.yinv by
          rw [HalfInt.yinv, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one],
        ← compHom_apply 1 _ hm, map_mul, compHom_apply, compHom_apply, compLS_C, compLS_yinv,
        psLS_C]
      simp only [HalfInt.φinf, coe_eval₂RingHom, X_comp, eval₂_add, eval₂_mul, eval₂_C, eval₂_X,
        map_mul, HalfInt.yinv]
      ring)
  exact congrArg (fun φ : Kt →+* LaurentSeries ℂ => φ f) this

/-! ## Conjugation by a translation substitution -/

section Xi

variable (ζ : ℂ) (hζ : ζ ≠ 0) (m : PowerSeries ℂ) (k : ℂ) (hm : PowerSeries.constantCoeff m = 1)

/-- `Z ↦ Π γ(Z) Π⁻¹`, `Π = subst m (C k)`. -/
def XiHom : SX →+* SX where
  toFun Z := subst m (PowerSeries.C k) * rotS ζ hζ Z * (subst m (PowerSeries.C k))⁻¹
  map_one' := by rw [map_one, mul_one, mul_inv_cancel₀ (subst_ne_zero m _ hm)]
  map_mul' Z W := by
    have h1 := inv_mul_cancel₀ (subst_ne_zero m (PowerSeries.C k) hm)
    rw [map_mul]
    calc _ = subst m (PowerSeries.C k) * rotS ζ hζ Z * 1 * rotS ζ hζ W *
          (subst m (PowerSeries.C k))⁻¹ := by noncomm_ring
      _ = _ := by rw [← h1]; noncomm_ring
  map_zero' := by rw [map_zero, mul_zero, zero_mul]
  map_add' Z W := by rw [map_add, mul_add, add_mul]

theorem XiHom_apply (Z : SX) : XiHom ζ hζ m k hm Z =
    subst m (PowerSeries.C k) * rotS ζ hζ Z * (subst m (PowerSeries.C k))⁻¹ := rfl

theorem XiHom_mul_subst (Z : SX) :
    XiHom ζ hζ m k hm Z * subst m (PowerSeries.C k) = subst m (PowerSeries.C k) * rotS ζ hζ Z := by
  rw [XiHom_apply, mul_assoc, inv_mul_cancel₀ (subst_ne_zero m _ hm), mul_one]

theorem XiHom_ofLS (F : LaurentSeries ℂ) :
    XiHom ζ hζ m k hm (ofLS F) = ofLS (compLS (rotLS ζ F) (PowerSeries.C k)) := by
  rw [XiHom_apply, rotS_ofLS, subst_mul_ofLS', mul_assoc,
    mul_inv_cancel₀ (subst_ne_zero m _ hm), mul_one]

theorem Dinf_psLS_C (k : ℂ) : Dinf (psLS (PowerSeries.C k)) = 0 := by
  rw [psLS_C, Dinf_C]

/-- `ν = m'/m`. -/
abbrev nuLS (m : PowerSeries ℂ) : LaurentSeries ℂ := Dinf (psLS m) * (psLS m)⁻¹

include hm in
theorem subst_C_mul_dX :
    subst m (PowerSeries.C k) * dX = (dX - ofLS (nuLS m)) * subst m (PowerSeries.C k) := by
  rw [subst_mul_dX' m _ hm, Dinf_psLS_C, add_zero, inv_one, map_one, one_mul]

theorem XiHom_dX : XiHom ζ hζ m k hm dX = ofLS (HahnSeries.C ζ) * (dX - ofLS (nuLS m)) := by
  have e : subst m (PowerSeries.C k) * (ofLS (HahnSeries.C ζ) * dX) =
      ofLS (HahnSeries.C ζ) * (dX - ofLS (nuLS m)) * subst m (PowerSeries.C k) := by
    rw [← mul_assoc, subst_mul_ofLS', compLS_C, mul_assoc, subst_C_mul_dX m k hm, ← mul_assoc]
  rw [XiHom_apply, rotS_dX, e, mul_assoc, mul_inv_cancel₀ (subst_ne_zero m _ hm), mul_one]

theorem XiHom_ιS_coeff (f : Kt) : XiHom ζ hζ m k hm (ιS (normalCoefficient oreD f)) =
    ofLS (Ψ (affK ζ⁻¹ (ζ⁻¹ * k) (inv_ne_zero hζ) f)) := by
  rw [ιS_coeff, XiHom_ofLS, comp_rot_Ψ ζ hζ]

theorem XiHom_ιS_dR : XiHom ζ hζ m k hm (ιS dR) = ofLS (HahnSeries.C ζ) * (dX - ofLS (nuLS m)) := by
  rw [dR, ιS_var, XiHom_dX]

end Xi

/-! ## The two top coefficients -/

theorem ordLt_one_mono {n : ℕ} {R : SX} (hR : OrdLt n R) : OrdLt (n + 1) R := hR.mono (by omega)

theorem pow_dX_add (t : LaurentSeries ℂ) (n : ℕ) : ∃ R, OrdLt n R ∧
    (dX + ofLS t) ^ (n + 1) = dX ^ (n + 1) + ofLS (((n + 1 : ℕ) : LaurentSeries ℂ) * t) * dX ^ n + R := by
  induction n with
  | zero => exact ⟨0, ordLt_zero 0, by simp⟩
  | succ n ih =>
    obtain ⟨R, hR, e⟩ := ih
    refine ⟨ofLS (((n + 1 : ℕ) : LaurentSeries ℂ) * Dinf t) * dX ^ n + dX * R +
      ofLS (((n + 1 : ℕ) : LaurentSeries ℂ) * t * t) * dX ^ n + ofLS t * R, ?_, ?_⟩
    · exact (((ordLt_term (by omega) _).add hR.dX_mul).add (ordLt_term (by omega) _)).add
        ((hR.ofLS_mul t).mono (by omega))
    · rw [pow_succ', e]
      have hd := dX_mul_ofLS (((n + 1 : ℕ) : LaurentSeries ℂ) * t)
      rw [Dinf_mul, show Dinf ((n + 1 : ℕ) : LaurentSeries ℂ) = 0 by
        rw [← map_natCast HahnSeries.C, Dinf_C], zero_mul, zero_add] at hd
      have e2 : ofLS (((n + 1 + 1 : ℕ) : LaurentSeries ℂ) * t) =
          ofLS (((n + 1 : ℕ) : LaurentSeries ℂ) * t) + ofLS t := by
        rw [← map_add]; congr 1; push_cast; ring
      rw [e2]
      simp only [map_mul] at hd ⊢
      calc (dX + ofLS t) * (dX ^ (n + 1) + ofLS ↑(n + 1) * ofLS t * dX ^ n + R)
          = dX ^ (n + 1 + 1) + (dX * (ofLS ↑(n + 1) * ofLS t)) * dX ^ n + dX * R +
            ofLS t * dX ^ (n + 1) + ofLS t * (ofLS ↑(n + 1) * ofLS t) * dX ^ n + ofLS t * R := by
            rw [pow_succ' dX (n + 1)]; noncomm_ring
        _ = _ := by
          have hc : ofLS t * ofLS (((n + 1 : ℕ) : LaurentSeries ℂ)) =
              ofLS (((n + 1 : ℕ) : LaurentSeries ℂ)) * ofLS t := ofLS_comm _ _
          rw [hd, pow_succ dX n, ← mul_assoc (ofLS t) (ofLS _), hc]
          simp only [← (Commute.self_pow dX n).eq]
          noncomm_ring

theorem pow_dX_add_ordLt (t : LaurentSeries ℂ) (n : ℕ) : OrdLt (n + 1) ((dX + ofLS t) ^ n) := by
  rcases n with _ | n
  · exact ⟨fun _ => 1, by simp⟩
  · obtain ⟨R, hR, e⟩ := pow_dX_add t n
    rw [e]
    have h1 := ordLt_term (a := n + 1 + 1) (j := n + 1) (by omega) 1
    rw [map_one, one_mul] at h1
    exact (h1.add (ordLt_term (by omega) _)).add (hR.mono (by omega))

theorem pow_dX_add_top (t : LaurentSeries ℂ) (n : ℕ) : ∃ R, OrdLt n R ∧
    (dX + ofLS t) ^ n = dX ^ n + R := by
  rcases n with _ | n
  · exact ⟨0, ordLt_zero 0, by simp⟩
  · obtain ⟨R, hR, e⟩ := pow_dX_add t n
    exact ⟨ofLS (((n + 1 : ℕ) : LaurentSeries ℂ) * t) * dX ^ n + R,
      (ordLt_term (by omega) _).add (hR.mono (by omega)), by rw [e, add_assoc]⟩

theorem sum_top2 (φ : ℕ → LaurentSeries ℂ) (t : LaurentSeries ℂ) (n : ℕ) : ∃ R, OrdLt n R ∧
    ∑ j ∈ Finset.range (n + 2), ofLS (φ j) * (dX + ofLS t) ^ j =
      ofLS (φ (n + 1)) * dX ^ (n + 1) +
        ofLS (φ n + φ (n + 1) * (((n + 1 : ℕ) : LaurentSeries ℂ) * t)) * dX ^ n + R := by
  obtain ⟨Rn, hRn, en⟩ := pow_dX_add_top t n
  obtain ⟨R1, hR1, e1⟩ := pow_dX_add t n
  refine ⟨∑ j ∈ Finset.range n, ofLS (φ j) * (dX + ofLS t) ^ j + ofLS (φ n) * Rn +
    ofLS (φ (n + 1)) * R1, ((ordLt_sum _ fun j hj => ((pow_dX_add_ordLt t j).ofLS_mul _).mono
      (by rw [Finset.mem_range] at hj; omega)).add (hRn.ofLS_mul _)).add (hR1.ofLS_mul _), ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ, en, e1]
  simp only [map_add, map_mul]
  noncomm_ring

theorem top2_unique {n : ℕ} {c d c' d' : LaurentSeries ℂ} {R R' : SX} (hR : OrdLt n R)
    (hR' : OrdLt n R')
    (h : ofLS c * dX ^ (n + 1) + ofLS d * dX ^ n + R = ofLS c' * dX ^ (n + 1) + ofLS d' * dX ^ n + R') :
    c = c' ∧ d = d' := by
  rw [add_assoc, add_assoc] at h
  have hc := top_unique ((ordLt_term (by omega) d).add (hR.mono (by omega)))
    ((ordLt_term (by omega) d').add (hR'.mono (by omega))) h
  subst hc
  exact ⟨rfl, top_unique hR hR' (add_left_cancel h)⟩

theorem coeff_unique (N : ℕ) (c c' : ℕ → LaurentSeries ℂ)
    (h : ∑ j ∈ Finset.range N, ofLS (c j) * dX ^ j = ∑ j ∈ Finset.range N, ofLS (c' j) * dX ^ j) :
    ∀ j < N, c j = c' j := by
  induction N with
  | zero => intro j hj; omega
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_comm, add_comm _ (ofLS (c' N) * _)] at h
    have hN := top_unique ⟨c, rfl⟩ ⟨c', rfl⟩ h
    rw [hN] at h
    have h' := add_left_cancel h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact ih h' j hj
    · exact hN

end DC1.H1Skew
