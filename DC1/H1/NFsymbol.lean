import DC1.H1.NFcomm

/-!
# The normal form, symbol part: `σ(χ) = σ · χ'^a`

Compare the `∂^a`-coefficients of `T Π = Π γ(T)` using (S1), (S2), (S3) of `SubstAPI`.
-/

noncomputable section

namespace DC1.H1Skew

open Polynomial
open DC1.HalfInt (Ψ Dinf)

/-! ## `ofLS` is injective -/

theorem subst_ne_zero (m h : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1) :
    subst m h ≠ 0 := by
  intro hz; have := (low_of_one_add (low_subst_sub_one m h hm)).2
  rw [hz, cf_zero] at this; exact zero_ne_one this

/-! ## `f ↦ f ∘ χ̃` is a ring homomorphism (from (S1)) -/

section comp

variable (m h : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1)
include hm

theorem compLS_mul (f g : LaurentSeries ℂ) : compLS (f * g) h = compLS f h * compLS g h := by
  apply ofLS_injective
  apply mul_right_cancel₀ (subst_ne_zero m h hm)
  rw [← subst_mul_ofLS', map_mul, map_mul, ← mul_assoc, subst_mul_ofLS', mul_assoc, subst_mul_ofLS',
    mul_assoc]

theorem compLS_add (f g : LaurentSeries ℂ) : compLS (f + g) h = compLS f h + compLS g h := by
  apply ofLS_injective
  apply mul_right_cancel₀ (subst_ne_zero m h hm)
  rw [← subst_mul_ofLS', map_add, map_add, mul_add, add_mul, subst_mul_ofLS', subst_mul_ofLS']

theorem compLS_one : compLS 1 h = 1 := by
  apply ofLS_injective
  apply mul_right_cancel₀ (subst_ne_zero m h hm)
  rw [← subst_mul_ofLS', map_one, one_mul, mul_one]

/-- `f ↦ f ∘ χ̃` as a ring homomorphism. -/
def compHom : LaurentSeries ℂ →+* LaurentSeries ℂ where
  toFun f := compLS f h
  map_one' := compLS_one m h hm
  map_mul' := compLS_mul m h hm
  map_zero' := by
    have := compLS_add m h hm 0 0
    rw [add_zero] at this
    exact (add_eq_left.1 this.symm)
  map_add' := compLS_add m h hm

theorem compHom_apply (f : LaurentSeries ℂ) : compHom m h hm f = compLS f h := rfl

end comp

/-! ## `compLS` on functions with `f'' = 0` -/

theorem compLS_coeff (f : LaurentSeries ℂ) (h : PowerSeries ℂ) (k : ℤ) :
    (compLS f h).coeff k = ∑ j ∈ Finset.range ((k - f.order).toNat + 1),
      (((j.factorial : ℂ)⁻¹) • (psLS h ^ j * Dinf^[j] f)).coeff k := rfl

theorem compLS_of_D2 (f : LaurentSeries ℂ) (h : PowerSeries ℂ) (hD2 : Dinf (Dinf f) = 0)
    (hlow : ∀ k ≤ f.order, (psLS h * Dinf f).coeff k = 0) :
    compLS f h = f + psLS h * Dinf f := by
  have hD0 : Dinf 0 = 0 := by ext k; rw [HalfInt.Dinf_coeff]; simp
  have hit : ∀ j, 2 ≤ j → Dinf^[j] f = 0 := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    induction i with
    | zero => simpa using hD2
    | succ i ih =>
      rw [show i + 1 + 2 = (i + 2) + 1 by ring, Function.iterate_succ_apply', ih (by omega), hD0]
  ext k
  rw [compLS_coeff, HahnSeries.coeff_add]
  by_cases hk : k ≤ f.order
  · rw [hlow k hk, add_zero, show (k - f.order).toNat = 0 by omega, Finset.sum_range_one]
    simp
  · obtain ⟨N, hN⟩ : ∃ N, (k - f.order).toNat + 1 = N + 2 := ⟨(k - f.order).toNat - 1, by omega⟩
    rw [hN, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero (fun j _ => by
      rw [hit (j + 1 + 1) (by omega), mul_zero, smul_zero, HahnSeries.coeff_zero])]
    simp [add_comm]

theorem compLS_C (c : ℂ) (h : PowerSeries ℂ) : compLS (HahnSeries.C c) h = HahnSeries.C c := by
  rw [compLS_of_D2 _ h (by rw [Dinf_C]; have := Dinf_C 0; rwa [HahnSeries.C_zero] at this)
    (fun k _ => by rw [Dinf_C, mul_zero, HahnSeries.coeff_zero]), Dinf_C, mul_zero, add_zero]

theorem Dinf_yinv : Dinf HalfInt.yinv = 1 := by
  ext k; rw [HalfInt.Dinf_coeff, HalfInt.yinv, HahnSeries.coeff_single, ← HahnSeries.C_one,
    HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, show k - 1 ≠ -1 by omega]

theorem compLS_yinv (h : PowerSeries ℂ) : compLS HalfInt.yinv h = HalfInt.yinv + psLS h := by
  rw [compLS_of_D2 _ h (by rw [Dinf_yinv, ← HahnSeries.C_one, Dinf_C]), Dinf_yinv, mul_one]
  intro k hk
  rw [HalfInt.yinv, HahnSeries.order_single one_ne_zero] at hk
  rw [Dinf_yinv, mul_one, psLS_coeff_neg h (by omega)]

/-! ## Operators of order `< a` -/

/-- `R = Σ_{j < a} c_j(y) ∂^j`. -/
def OrdLt (a : ℕ) (R : SX) : Prop :=
  ∃ c : ℕ → LaurentSeries ℂ, R = ∑ j ∈ Finset.range a, ofLS (c j) * dX ^ j

theorem ordLt_zero (a : ℕ) : OrdLt a 0 :=
  ⟨fun _ => 0, by simp⟩

theorem OrdLt.add {a : ℕ} {R R' : SX} (hR : OrdLt a R) (hR' : OrdLt a R') : OrdLt a (R + R') := by
  obtain ⟨c, rfl⟩ := hR
  obtain ⟨c', rfl⟩ := hR'
  exact ⟨fun j => c j + c' j, by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [map_add, add_mul]⟩

theorem OrdLt.neg {a : ℕ} {R : SX} (hR : OrdLt a R) : OrdLt a (-R) := by
  obtain ⟨c, rfl⟩ := hR
  exact ⟨fun j => -c j, by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [map_neg, neg_mul]⟩

theorem OrdLt.sub {a : ℕ} {R R' : SX} (hR : OrdLt a R) (hR' : OrdLt a R') : OrdLt a (R - R') := by
  rw [sub_eq_add_neg]; exact hR.add hR'.neg

theorem ordLt_sum {a : ℕ} {ι : Type*} (S : Finset ι) {F : ι → SX} (hF : ∀ i ∈ S, OrdLt a (F i)) :
    OrdLt a (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ordLt_zero a
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).add (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

theorem ordLt_term {a j : ℕ} (hj : j < a) (c : LaurentSeries ℂ) : OrdLt a (ofLS c * dX ^ j) := by
  refine ⟨fun i => if i = j then c else 0, ?_⟩
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi])
    (fun h => absurd (Finset.mem_range.2 hj) h)]
  simp

theorem OrdLt.ofLS_mul {a : ℕ} {R : SX} (hR : OrdLt a R) (f : LaurentSeries ℂ) :
    OrdLt a (ofLS f * R) := by
  obtain ⟨c, rfl⟩ := hR
  exact ⟨fun j => f * c j, by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]⟩

theorem OrdLt.dX_mul {a : ℕ} {R : SX} (hR : OrdLt a R) : OrdLt (a + 1) (dX * R) := by
  obtain ⟨c, rfl⟩ := hR
  rw [Finset.mul_sum]
  refine ordLt_sum _ fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [← mul_assoc, dX_mul_ofLS, add_mul, mul_assoc, ← pow_succ']
  exact (ordLt_term (by omega) _).add (ordLt_term (by omega) _)

theorem OrdLt.mono {a b : ℕ} {R : SX} (hR : OrdLt a R) (hab : a ≤ b) : OrdLt b R := by
  obtain ⟨c, rfl⟩ := hR
  exact ordLt_sum _ fun j hj => ordLt_term (by have := Finset.mem_range.1 hj; omega) _

theorem OrdLt.cf_coeff {a : ℕ} {R : SX} (hR : OrdLt a R) (k : ℤ) :
    ∃ p : ℂ[X], p.coeff a = 0 ∧ cf R k = algebraMap ℂ[X] Kt p := by
  obtain ⟨c, rfl⟩ := hR
  refine ⟨∑ j ∈ Finset.range a, C ((c j).coeff (k - j)) * pj j, ?_, ?_⟩
  · rw [finset_sum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := pj j)
      (by rw [(pj_monic j).2]; exact Finset.mem_range.1 hj), mul_zero]
  · rw [cf_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => cf_ofLS_mul_dX_pow _ _ _

/-- Uniqueness of the top coefficient. -/
theorem top_unique {a : ℕ} {c c' : LaurentSeries ℂ} {R R' : SX} (hR : OrdLt a R)
    (hR' : OrdLt a R') (h : ofLS c * dX ^ a + R = ofLS c' * dX ^ a + R') : c = c' := by
  ext n
  have hk := congrArg (fun F => cf F (n + a)) h
  simp only [cf_add, cf_ofLS_mul_dX_pow, add_sub_cancel_right] at hk
  obtain ⟨p, hp, hpR⟩ := hR.cf_coeff (n + a)
  obtain ⟨p', hp', hpR'⟩ := hR'.cf_coeff (n + a)
  rw [hpR, hpR', ← map_add, ← map_add] at hk
  have := congrArg (fun q => q.coeff a) (IsFractionRing.injective ℂ[X] Kt hk)
  simp only [coeff_add, coeff_C_mul, hp, hp', add_zero] at this
  have h1 : (pj a).coeff a = 1 := by
    have := (pj_monic a).1; rw [Monic, leadingCoeff, (pj_monic a).2] at this; exact this
  rwa [h1, mul_one, mul_one] at this

/-! ## Powers of `(1/χ̃')(∂ - μ)` and `Π ∂^n` -/

theorem pow_top (u μ : LaurentSeries ℂ) (n : ℕ) :
    ∃ R, OrdLt n R ∧ (ofLS u * (dX - ofLS μ)) ^ n = ofLS (u ^ n) * dX ^ n + R := by
  induction n with
  | zero => exact ⟨0, ordLt_zero 0, by simp⟩
  | succ n ih =>
    obtain ⟨R, hR, hW⟩ := ih
    refine ⟨ofLS (u * Dinf (u ^ n)) * dX ^ n - ofLS (u * μ * u ^ n) * dX ^ n +
      ofLS u * (dX * R) - ofLS u * (ofLS μ * R), ?_, ?_⟩
    · refine (((ordLt_term (by omega) _).sub (ordLt_term (by omega) _)).add
        (hR.dX_mul.ofLS_mul u)).sub ((hR.ofLS_mul μ).mono (by omega) |>.ofLS_mul u)
    · rw [pow_succ', hW]
      have hd := dX_mul_ofLS (u ^ n)
      simp only [map_mul, map_pow] at hd ⊢
      calc ofLS u * (dX - ofLS μ) * (ofLS u ^ n * dX ^ n + R)
          = ofLS u * ((dX * ofLS u ^ n) * dX ^ n) - ofLS u * ofLS μ * ofLS u ^ n * dX ^ n +
            ofLS u * (dX * R) - ofLS u * (ofLS μ * R) := by noncomm_ring
        _ = _ := by rw [hd, pow_succ', pow_succ']; noncomm_ring

theorem subst_mul_dX_pow_eq (m h : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1) (n : ℕ) :
    subst m h * dX ^ n = (ofLS (1 + Dinf (psLS h))⁻¹ *
      (dX - ofLS (Dinf (psLS m) * (psLS m)⁻¹))) ^ n * subst m h := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, subst_mul_dX' m h hm, ← mul_assoc,
      ← pow_succ]

theorem subst_conj_ordLt (m h : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1) {a : ℕ}
    {R : SX} (hR : OrdLt a R) : ∃ R', OrdLt a R' ∧ subst m h * R = R' * subst m h := by
  rcases a with _ | a
  · obtain ⟨c, rfl⟩ := hR
    exact ⟨0, ordLt_zero 0, by simp⟩
  · exact subst_conj_ordLe' m h hm (a := a) hR

/-- `Π (g ∂^a + R) = ((g ∘ χ̃) χ̃'^{-a} ∂^a + R'') Π`. -/
theorem subst_mul_top (m h : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1) {a : ℕ}
    (g : LaurentSeries ℂ) {R : SX} (hR : OrdLt a R) : ∃ R'', OrdLt a R'' ∧
      subst m h * (ofLS g * dX ^ a + R) =
        (ofLS (compLS g h * ((1 + Dinf (psLS h))⁻¹) ^ a) * dX ^ a + R'') * subst m h := by
  obtain ⟨Ra, hRa, hW⟩ := pow_top (1 + Dinf (psLS h))⁻¹ (Dinf (psLS m) * (psLS m)⁻¹) a
  obtain ⟨R', hR', hPR⟩ := subst_conj_ordLt m h hm hR
  refine ⟨ofLS (compLS g h) * Ra + R', (hRa.ofLS_mul _).add hR', ?_⟩
  rw [mul_add, hPR, ← mul_assoc, subst_mul_ofLS', mul_assoc, subst_mul_dX_pow_eq m h hm, hW, map_mul]
  noncomm_ring

/-! ## The top coefficient of `T`, `γ(T)` -/

theorem ιS_top (L : Rt) {a : ℕ} (ha : ordR L = a) :
    ∃ R, OrdLt a R ∧ ιS L = ofLS (Ψ ((coeffs L).coeff a)) * dX ^ a + R := by
  refine ⟨∑ j ∈ Finset.range a, ofLS (Ψ ((coeffs L).coeff j)) * dX ^ j, ⟨_, rfl⟩, ?_⟩
  obtain ⟨c, hc⟩ := ordLe_ιS L
  have hsum : ιS L = ∑ j ∈ Finset.range (ordR L + 1), ofLS (Ψ ((coeffs L).coeff j)) * dX ^ j := by
    rw [ιS_eq_sum]
    refine Finset.sum_subset (fun j hj => ?_) (fun j _ hj => ?_)
    · rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj)
    · rw [Polynomial.notMem_support_iff.1 hj, map_zero, map_zero, zero_mul]
  rw [hsum, ha, Finset.sum_range_succ, add_comm]

theorem OrdLt.rotS {a : ℕ} {R : SX} (hR : OrdLt a R) (ζ : ℂ) (hζ : ζ ≠ 0) :
    OrdLt a (rotS ζ hζ R) := by
  obtain ⟨c, rfl⟩ := hR
  exact ⟨fun j => ζ ^ j • rotLS ζ (c j), by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ => rotS_ofLS_mul_dX_pow _ _ _ _⟩

/-- **Top coefficient of `T Π = Π γ(T)`**: `c = (ζ^a c(ζ ·)) ∘ χ̃ · χ̃'^{-a}`. -/
theorem top_identity (m h : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1) (ζ : ℂ)
    (hζ : ζ ≠ 0) (L : Rt) {a : ℕ} (ha : ordR L = a)
    (hL : ιS L * subst m h = subst m h * rotS ζ hζ (ιS L)) :
    Ψ ((coeffs L).coeff a) = compLS (ζ ^ a • rotLS ζ (Ψ ((coeffs L).coeff a))) h *
      ((1 + Dinf (psLS h))⁻¹) ^ a := by
  obtain ⟨R, hR, hLR⟩ := ιS_top L ha
  have hG : rotS ζ hζ (ιS L) = ofLS (ζ ^ a • rotLS ζ (Ψ ((coeffs L).coeff a))) * dX ^ a +
      rotS ζ hζ R := by
    rw [hLR, map_add, rotS_ofLS_mul_dX_pow]
  obtain ⟨R2, hR2, hP2⟩ := subst_mul_top m h hm (ζ ^ a • rotLS ζ (Ψ ((coeffs L).coeff a)))
    (hR.rotS ζ hζ)
  rw [hG, hP2, hLR] at hL
  exact top_unique hR hR2 (mul_right_cancel₀ (subst_ne_zero m h hm) hL)

/-! ## From the top identity to `σ(χ) = σ χ'^a` -/

theorem rotLS_add (ζ : ℂ) (f g : LaurentSeries ℂ) : rotLS ζ (f + g) = rotLS ζ f + rotLS ζ g := by
  ext n; simp [rotLS, mul_add]

theorem rotLS_single (ζ : ℂ) (n : ℤ) (c : ℂ) :
    rotLS ζ (HahnSeries.single n c) = HahnSeries.single n (ζ ^ n * c) := by
  ext k
  show ζ ^ k * (HahnSeries.single n c).coeff k = _
  rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs with hk
  · rw [hk]
  · rw [mul_zero]

theorem rotLS_φinf (ζ : ℂ) (σ : ℂ[X]) :
    rotLS ζ (HalfInt.φinf σ) = σ.eval₂ HahnSeries.C (HahnSeries.single (-1 : ℤ) ζ⁻¹) := by
  induction σ using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, rotLS_add, hp, hq, eval₂_add]
  | monomial n c =>
    rw [HalfInt.φinf_monomial, rotLS_single, eval₂_monomial, HahnSeries.single_pow,
      HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add]
    congr 1
    · simp
    · rw [zpow_neg, zpow_natCast, inv_pow, mul_comm]

theorem Dl_psLS (h : PowerSeries ℂ) :
    Found.Dl (psLS h) = psLS (PowerSeries.derivative h) := by
  ext k
  rw [HalfInt.Dl_coeff]
  by_cases hk : k < 0
  · rw [psLS_coeff_neg _ hk]
    by_cases hk1 : k = -1
    · rw [hk1]; simp
    · rw [psLS_coeff_neg _ (by omega), mul_zero]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, by omega⟩
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, psLS,
      HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_derivative]
    push_cast; ring

theorem one_add_Dinf_psLS (h : PowerSeries ℂ) :
    1 + Dinf (psLS h) =
      1 - HahnSeries.single (2 : ℤ) (1 : ℂ) * psLS (PowerSeries.derivative h) := by
  rw [Dinf, Dl_psLS, sub_eq_add_neg]

theorem one_add_Dinf_psLS_ne (h : PowerSeries ℂ) : 1 + Dinf (psLS h) ≠ 0 := by
  intro h0
  have := congrArg (fun F : LaurentSeries ℂ => F.coeff 0) h0
  simp only [HahnSeries.coeff_add, HalfInt.Dinf_coeff, HahnSeries.coeff_zero] at this
  rw [psLS_coeff_neg h (by norm_num)] at this
  simp at this

end DC1.H1Skew
