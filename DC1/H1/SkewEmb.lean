import DC1.H1.SkewInv
import DC1.H1.Band
import DC1.HalfInt.LowInf

/-!
# `ℂ(x)[∂_x] ⊂ 𝒮_x`

* `ofLS : ℂ((y)) →+* 𝒮_x`, `y = x⁻¹` (constant coefficients: no twist).
* `ιS : Rt →+* 𝒮_x` : `c ↦ ofLS (Ψ c)` (Laurent expansion at `x = ∞`), `∂_x ↦ dX`.
-/

noncomputable section

namespace DC1.H1Skew

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open DC1.HalfInt (Ψ Dinf)

/-- `Σ u_k y^k ↦ Σ x^{-k} u_k`. -/
def ofLSfun (u : LaurentSeries ℂ) : SX :=
  mk (fun k => algebraMap ℂ Kt (u.coeff k)) ⟨u.order, fun k hk => by
    by_contra h
    exact hk (show algebraMap ℂ Kt (u.coeff k) = 0 by
      rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), map_zero])⟩

@[simp] theorem cf_ofLSfun (u : LaurentSeries ℂ) (k : ℤ) :
    cf (ofLSfun u) k = algebraMap ℂ Kt (u.coeff k) := rfl

theorem τ_algebraMap (n : ℤ) (c : ℂ) : τ n (algebraMap ℂ Kt c) = algebraMap ℂ Kt c :=
  AlgEquiv.commutes _ _

/-- `ℂ((y)) → 𝒮_x` as a ring homomorphism. -/
def ofLS : LaurentSeries ℂ →+* SX where
  toFun := ofLSfun
  map_one' := by
    ext k; rw [cf_ofLSfun, cf_one, HahnSeries.coeff_one]; split_ifs <;> simp
  map_mul' u v := by
    ext m
    have hu : ∀ i < u.order, u.coeff i = 0 := fun i hi => HahnSeries.coeff_eq_zero_of_lt_order hi
    have hv : ∀ i < v.order, v.coeff i = 0 := fun i hi => HahnSeries.coeff_eq_zero_of_lt_order hi
    have hu' : ∀ i < u.order, cf (ofLSfun u) i = 0 := fun i hi => by
      rw [cf_ofLSfun, hu i hi, map_zero]
    have hv' : ∀ i < v.order, cf (ofLSfun v) i = 0 := fun i hi => by
      rw [cf_ofLSfun, hv i hi, map_zero]
    rw [cf_ofLSfun, H1Band.coeff_mul_Ico u v hu hv,
      cf_mul_window hu' hv' (Finset.Ico v.order (m - u.order + 1)) (fun j h1 h2 => by
        rw [Finset.mem_Ico]; omega), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [term, cf_ofLSfun, cf_ofLSfun, τ_algebraMap, map_mul]
  map_zero' := by ext k; simp
  map_add' u v := by ext k; simp

@[simp] theorem cf_ofLS (u : LaurentSeries ℂ) (k : ℤ) :
    cf (ofLS u) k = algebraMap ℂ Kt (u.coeff k) := rfl

/-- The Ore relation `∂_x c = c ∂_x + c'` in `𝒮_x`. -/
theorem dX_relation (c : Kt) :
    dX * ofLS (Ψ c) = ofLS (Ψ c) * dX + ofLS (Ψ (oreD c)) := by
  ext m
  rw [cf_add, dX, cf_mono_mul, cf_mul_mono]
  simp only [cf_ofLS]
  rw [τ_algebraMap, τ_X, show oreD.toFun c = oreD c from rfl, HalfInt.Ψ_oreD, HalfInt.Dinf_coeff]
  simp only [map_neg, map_mul, map_intCast]
  push_cast
  ring

/-- `ℂ(x)[∂_x] → 𝒮_x` (Laurent expansion at `∞`, `∂_x ↦ x⁻¹θ`). -/
def ιS : Rt →+* SX := oreLift oreD ⟨ofLS.comp Ψ, dX, dX_relation⟩

theorem ιS_coeff (c : Kt) : ιS (normalCoefficient oreD c) = ofLS (Ψ c) :=
  oreLift_coefficient _ _ c

theorem ιS_var : ιS (normalVariable oreD) = dX := oreLift_variable _ _

/-! ## The rotation `γ(X) = R X R⁻¹`, `(R u)(x) = u(ζ⁻¹ x)`: `x^{-k} c(θ) ↦ ζ^k x^{-k} c(θ)` -/

/-- `γ` on coefficients. -/
def rotFun (ζ : ℂ) (f : SX) : SX :=
  mk (fun k => algebraMap ℂ Kt (ζ ^ k) * cf f k) ⟨ord f, fun k hk => by
    by_contra h
    exact hk (show algebraMap ℂ Kt (ζ ^ k) * cf f k = 0 by
      rw [cf_lt_ord (by simp only [Set.mem_setOf_eq, not_le] at h; omega), mul_zero])⟩

@[simp] theorem cf_rotFun (ζ : ℂ) (f : SX) (k : ℤ) :
    cf (rotFun ζ f) k = algebraMap ℂ Kt (ζ ^ k) * cf f k := rfl

/-- `γ = Ad R` as a ring homomorphism of `𝒮_x`. -/
def rotS (ζ : ℂ) (hζ : ζ ≠ 0) : SX →+* SX where
  toFun := rotFun ζ
  map_one' := by
    ext k; rw [cf_rotFun, cf_one]; split_ifs with h <;> simp [h]
  map_mul' f g := by
    ext m
    have hf : ∀ i < ord f, cf f i = 0 := fun i hi => cf_lt_ord hi
    have hg : ∀ i < ord g, cf g i = 0 := fun i hi => cf_lt_ord hi
    have hf' : ∀ i < ord f, cf (rotFun ζ f) i = 0 := fun i hi => by rw [cf_rotFun, hf i hi, mul_zero]
    have hg' : ∀ i < ord g, cf (rotFun ζ g) i = 0 := fun i hi => by rw [cf_rotFun, hg i hi, mul_zero]
    set W := Finset.Ico (ord g) (m - ord f + 1)
    have hW : ∀ j, ord g ≤ j → j + ord f ≤ m → j ∈ W := fun j h1 h2 => by
      rw [Finset.mem_Ico]; omega
    rw [cf_rotFun, cf_mul_window hf hg W hW, cf_mul_window hf' hg' W hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [term, cf_rotFun, map_mul, τ_algebraMap]
    rw [show m = (m - j) + j by ring, zpow_add₀ hζ, map_mul]
    simp only [show m - j + j - j = m - j by ring]
    ring
  map_zero' := by ext k; simp
  map_add' f g := by ext k; simp [mul_add]

/-! ## The substitution operator `m χ̃* = m Σ_n (χ̃ - x)^n ∂_x^n / n!` -/

/-- Power series in `y = x⁻¹` as Laurent series. -/
abbrev psLS (m : PowerSeries ℂ) : LaurentSeries ℂ := HahnSeries.ofPowerSeries ℤ ℂ m

theorem psLS_coeff_neg (m : PowerSeries ℂ) {i : ℤ} (hi : i < 0) : (psLS m).coeff i = 0 := by
  rw [psLS, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, hn⟩
  simp only [Nat.castOrderEmbedding_apply] at hn
  omega

theorem ord_ofLS_psLS_nonneg (m : PowerSeries ℂ) : ∀ i < 0, cf (ofLS (psLS m)) i = 0 := by
  intro i hi
  rw [cf_ofLS, psLS_coeff_neg m hi, map_zero]

theorem cf_dX_pow_lt (n : ℕ) : ∀ i < (n : ℤ), cf (dX ^ n) i = 0 := by
  induction n with
  | zero => intro i hi; rw [pow_zero, cf_one_ne (by omega)]
  | succ n ih =>
    intro i hi
    rw [pow_succ, dX, cf_mul_mono, ← dX]
    rw [ih (i - 1) (by push_cast at hi; omega), map_zero, zero_mul]

/-- The `n`-th term `m h^n ∂_x^n / n!` (all shifts `≥ n`). -/
def substTerm (m h : PowerSeries ℂ) (n : ℕ) : SX :=
  ((n.factorial : ℂ)⁻¹) • (ofLS (psLS m) * ofLS (psLS h) ^ n * dX ^ n)

theorem cf_ofLS_pow_lt (h : PowerSeries ℂ) (n : ℕ) : ∀ i < 0, cf (ofLS (psLS h) ^ n) i = 0 := by
  intro i hi
  rw [← map_pow, ← map_pow, cf_ofLS, psLS_coeff_neg _ hi, map_zero]

theorem cf_substTerm_lt (m h : PowerSeries ℂ) (n : ℕ) :
    ∀ i < (n : ℤ), cf (substTerm m h n) i = 0 := by
  intro i hi
  unfold substTerm
  show HahnSeries.coeff ((n.factorial : ℂ)⁻¹ • (show HahnSeries ℤ Kt from _)) i = 0
  rw [HahnSeries.coeff_smul]
  have h1 : ∀ i < (0 : ℤ) + 0, cf (ofLS (psLS m) * ofLS (psLS h) ^ n) i = 0 := fun i hi =>
    cf_mul_lt (ord_ofLS_psLS_nonneg m) (cf_ofLS_pow_lt h n) hi
  have := cf_mul_lt h1 (cf_dX_pow_lt n) (m := i) (by omega)
  rw [show HahnSeries.coeff (show HahnSeries ℤ Kt from
      ofLS (psLS m) * ofLS (psLS h) ^ n * dX ^ n) i = 0 from this, smul_zero]

/-- `m χ̃*` with `χ̃(x) = x + h(x⁻¹)`: `Σ_n m h^n ∂_x^n / n!` (finite in each shift). -/
def subst (m h : PowerSeries ℂ) : SX :=
  mk (fun k => ∑ n ∈ Finset.range (k.toNat + 1), cf (substTerm m h n) k) ⟨0, fun k hk => by
    by_contra hk0
    simp only [Set.mem_setOf_eq, not_le] at hk0
    apply hk
    show ∑ n ∈ Finset.range (k.toNat + 1), cf (substTerm m h n) k = 0
    rw [show k.toNat = 0 by omega, Finset.sum_range_one]
    exact cf_substTerm_lt m h 0 k (by omega)⟩

theorem cf_subst (m h : PowerSeries ℂ) (k : ℤ) :
    cf (subst m h) k = ∑ n ∈ Finset.range (k.toNat + 1), cf (substTerm m h n) k := rfl

/-! ## `ιS` is injective -/

/-- `∂_x^j = x^{-j} p_j(θ)`, `p_{j+1}(θ) = p_j(θ - 1) θ`. -/
def pj : ℕ → ℂ[X]
  | 0 => 1
  | j + 1 => (pj j).comp (C 1 * X + C (-((1 : ℤ) : ℂ))) * X

theorem pj_monic (j : ℕ) : (pj j).Monic ∧ (pj j).natDegree = j := by
  induction j with
  | zero => exact ⟨monic_one, natDegree_one⟩
  | succ j ih =>
    have hl : (C (1 : ℂ) * X + C (-((1 : ℤ) : ℂ))).Monic := by
      rw [C_1, one_mul]; exact monic_X_add_C _
    have hd : (C (1 : ℂ) * X + C (-((1 : ℤ) : ℂ))).natDegree = 1 := by
      rw [C_1, one_mul]; exact natDegree_X_add_C _
    refine ⟨(ih.1.comp hl (by rw [hd]; norm_num)).mul monic_X, ?_⟩
    show ((pj j).comp (C 1 * X + C (-((1 : ℤ) : ℂ))) * X).natDegree = j + 1
    rw [(ih.1.comp hl (by rw [hd]; norm_num)).natDegree_mul monic_X, natDegree_comp, hd, ih.2,
      natDegree_X, mul_one]

theorem τ_algebraMap_poly (n : ℤ) (p : ℂ[X]) :
    τ n (algebraMap ℂ[X] Kt p) = algebraMap ℂ[X] Kt (p.comp (C 1 * X + C (-(n : ℂ)))) := by
  rw [τ, affK_algebraMap]

theorem dX_pow (j : ℕ) : dX ^ j = mono j (algebraMap ℂ[X] Kt (pj j)) := by
  induction j with
  | zero => rw [pow_zero, pj, map_one]; exact (mono_zero_one).symm
  | succ j ih =>
    rw [pow_succ, ih, dX, mono_mul_mono, τ_algebraMap_poly, ← map_mul, Nat.cast_succ]
    rfl

theorem ιS_eq_sum (L : Rt) :
    ιS L = ∑ j ∈ (coeffs L).support, ofLS (Ψ ((coeffs L).coeff j)) * dX ^ j := by
  show OreDivision.OreAmbient.eval oreD
    (⟨ofLS.comp Ψ, dX, dX_relation⟩ : OreDivision.OreAmbient Kt SX oreD) (coeffs L) = _
  rw [OreDivision.OreAmbient.eval, Polynomial.sum_def]
  rfl

theorem cf_ιS (L : Rt) (k : ℤ) :
    cf (ιS L) k = algebraMap ℂ[X] Kt (∑ j ∈ (coeffs L).support,
      C ((Ψ ((coeffs L).coeff j)).coeff (k - j)) * pj j) := by
  rw [ιS_eq_sum, cf_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dX_pow, cf_mul_mono, cf_ofLS, τ_algebraMap, map_mul,
    IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_eq]

theorem ιS_injective : Function.Injective ιS := by
  rw [injective_iff_map_eq_zero]
  intro L hL
  by_contra hL0
  have hc : coeffs L ≠ 0 := by
    intro h; apply hL0
    exact (normalFormAddEquiv oreD).symm.injective (by
      show coeffs L = (normalFormAddEquiv oreD).symm 0
      rw [h, map_zero])
  set n := (coeffs L).natDegree
  set c := (coeffs L).coeff n
  have hcn : c ≠ 0 := leadingCoeff_ne_zero.2 hc
  have hΨ : Ψ c ≠ 0 := (map_ne_zero Ψ).2 hcn
  set v := (Ψ c).order
  have h := congrArg (fun f => cf f (v + n)) hL
  simp only [cf_zero] at h
  rw [cf_ιS] at h
  have h' := (injective_iff_map_eq_zero (algebraMap ℂ[X] Kt)).1
    (IsFractionRing.injective ℂ[X] Kt) _ h
  have := congrArg (fun p => p.coeff n) h'
  simp only [coeff_zero, finset_sum_coeff, coeff_C_mul] at this
  rw [Finset.sum_eq_single n] at this
  · have hm : (pj n).coeff n = 1 := by
      have := (pj_monic n).1; rw [Monic, leadingCoeff, (pj_monic n).2] at this; exact this
    rw [hm, mul_one,
      show v + (n : ℤ) - (n : ℤ) = v by ring] at this
    exact hΨ (HahnSeries.coeff_order_eq_zero.1 this)
  · intro j hj hjn
    have hjle : j ≤ n := le_natDegree_of_mem_supp j hj
    rw [coeff_eq_zero_of_natDegree_lt (p := pj j) (n := n) (by rw [(pj_monic j).2]; omega), mul_zero]
  · intro hn; exact absurd (mem_support_iff.2 hcn) hn

/-! ## `𝒟 → 𝒮_x` -/

open scoped nonZeroDivisors

/-- `A → 𝒮_x`. -/
def ιAS : A →+* SX := ιS.comp Found.jA

theorem ιAS_injective : Function.Injective ιAS := by
  intro a b h
  apply ιA_injective'
  rw [← Found.ιR_jA, ← Found.ιR_jA]
  congr 1
  exact ιS_injective h

theorem ιAS_ne_zero (s : A⁰) : ιAS s ≠ 0 := by
  intro h
  exact nonZeroDivisors.ne_zero s.2 (ιAS_injective (by rw [h, map_zero]))

/-- `𝒟 = Frac A → 𝒮_x` (universal property of the Ore localisation). -/
def ιD : 𝒟 →+* SX :=
  OreLocalization.universalHom ιAS
    { toFun := fun s => Units.mk0 (ιAS s) (ιAS_ne_zero s)
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
    (fun _ => rfl)

theorem ιD_ιA (a : A) : ιD (ιA a) = ιAS a :=
  OreLocalization.universalHom_commutes _ _ _

theorem ιD_eq_zero {x : 𝒟} (h : ιD x = 0) : x = 0 := by
  induction x using OreLocalization.ind with
  | _ r s =>
    change (((Units.mk0 (ιAS s) (ιAS_ne_zero s))⁻¹ : Units SX) : SX) * ιAS r = 0 at h
    have hr : ιAS r = 0 := by
      have := congrArg (fun z => (Units.mk0 (ιAS s) (ιAS_ne_zero s) : SX) * z) h
      simp only [← mul_assoc, mul_zero] at this
      rwa [Units.mul_inv, one_mul] at this
    rw [show r = 0 from ιAS_injective (by rw [hr, map_zero]), OreLocalization.zero_oreDiv]

/-- Compatibility: `ιD ∘ ιR = ιS`. -/
theorem ιD_ιR (L : Rt) : ιD (ιR L) = ιS L := by
  have hK : (ιD.comp ratToD) = ofLS.comp Ψ := by
    apply IsLocalization.ringHom_ext ℂ[X]⁰
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply]
      rw [DefsAux.ratToD_algebraMap, polyToD, RingHom.comp_apply]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [ιD_ιA, ιAS, RingHom.comp_apply, ← aeval_C (R := ℂ) tA c, Found.jA_aeval, ιS_coeff]
    · simp only [RingHom.comp_apply]
      rw [DefsAux.ratToD_algebraMap, polyToD, RingHom.comp_apply]
      rw [ιD_ιA, ιAS, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Found.jA_aeval, ιS_coeff]
  have := oreLift_unique oreD ⟨ofLS.comp Ψ, dX, dX_relation⟩ (ιD.comp ιR)
    (fun c => by
      rw [RingHom.comp_apply, Found.ιR_coeff]
      exact congrArg (fun f : Kt →+* SX => f c) hK)
    (by
      rw [RingHom.comp_apply, show normalVariable oreD = dR from rfl, ιR_dR, ιD_ιA, ιAS,
        RingHom.comp_apply, Found.jA_dA]
      exact ιS_var)
  exact congrArg (fun f : Rt →+* SX => f L) this

end DC1.H1Skew
