import DC1.Aprime.Model
import DC1.Found.VR
import DC1.Found.Low

/-!
# The symbol map `σ : ℂ(t)[∂] → 𝓜_0` (part of T5b)

`σ(Σ_j ℓ_j ∂^j) = Σ_j ℓ̂_j τ^{-Kq j} η^j`, where `ℓ̂` is the Laurent expansion of `ℓ` at
`t = 0` with `t = τ^q`. It is additive and multiplicative for the model product at
`s₁ = s₂ = 0` (`σ_mul`), which is the normal-order product formula.
-/

noncomputable section

namespace DC1.Aprime

open Polynomial HahnSeries DC1.Found Model AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity
open scoped RatFunc

local notation "ι" => algebraMap ℂ[X] Kt

/-- The model over `ℂ(η)` (`η` is the variable of `Kt`; `φ = F₀'/F₀`). -/
def ctxK (q : ℕ) (Kq Wq : ℤ) (φ : Kt) (hq : 0 < q) (he : (q : ℤ) < Kq) : Ctx Kt where
  d := dKt
  η := ι X
  φ := φ
  q := q
  Kq := Kq
  Wq := Wq
  dη := by
    show dKt (ι X) = 1
    rw [dKt, Der.extDer_algebraMap]
    simp [Polynomial.derivative']
  hq := hq
  he := he

section
variable {q : ℕ} {Kq Wq : ℤ} {φ : Kt} {hq : 0 < q} {he : (q : ℤ) < Kq}
@[simp] theorem ctxK_d : (ctxK q Kq Wq φ hq he).d = dKt := rfl
@[simp] theorem ctxK_η : (ctxK q Kq Wq φ hq he).η = ι X := rfl
@[simp] theorem ctxK_φ : (ctxK q Kq Wq φ hq he).φ = φ := rfl
@[simp] theorem ctxK_q : (ctxK q Kq Wq φ hq he).q = q := rfl
@[simp] theorem ctxK_Kq : (ctxK q Kq Wq φ hq he).Kq = Kq := rfl
@[simp] theorem ctxK_Wq : (ctxK q Kq Wq φ hq he).Wq = Wq := rfl
end

/-- Coefficients `ℂ → Kt`. -/
def bc : LaurentSeries ℂ →+* LaurentSeries Kt where
  toFun x := x.map (algebraMap ℂ Kt)
  map_one' := HahnSeries.map_one (algebraMap ℂ Kt : ℂ →*₀ Kt)
  map_mul' x y := HahnSeries.map_mul (algebraMap ℂ Kt : ℂ →ₙ+* Kt)
  map_zero' := HahnSeries.map_zero (algebraMap ℂ Kt : ZeroHom ℂ Kt)
  map_add' x y := HahnSeries.map_add (algebraMap ℂ Kt : ℂ →+ Kt)

theorem qmul_inj {q : ℕ} (hq : 0 < q) : Function.Injective (AddMonoidHom.mulLeft (q : ℤ)) :=
  fun a b h => by
    simp only [AddMonoidHom.coe_mulLeft] at h
    exact mul_left_cancel₀ (by exact_mod_cast hq.ne') h

theorem qmul_le {q : ℕ} (hq : 0 < q) (a b : ℤ) :
    AddMonoidHom.mulLeft (q : ℤ) a ≤ AddMonoidHom.mulLeft (q : ℤ) b ↔ a ≤ b := by
  simp only [AddMonoidHom.coe_mulLeft]
  exact mul_le_mul_iff_of_pos_left (by exact_mod_cast hq)

/-- `t ↦ τ^q`. -/
def tq {q : ℕ} (hq : 0 < q) : LaurentSeries ℂ →+* LaurentSeries ℂ :=
  embDomainRingHom (AddMonoidHom.mulLeft (q : ℤ)) (qmul_inj hq) (qmul_le hq)

/-- The Laurent expansion at `0` in `τ`, with coefficients in `Kt`. -/
def hat {q : ℕ} (hq : 0 < q) : Kt →+* LaurentSeries Kt := bc.comp ((tq hq).comp Φ)

theorem hat_coeff_mul {q : ℕ} (hq : 0 < q) (f : Kt) (m : ℤ) :
    (hat hq f).coeff (q * m) = algebraMap ℂ Kt (coeff0 f m) := by
  show (((tq hq) (Φ f)).map (algebraMap ℂ Kt)).coeff (q * m) = _
  rw [HahnSeries.map_coeff, coeff0_eq]
  congr 1
  exact embDomain_coeff (a := m)

theorem hat_coeff_not {q : ℕ} (hq : 0 < q) (f : Kt) {K : ℤ} (hK : ¬ (q : ℤ) ∣ K) :
    (hat hq f).coeff K = 0 := by
  show (((tq hq) (Φ f)).map (algebraMap ℂ Kt)).coeff K = 0
  rw [HahnSeries.map_coeff]
  have : ((tq hq) (Φ f)).coeff K = 0 := by
    apply embDomain_notin_image_support
    rintro ⟨a, _, rfl⟩
    exact hK ⟨a, rfl⟩
  rw [this, map_zero]

theorem hat_coeff_const {q : ℕ} (hq : 0 < q) (f : Kt) (K : ℤ) :
    ∃ c : ℂ, (hat hq f).coeff K = algebraMap ℂ Kt c := by
  by_cases h : (q : ℤ) ∣ K
  · obtain ⟨m, rfl⟩ := h; exact ⟨_, hat_coeff_mul hq f m⟩
  · exact ⟨0, by rw [hat_coeff_not hq f h, map_zero]⟩

variable {q : ℕ} {Kq Wq : ℤ} {φ : Kt} {hq : 0 < q} {he : (q : ℤ) < Kq}

theorem Dl_coeff (x : LaurentSeries ℂ) (m : ℤ) :
    (Dl x).coeff m = ((m + 1 : ℤ) : ℂ) * x.coeff (m + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    zsmul_eq_mul, Nat.cast_one]

local notation "CK" => ctxK q Kq Wq φ hq he

theorem Dξ_hat (f : Kt) : (CK).Dξ 0 (hat hq f) = 0 := by
  ext K
  rw [Ctx.Dξ_coeff, Ctx.Dη_apply]
  simp only [ctxK_d, ctxK_φ, ctxK_Kq, zero_mul, add_zero, HahnSeries.coeff_zero]
  obtain ⟨c, hc⟩ := hat_coeff_const hq f (K - Kq)
  rw [hc]

  exact Derivation.map_algebraMap _ _

theorem Dt_hat (f : Kt) : (CK).Dt 0 (hat hq f) = hat hq (dKt f) := by
  ext K
  rw [Ctx.Dt_coeff, Ctx.Eo_apply, Ctx.Dη_apply]
  simp only [ctxK_d, ctxK_φ, ctxK_Kq, ctxK_q, ctxK_Wq, ctxK_η, zero_mul, add_zero, mul_zero,
    smul_zero, sub_zero]
  obtain ⟨c, hc⟩ := hat_coeff_const hq f (K + q)
  rw [hc]
  rw [Derivation.map_algebraMap, mul_zero, smul_zero, add_zero, ← hc]
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  by_cases h : (q : ℤ) ∣ K
  · obtain ⟨m, rfl⟩ := h
    rw [show (q : ℤ) * m + q = q * (m + 1) by ring, hat_coeff_mul, hat_coeff_mul, coeff0_eq,
      coeff0_eq, ← oreD_apply, Φ_oreD, Dl_coeff, map_mul, Algebra.smul_def]
    congr 1
    congr 1
    push_cast; field_simp
  · have h' : ¬ (q : ℤ) ∣ K + q := fun h'' => h ((Int.dvd_add_left (dvd_refl _)).mp h'')
    rw [hat_coeff_not hq _ h, hat_coeff_not hq _ h', smul_zero]

theorem dX : dKt (ι X) = 1 := by
  rw [dKt, Der.extDer_algebraMap]
  simp [Polynomial.derivative']

theorem hat_d_coeff (f : Kt) (K : ℤ) :
    (hat hq (dKt f)).coeff K = (((K + q : ℤ) : ℂ) / q) • (hat hq f).coeff (K + q) := by
  rw [← Dt_hat (Kq := (q : ℤ) + 1) (Wq := 0) (φ := 0) (he := by omega), Ctx.Dt_coeff, Ctx.Eo_apply,
    Ctx.Dη_apply]
  simp only [ctxK_d, ctxK_φ, ctxK_Kq, ctxK_q, ctxK_Wq, ctxK_η, zero_mul, add_zero,
    smul_zero, sub_zero]
  obtain ⟨c, hc⟩ := hat_coeff_const hq f (K + q)
  rw [hc, Derivation.map_algebraMap, mul_zero, smul_zero, add_zero]

/-! ## The symbol of a monomial -/

/-- `σ(f ∂^j) = f̂ τ^{-Kq j} η^j`. -/
def smono (hq : 0 < q) (Kq : ℤ) (j : ℕ) (f : Kt) : LaurentSeries Kt :=
  hat hq f * single (-(Kq * j)) ((ι X) ^ j)

theorem smono_coeff (j : ℕ) (f : Kt) (K : ℤ) :
    (smono hq Kq j f).coeff K = (hat hq f).coeff (K + Kq * j) * (ι X) ^ j := by
  have := coeff_mul_single_add (r := (ι X) ^ j) (x := hat hq f) (a := K + Kq * j)
    (b := -(Kq * j))
  rwa [show K + Kq * j + -(Kq * j) = K by ring] at this

theorem smono_zero (j : ℕ) : smono hq Kq j 0 = 0 := by simp [smono]

theorem smono_add (j : ℕ) (f g : Kt) :
    smono hq Kq j (f + g) = smono hq Kq j f + smono hq Kq j g := by
  simp [smono, add_mul]

theorem smono_mul (j k : ℕ) (f g : Kt) :
    smono hq Kq j f * smono hq Kq k g = smono hq Kq (j + k) (f * g) := by
  simp only [smono, map_mul]
  rw [show hat hq f * single (-(Kq * j)) ((ι X) ^ j) * (hat hq g * single (-(Kq * k)) ((ι X) ^ k))
      = hat hq f * hat hq g * (single (-(Kq * j)) ((ι X) ^ j) * single (-(Kq * k)) ((ι X) ^ k))
      by ring, single_mul_single, ← _root_.pow_add]
  congr 2; push_cast; ring

theorem hat_const (f : Kt) (K : ℤ) : dKt ((hat hq f).coeff K) = 0 := by
  obtain ⟨c, hc⟩ := hat_coeff_const hq f K
  rw [hc, Derivation.map_algebraMap]

theorem X_mul_dX_pow (k : ℕ) : ι X * dKt ((ι X) ^ k) = (k : Kt) * (ι X) ^ k := by
  rw [Derivation.leibniz_pow, dX]
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, mul_one]; push_cast; ring

theorem Dξ_smono (j : ℕ) (f : Kt) :
    (CK).Dξ 0 (smono hq Kq j f) = (j : ℂ) • smono hq Kq (j - 1) f := by
  ext K
  rw [Ctx.Dξ_coeff, Ctx.Dη_apply, HahnSeries.coeff_smul, smono_coeff, smono_coeff]
  simp only [ctxK_d, ctxK_φ, ctxK_Kq, zero_mul, add_zero, Derivation.leibniz, hat_const,
    smul_zero, smul_eq_mul, Derivation.leibniz_pow, dX]
  rcases j with _ | j
  · simp
  · simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, mul_one, Algebra.smul_def]
    rw [show K - Kq + Kq * ((j + 1 : ℕ) : ℤ) = K + Kq * (j : ℤ) by push_cast; ring]
    rw [show (algebraMap ℂ Kt) ((j + 1 : ℕ) : ℂ) = ((j + 1 : ℕ) : Kt) by simp]
    ring

theorem Dt_smono (k : ℕ) (g : Kt) :
    (CK).Dt 0 (smono hq Kq k g) = smono hq Kq k (dKt g) := by
  ext K
  rw [Ctx.Dt_coeff, Ctx.Eo_apply, Ctx.Dη_apply, smono_coeff, smono_coeff, hat_d_coeff]
  simp only [ctxK_d, ctxK_φ, ctxK_Kq, ctxK_q, ctxK_Wq, ctxK_η, zero_mul, add_zero,
    smul_zero, sub_zero, Derivation.leibniz, hat_const, smul_eq_mul, mul_zero]
  rw [show K + q + Kq * k = K + Kq * k + q by ring]
  have h1 := X_mul_dX_pow k
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have e : (((K + Kq * k + q : ℤ) : ℂ) / q) = ((K + q : ℤ) : ℂ) / q + (Kq : ℂ) / q * k := by
    push_cast; field_simp; ring
  rw [e]
  simp only [Algebra.smul_def, map_add, map_mul, map_natCast]
  linear_combination (algebraMap ℂ Kt (Kq / q)) * ((hat hq g).coeff (K + Kq * k + q)) * h1

theorem Dξ_pow_smono (n j : ℕ) (f : Kt) :
    ((CK).Dξ 0 ^ n) (smono hq Kq j f) = (j.descFactorial n : ℂ) • smono hq Kq (j - n) f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, Dξ_smono, smul_smul,
      Nat.descFactorial_succ, Nat.sub_sub]
    push_cast; ring_nf

theorem Dt_pow_smono (n k : ℕ) (g : Kt) :
    ((CK).Dt 0 ^ n) (smono hq Kq k g) = smono hq Kq k (dKt^[n] g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Dt_smono, Function.iterate_succ_apply']

/-! ## The symbol map and its multiplicativity -/

/-- `σ` on normal forms. -/
def σP (hq : 0 < q) (Kq : ℤ) : Kt[X] →+ LaurentSeries Kt where
  toFun p := p.sum fun j f => smono hq Kq j f
  map_zero' := Polynomial.sum_zero_index _
  map_add' p r := Polynomial.sum_add_index _ _ _ (fun j => smono_zero j)
    (fun j a b => smono_add j a b)

theorem σP_monomial (n : ℕ) (f : Kt) : σP hq Kq (monomial n f) = smono hq Kq n f :=
  Polynomial.sum_monomial_index _ _ (smono_zero n)

/-- The symbol `σ : ℂ(t)[∂] → 𝓜_0`. -/
def σ (hq : 0 < q) (Kq : ℤ) (L : Rt) : LaurentSeries Kt := σP hq Kq (coeffs L)

theorem σ_add (L M : Rt) : σ hq Kq (L + M) = σ hq Kq L + σ hq Kq M := by
  simp only [σ, coeffs, map_add]

theorem σ_sub (L M : Rt) : σ hq Kq (L - M) = σ hq Kq L - σ hq Kq M := by
  simp only [σ, coeffs, map_sub]

theorem σ_nsmul (n : ℕ) (L : Rt) : σ hq Kq (n • L) = n • σ hq Kq L := by
  simp only [σ, coeffs, map_nsmul]

theorem σ_one : σ hq Kq 1 = 1 := by
  have h1 : coeffs (1 : Rt) = monomial 0 1 := by
    rw [← normalForm_one oreD, coeffs_normalForm']; simp
  rw [σ, h1, σP_monomial, smono, map_one, one_mul, pow_zero, Nat.cast_zero, mul_zero, neg_zero]
  rfl

theorem σ_mono_star (j k : ℕ) (f g : Kt) :
    (CK).star 0 0 (smono hq Kq j f) (smono hq Kq k g) =
      σP hq Kq (monoProd j k f g) := by
  rw [Model.Ctx.star_eq_sum (CK) (j + 1)]
  · simp only [monoProd, map_sum, map_nsmul, σP_monomial]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Model.Ctx.term, Dξ_pow_smono, Dt_pow_smono, smul_mul_ls, smono_mul, smul_smul,
      Nat.descFactorial_eq_factorial_mul_choose]
    have hn : ((n.factorial : ℂ))⁻¹ * ((n.factorial * j.choose n : ℕ) : ℂ) = (j.choose n : ℂ) := by
      have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      push_cast; field_simp
    rw [hn, Nat.cast_smul_eq_nsmul]
    rfl
  · intro n hn
    rw [Model.Ctx.term, Dξ_pow_smono, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

/-- **Multiplicativity**: `σ(L M) = σ L ⋆ σ M` (normal-order product formula). -/
theorem σ_mul (L M : Rt) : σ hq Kq (L * M) = (CK).star 0 0 (σ hq Kq L) (σ hq Kq M) := by
  rw [σ, coeffs_mul, map_sum]
  simp only [map_sum]
  rw [σ, σ, σP, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.sum, Polynomial.sum,
    Model.Ctx.star_sum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Model.Ctx.star_sum_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [σ_mono_star]
  rfl

end DC1.Aprime
