import DC1.H1.Lfield
import DC1.Indicial.Eval
import DC1.Indicial.Model

/-!
# The shift series at `t = 0` inside `𝒮 = ℂ(θ)((t))`

We reuse the skew field `SX = HahnSeries ℤ ℂ(θ)` of `DC1.H1Skew` (built for `x = ∞`), read on the
`t`-side: the coefficient `c(θ)` at shift `k` stands for `t^k c(-θ_t)` (the `θ` of `SX` is `-θ_t`).
Then `θ_x x^{-j} = x^{-j}(θ_x - j)` becomes `θ_t t^j = t^j (θ_t + j)`.

* `ι0 : Rt →+* SX`: `c ↦` Laurent expansion at `0`, `∂_t ↦ t⁻¹ θ_t = mono (-1) (-θ)`.
* `cf_ι0`: `cf (ι0 L) k = (shiftPoly L k)(-θ)`; `ord_ι0`: `ord (ι0 L) = lowShift L`.
* `ι0D : 𝒟 →+* SX`, `ord (ι0D x) = ν0D x`.
-/

noncomputable section

namespace DC1.Indicial

open DC1 Polynomial AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization

/-- `∂_t = t⁻¹ θ_t`. -/
def d0 : H1Skew.SX := H1Skew.mono (-1) (-H1Skew.θK)

theorem lser_der_coeff (c : Kt) (m : ℤ) :
    (lser (oreD c)).coeff m = ((m : ℂ) + 1) * (lser c).coeff (m + 1) := by
  have h := congrArg (fun a : LS => a.coeff (m + 1)) (eul_lser c)
  simp only [eul_coeff] at h
  rw [tser, HahnSeries.coeff_single_mul_add, one_mul] at h
  rw [show oreD c = dKt c from rfl, ← h]
  push_cast; ring

theorem d0_relation (c : Kt) :
    d0 * H1Skew.ofLS (lser c) = H1Skew.ofLS (lser c) * d0 + H1Skew.ofLS (lser (oreD c)) := by
  ext m
  rw [H1Skew.cf_add, d0, H1Skew.cf_mono_mul, H1Skew.cf_mul_mono]
  simp only [H1Skew.cf_ofLS]
  rw [H1Skew.τ_algebraMap, map_neg, H1Skew.τ_X,
    show oreD.toFun c = oreD c from rfl, lser_der_coeff, show m - -1 = m + 1 by ring]
  simp only [map_mul, map_add, map_one, map_intCast]
  push_cast
  ring

/-- `ℂ(t)[∂] → 𝒮` at `t = 0`. -/
def ι0 : Rt →+* H1Skew.SX := oreLift oreD ⟨H1Skew.ofLS.comp lser, d0, d0_relation⟩

theorem ι0_coeff (c : Kt) : ι0 (normalCoefficient oreD c) = H1Skew.ofLS (lser c) :=
  oreLift_coefficient _ _ _

theorem ι0_var : ι0 (normalVariable oreD) = d0 := oreLift_variable _ _

theorem ι0_eq_sum (L : Rt) :
    ι0 L = ∑ j ∈ (coeffs L).support, H1Skew.ofLS (lser ((coeffs L).coeff j)) * d0 ^ j := by
  show OreDivision.OreAmbient.eval oreD
    (⟨H1Skew.ofLS.comp lser, d0, d0_relation⟩ : OreDivision.OreAmbient Kt H1Skew.SX oreD)
      (coeffs L) = _
  rw [OreDivision.OreAmbient.eval, Polynomial.sum_def]
  rfl

/-- The falling factorial read at `-θ`. -/
abbrev descN (j : ℕ) : ℂ[X] := (descPochhammer ℂ j).comp (-X)

theorem d0_pow (j : ℕ) : d0 ^ j = H1Skew.mono (-(j : ℤ)) (algebraMap ℂ[X] Kt (descN j)) := by
  induction j with
  | zero => simp [descN, H1Skew.mono_zero_one]
  | succ j ih =>
    rw [pow_succ, ih, d0, H1Skew.mono_mul_mono, τ_poly, H1Skew.θK, ← map_neg, ← map_mul]
    congr 2
    · push_cast; ring
    · rw [descN, descN, descPochhammer_succ_left, mul_comp, X_comp, comp_assoc, comp_assoc]
      simp only [sub_comp, X_comp, neg_comp, one_comp]
      ring_nf
      simp only [C_neg, C_1]
      ring_nf

theorem cf_ι0 (L : Rt) (k : ℤ) :
    H1Skew.cf (ι0 L) k = algebraMap ℂ[X] Kt ((shiftPoly L k).comp (-X)) := by
  rw [ι0_eq_sum, H1Skew.cf_sum, shiftPoly, sum_comp, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [d0_pow, H1Skew.cf_mul_mono, H1Skew.cf_ofLS, H1Skew.τ_algebraMap, mul_comp, C_comp,
    map_mul, algebraMap_C_K, lser_coeff, show k - -(j : ℤ) = k + j by ring]

theorem comp_negX_ne_zero {p : ℂ[X]} (hp : p ≠ 0) : p.comp (-X) ≠ 0 := by
  intro h
  rw [comp_eq_zero_iff] at h
  rcases h with h | ⟨_, h⟩
  · exact hp h
  · have := congrArg (fun q => q.coeff 1) h
    simp at this

theorem ord_ι0 {L : Rt} (hL : L ≠ 0) : H1Skew.ord (ι0 L) = lowShift L := by
  have h := Found.lowShift_spec hL
  refine H1Skew.ord_of_low (fun i hi => ?_) ?_
  · rw [cf_ι0, h.2 i hi, zero_comp, map_zero]
  · rw [cf_ι0]
    intro h0
    exact comp_negX_ne_zero h.1 (algebraMap_inj_K (by rw [h0, map_zero]))

theorem ι0_ne_zero {L : Rt} (hL : L ≠ 0) : ι0 L ≠ 0 := by
  intro h
  have h1 := Found.lowShift_spec hL
  have := congrArg (fun f => H1Skew.cf f (lowShift L)) h
  simp only [cf_ι0, H1Skew.cf_zero] at this
  exact comp_negX_ne_zero h1.1 (algebraMap_inj_K (by rw [this, map_zero]))

theorem ι0_injective : Function.Injective ι0 := by
  rw [injective_iff_map_eq_zero]
  intro L hL
  by_contra h
  exact ι0_ne_zero h hL

/-! ## `𝒟 → 𝒮` -/

open scoped nonZeroDivisors

/-- `A → 𝒮`. -/
def ιA0 : A →+* H1Skew.SX := ι0.comp Found.jA

theorem ιA0_injective : Function.Injective ιA0 := by
  intro a b h
  apply ιA_injective'
  rw [← Found.ιR_jA, ← Found.ιR_jA]
  congr 1
  exact ι0_injective h

theorem ιA0_ne_zero (s : A⁰) : ιA0 s ≠ 0 := by
  intro h
  exact nonZeroDivisors.ne_zero s.2 (ιA0_injective (by rw [h, map_zero]))

/-- `𝒟 = Frac A → 𝒮` at `t = 0`. -/
def ι0D : 𝒟 →+* H1Skew.SX :=
  OreLocalization.universalHom ιA0
    { toFun := fun s => Units.mk0 (ιA0 s) (ιA0_ne_zero s)
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
    (fun _ => rfl)

theorem ι0D_ιA (a : A) : ι0D (ιA a) = ιA0 a :=
  OreLocalization.universalHom_commutes _ _ _

theorem ι0D_ιR (L : Rt) : ι0D (ιR L) = ι0 L := by
  have hK : (ι0D.comp ratToD) = H1Skew.ofLS.comp lser := by
    apply IsLocalization.ringHom_ext ℂ[X]⁰
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply]
      rw [DefsAux.ratToD_algebraMap, polyToD, RingHom.comp_apply]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [ι0D_ιA, ιA0, RingHom.comp_apply, ← aeval_C (R := ℂ) tA c, Found.jA_aeval, ι0_coeff]
    · simp only [RingHom.comp_apply]
      rw [DefsAux.ratToD_algebraMap, polyToD, RingHom.comp_apply]
      rw [ι0D_ιA, ιA0, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Found.jA_aeval, ι0_coeff]
  have := oreLift_unique oreD ⟨H1Skew.ofLS.comp lser, d0, d0_relation⟩ (ι0D.comp ιR)
    (fun c => by
      rw [RingHom.comp_apply, Found.ιR_coeff]
      exact congrArg (fun f : Kt →+* H1Skew.SX => f c) hK)
    (by
      rw [RingHom.comp_apply, show normalVariable oreD = dR from rfl, ιR_dR, ι0D_ιA, ιA0,
        RingHom.comp_apply, Found.jA_dA]
      exact ι0_var)
  exact congrArg (fun f : Rt →+* H1Skew.SX => f L) this

theorem ord_ι0D {x : 𝒟} (hx : x ≠ 0) : H1Skew.ord (ι0D x) = ν0D x := by
  obtain ⟨L, M, hM, rfl⟩ := exists_rep x
  have hL : L ≠ 0 := by
    rintro rfl; rw [map_zero, mul_zero] at hx; exact hx rfl
  rw [ν0D, Found.extendD_eq _ lowShift_mul ⟨hM, rfl⟩ hL, map_mul, map_inv₀, ι0D_ιR, ι0D_ιR,
    H1Skew.ord_mul (inv_ne_zero (ι0_ne_zero hM)) (ι0_ne_zero hL), ord_ι0 hL, ← ord_ι0 hM]
  have := H1Skew.ord_mul (inv_ne_zero (ι0_ne_zero hM)) (ι0_ne_zero hM)
  rw [inv_mul_cancel₀ (ι0_ne_zero hM), H1Skew.ord_one] at this
  omega

theorem ofLS_C' (c : ℂ) : H1Skew.ofLS (HahnSeries.C c) = H1Skew.scal c := by
  ext k
  rw [H1Skew.cf_ofLS, H1Skew.scal, H1Skew.cf_mono, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem ι0D_algebraMap (c : ℂ) : ι0D (algebraMap ℂ 𝒟 c) = H1Skew.scal c := by
  rw [show algebraMap ℂ 𝒟 c = ιA (algebraMap ℂ A c) from rfl, ι0D_ιA, ιA0, RingHom.comp_apply,
    Found.jA_algebraMap, ι0_coeff, algebraMap_C_K, lser_C]
  exact ofLS_C' c

/-- `-θ_t = -t∂` in `𝒟`: its image is the `θ` of `𝒮`. -/
def θD0 : 𝒟 := -ιR (tR * dR)

theorem ι0D_θD0 : ι0D θD0 = H1Skew.θX := by
  rw [θD0, map_neg, ι0D_ιR, map_mul, tR, ι0_coeff, show dR = normalVariable oreD from rfl, ι0_var,
    lser_X]
  have : H1Skew.ofLS tser = H1Skew.mono 1 1 := by
    ext k
    rw [H1Skew.cf_ofLS, H1Skew.cf_mono, tser, HahnSeries.coeff_single]
    split_ifs <;> simp
  rw [this, d0, H1Skew.mono_mul_mono, H1Skew.θX]
  simp only [map_one, one_mul, show (1 : ℤ) + -1 = 0 by ring]
  ext k
  simp only [H1Skew.cf_neg, H1Skew.cf_mono]
  split_ifs <;> simp [H1Skew.θK]

end DC1.Indicial
