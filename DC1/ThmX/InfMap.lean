import DC1.HalfInt.FourierLow

/-!
# Transport from `x = ∞` to `t = 0`

`invK : ℂ(t) → ℂ(t)`, `f(t) ↦ f(1/t)`, and `ιInf : ℂ(x)[∂_x] → ℂ(t)[∂_t]`, `x ↦ 1/t`,
`∂_x ↦ -t² ∂_t` (so `t` plays the role of `y = 1/x`). The expansion of `invK f` at `0` is the
expansion `Ψ f` of `f` at `∞` (`Φ_invK`), `ιInf` intertwines the actions on `ℂ(t)`
(`act_ιInf`), and the lowest `y`-shift of `L` at `∞` is the lowest shift of `ιInf L` at `0`, with
`shiftPoly (ιInf L) s = (shiftPolyInf L s).comp (-X)` (`hasLowestShift_ιInf`; `Θ = -θ_x`).
-/

noncomputable section

namespace DC1.ThmX

open DC1 DC1.HalfInt AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization
  Polynomial
open scoped nonZeroDivisors RatFunc

/-- `t ∈ ℂ(t)`. -/
abbrev tK : Kt := algebraMap ℂ[X] Kt X

theorem tK_ne_zero : tK ≠ 0 := Found.algebraMap_ne_zero X_ne_zero

/-- `p ↦ p(1/t)`. -/
def φ0 : ℂ[X] →+* Kt := eval₂RingHom (algebraMap ℂ Kt) tK⁻¹

theorem Φ_tK_inv : Found.Φ tK⁻¹ = yinv := by
  rw [map_inv₀, Found.Φ_poly, ← monomial_one_one_eq_X, Found.Φ_monomial, yinv]
  have : HahnSeries.single (1 : ℤ) (1 : ℂ) * HahnSeries.single (-1 : ℤ) 1 = 1 := by
    rw [HahnSeries.single_mul_single]; simp
  rw [Nat.cast_one]
  exact (eq_inv_of_mul_eq_one_right this).symm

theorem Φ_algebraMap (c : ℂ) : Found.Φ (algebraMap ℂ Kt c) = HahnSeries.C c := by
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Found.Φ_poly, Polynomial.algebraMap_eq, ← monomial_zero_left,
    Found.Φ_monomial, Nat.cast_zero]
  rfl

theorem Φ_φ0 : Found.Φ.comp φ0 = φinf := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, φ0, φinf, coe_eval₂RingHom, eval₂_C, Φ_algebraMap]
  · simp only [RingHom.comp_apply, φ0, φinf, coe_eval₂RingHom, eval₂_X, Φ_tK_inv]

theorem φ0_injective : Function.Injective φ0 := by
  intro p q h
  apply φinf_injective
  rw [← Φ_φ0, RingHom.comp_apply, RingHom.comp_apply, h]

/-- `f(t) ↦ f(1/t)`. -/
def invK : Kt →+* Kt := IsFractionRing.lift φ0_injective

theorem invK_poly (p : ℂ[X]) : invK (algebraMap ℂ[X] Kt p) = φ0 p :=
  IsFractionRing.lift_algebraMap _ _

/-- The expansion of `f(1/t)` at `0` is the expansion of `f` at `∞`. -/
theorem Φ_invK : Found.Φ.comp invK = Ψ := by
  apply IsLocalization.ringHom_ext ℂ[X]⁰
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply, invK_poly, Ψ_poly]
  exact RingHom.congr_fun Φ_φ0 p

theorem Φ_invK_apply (f : Kt) : Found.Φ (invK f) = Ψ f :=
  congrArg (fun F : Kt →+* LaurentSeries ℂ => F f) Φ_invK

/-! ## `d/dt (f(1/t)) = -t⁻² f'(1/t)` -/

theorem dKt_tK : dKt tK = 1 := by
  have := Found.oreD_algebraMap_poly X
  rw [derivative_X, map_one] at this
  exact this

theorem dKt_tK_inv : dKt tK⁻¹ = -(tK ^ 2)⁻¹ := by
  have h := congrArg dKt (mul_inv_cancel₀ tK_ne_zero)
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, dKt_tK, smul_eq_mul, smul_eq_mul,
    mul_one] at h
  apply mul_left_cancel₀ tK_ne_zero
  rw [show tK * -(tK ^ 2)⁻¹ = -tK⁻¹ by field_simp [tK_ne_zero]]
  linear_combination h

theorem dKt_φ0 (p : ℂ[X]) : dKt (φ0 p) = -(tK ^ 2)⁻¹ * φ0 (derivative p) := by
  have hmul : ∀ p q : ℂ[X], dKt (φ0 p) = -(tK ^ 2)⁻¹ * φ0 (derivative p) →
      dKt (φ0 q) = -(tK ^ 2)⁻¹ * φ0 (derivative q) →
      dKt (φ0 (p * q)) = -(tK ^ 2)⁻¹ * φ0 (derivative (p * q)) := by
    intro p q hp hq
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hq, derivative_mul, map_add,
      map_mul, map_mul]
    ring
  have hX : dKt (φ0 X) = -(tK ^ 2)⁻¹ * φ0 (derivative X) := by
    rw [derivative_X, map_one, mul_one]
    simp only [φ0, coe_eval₂RingHom, eval₂_X]
    exact dKt_tK_inv
  induction p using Polynomial.induction_on with
  | C c =>
    simp only [φ0, coe_eval₂RingHom, eval₂_C, derivative_C, map_zero, mul_zero]
    exact dKt.map_algebraMap c
  | add p q hp hq => rw [map_add, map_add, hp, hq, derivative_add, map_add]; ring
  | monomial n c hp =>
    rw [pow_succ, ← mul_assoc]
    exact hmul _ _ hp hX

theorem dKt_invK (f : Kt) : dKt (invK f) = -(tK ^ 2)⁻¹ * invK (dKt f) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb' := Found.algebraMap_ne_zero hb0
  set f := algebraMap ℂ[X] Kt a / algebraMap ℂ[X] Kt b
  have hfb : algebraMap ℂ[X] Kt b * f = algebraMap ℂ[X] Kt a := mul_div_cancel₀ _ hb'
  have h1 := congrArg (fun z => dKt (invK z)) hfb
  simp only [map_mul, invK_poly, Derivation.leibniz, smul_eq_mul, dKt_φ0] at h1
  have h2 := congrArg (fun z => invK (dKt z)) hfb
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, invK_poly] at h2
  rw [show dKt (algebraMap ℂ[X] Kt b) = algebraMap ℂ[X] Kt (derivative b) from
      Found.oreD_algebraMap_poly b,
    show dKt (algebraMap ℂ[X] Kt a) = algebraMap ℂ[X] Kt (derivative a) from
      Found.oreD_algebraMap_poly a, invK_poly, invK_poly] at h2
  have hB : φ0 b ≠ 0 := by
    rw [← invK_poly]; exact (map_ne_zero_iff _ invK.injective).mpr hb'
  apply mul_left_cancel₀ hB
  linear_combination h1 + (tK ^ 2)⁻¹ * h2

/-! ## The ring map `ιInf` -/

/-- `-t² ∂_t`, the image of `∂_x`. -/
def dInf : Rt := -(normalCoefficient oreD (tK ^ 2) * dR)

theorem dInf_relation (c : Kt) :
    dInf * (normalCoefficient oreD).comp invK c =
      (normalCoefficient oreD).comp invK c * dInf +
        (normalCoefficient oreD).comp invK (oreD c) := by
  simp only [RingHom.comp_apply, dInf, dR]
  have hrel := normalVariable_mul_coefficient oreD (invK c)
  have hd : oreD (invK c) = -(tK ^ 2)⁻¹ * invK (oreD c) := dKt_invK c
  have hcomm : normalCoefficient oreD (tK ^ 2) * normalCoefficient oreD (invK c) =
      normalCoefficient oreD (invK c) * normalCoefficient oreD (tK ^ 2) := by
    rw [← map_mul, ← map_mul, mul_comm]
  have key : normalCoefficient oreD (tK ^ 2) * normalCoefficient oreD (oreD (invK c)) =
      -normalCoefficient oreD (invK (oreD c)) := by
    rw [hd, ← map_mul, ← mul_assoc, mul_neg, mul_inv_cancel₀ (pow_ne_zero 2 tK_ne_zero), neg_mul,
      one_mul, map_neg]
  rw [neg_mul, mul_assoc, hrel, mul_add, ← mul_assoc, hcomm, key]
  noncomm_ring

/-- `x ↦ 1/t`, `∂_x ↦ -t² ∂_t`. -/
def ιInf : Rt →+* Rt := oreLift oreD ⟨(normalCoefficient oreD).comp invK, dInf, dInf_relation⟩

theorem ιInf_coeff (c : Kt) : ιInf (normalCoefficient oreD c) = normalCoefficient oreD (invK c) :=
  oreLift_coefficient _ _ _

theorem ιInf_dR : ιInf dR = dInf := oreLift_variable _ _

theorem act_coeff' (c g : Kt) : act (normalCoefficient oreD c) g = c * g := by
  simp [act, mulOp]

theorem act_dR' (g : Kt) : act dR g = dKt g := by
  simp [act, dR]

/-- `ιInf` intertwines the actions on `ℂ(t)` through `invK`. -/
theorem act_ιInf (L : Rt) (g : Kt) : act (ιInf L) (invK g) = invK (act L g) := by
  let P : Rt → Prop := fun L => ∀ g, act (ιInf L) (invK g) = invK (act L g)
  have hmul : ∀ L M, P L → P M → P (L * M) := fun L M hL hM g => by
    rw [map_mul ιInf, map_mul act, map_mul act, Module.End.mul_apply, Module.End.mul_apply, hM g, hL]
  have hc : ∀ c, P (normalCoefficient oreD c) := fun c g => by
    rw [ιInf_coeff, act_coeff', act_coeff', map_mul]
  have hd : P dR := fun g => by
    rw [ιInf_dR, act_dR', dInf, map_neg, map_mul, LinearMap.neg_apply, Module.End.mul_apply,
      act_dR', act_coeff', dKt_invK, ← mul_assoc, mul_neg,
      mul_inv_cancel₀ (pow_ne_zero 2 tK_ne_zero), neg_mul, one_mul, neg_neg]
  have hpow : ∀ n : ℕ, P (dR ^ n) := by
    intro n
    induction n with
    | zero => intro g; simp
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hd
  refine Found.Rt_induction (P := P) (fun L M hL hM g => ?_) (fun n c => hmul _ _ (hc c) (hpow n))
    L g
  rw [map_add ιInf, map_add act, map_add act, LinearMap.add_apply, LinearMap.add_apply, hL g, hM g,
    map_add]

/-! ## Lowest shifts -/

theorem invK_X_pow (m : ℕ) : Found.Φ (invK (algebraMap ℂ[X] Kt (X ^ m))) =
    HahnSeries.single (-(m : ℤ)) 1 := by
  rw [Φ_invK_apply, Ψ_X_pow]

theorem hasLowestShift_ιInf {L : Rt} {s : ℤ} (h : HasLowestShiftInf L s) :
    HasLowestShift (ιInf L) s ∧ shiftPoly (ιInf L) s = (shiftPolyInf L s).comp (-X) := by
  set φ := shiftPolyInf L s
  have hφ : φ ≠ 0 := h.1
  set M := ιInf L
  -- test functions `x^m`, i.e. `t^{-m}`
  have key : ∀ m : ℕ, (∀ n < -(m : ℤ) + s, coeff0 (act M (invK (algebraMap ℂ[X] Kt (X ^ m)))) n
      = 0) ∧ coeff0 (act M (invK (algebraMap ℂ[X] Kt (X ^ m)))) (-(m : ℤ) + s) = φ.eval (m : ℂ) := by
    intro m
    have hg : ∀ n < -(m : ℤ), (Ψ (algebraMap ℂ[X] Kt (X ^ m))).coeff n = 0 := fun n hn => by
      rw [Ψ_X_pow, HahnSeries.coeff_single, if_neg (by omega)]
    have A := act_low_inf h hg
    rw [Ψ_X_pow, HahnSeries.coeff_single, if_pos rfl, mul_one] at A
    simp only [Int.cast_neg, Int.cast_natCast, neg_neg] at A
    refine ⟨fun n hn => ?_, ?_⟩
    · rw [act_ιInf, Found.coeff0_eq, Φ_invK_apply]; exact A.1 n hn
    · rw [act_ιInf, Found.coeff0_eq, Φ_invK_apply]; exact A.2
  have hM : M ≠ 0 := by
    obtain ⟨m, hm⟩ := Found.exists_nat_eval_ne_zero hφ
    intro h0
    apply hm
    rw [← (key m).2, h0, map_zero, LinearMap.zero_apply, Found.coeff0_zero]
  have hs := Found.lowShift_spec hM
  set s' := lowShift M
  set f := shiftPoly M s'
  have B : ∀ m : ℕ, (∀ n < -(m : ℤ) + s', coeff0 (act M (invK (algebraMap ℂ[X] Kt (X ^ m)))) n
      = 0) ∧ coeff0 (act M (invK (algebraMap ℂ[X] Kt (X ^ m)))) (-(m : ℤ) + s') =
        f.eval (-(m : ℂ)) := by
    intro m
    have hg : ∀ n < -(m : ℤ), coeff0 (invK (algebraMap ℂ[X] Kt (X ^ m))) n = 0 := fun n hn => by
      rw [Found.coeff0_eq, invK_X_pow, HahnSeries.coeff_single, if_neg (by omega)]
    have := Found.act_low hs hg
    rw [show coeff0 (invK (algebraMap ℂ[X] Kt (X ^ m))) (-(m : ℤ)) = 1 by
      rw [Found.coeff0_eq, invK_X_pow, HahnSeries.coeff_single, if_pos rfl], mul_one] at this
    simp only [Int.cast_neg, Int.cast_natCast] at this
    exact this
  have hp : f.comp (-X) * φ ≠ 0 := mul_ne_zero (by
    intro h0
    apply hs.1
    have := congrArg (fun q => q.comp (-X)) h0
    simpa [comp_assoc] using this) hφ
  obtain ⟨m, hm⟩ := Found.exists_nat_eval_ne_zero hp
  simp only [eval_mul, eval_comp, eval_neg, eval_X] at hm
  have hm1 : f.eval (-(m : ℂ)) ≠ 0 := fun h0 => hm (by rw [h0, zero_mul])
  have hm2 : φ.eval (m : ℂ) ≠ 0 := fun h0 => hm (by rw [h0, mul_zero])
  have hss : s' = s := by
    rcases lt_trichotomy s' s with hl | he | hl
    · exfalso
      have := (key m).1 (-(m : ℤ) + s') (by omega)
      rw [(B m).2] at this
      exact hm1 this
    · exact he
    · exfalso
      have := (B m).1 (-(m : ℤ) + s) (by omega)
      rw [(key m).2] at this
      exact hm2 this
  have hfeq : f = φ.comp (-X) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => -(m : ℂ))
    · intro m₁ m₂ h12; simpa using h12
    · intro m'
      show f.eval (-(m' : ℂ)) = (φ.comp (-X)).eval (-(m' : ℂ))
      rw [eval_comp, eval_neg, eval_X, neg_neg, ← (B m').2, ← (key m').2, hss]
  rw [← hss]
  exact ⟨hs, hfeq⟩

/-! ## (H`η`) is invariant under `X ↦ -X` -/

theorem heta_of_comp_neg {φ : ℂ[X]} (hφ : φ ≠ 0) {e : ℕ} (h : Heta (φ.comp (-X)) e) :
    Heta φ e := by
  have hc : φ.comp (-X) ≠ 0 := by
    intro h0
    apply hφ
    have := congrArg (fun q => q.comp (-X)) h0
    simpa [comp_assoc] using this
  intro r₁ hr₁ r₂ hr₂ k hk
  have m₁ : -r₁ ∈ (φ.comp (-X)).roots := by
    rw [mem_roots hc, IsRoot, eval_comp, eval_neg, eval_X, neg_neg]
    exact (mem_roots hφ).1 hr₁
  have m₂ : -r₂ ∈ (φ.comp (-X)).roots := by
    rw [mem_roots hc, IsRoot, eval_comp, eval_neg, eval_X, neg_neg]
    exact (mem_roots hφ).1 hr₂
  have := h _ m₁ _ m₂ (-k) (by push_cast; rw [← hk]; ring)
  exact (Int.dvd_neg).1 this

end DC1.ThmX
