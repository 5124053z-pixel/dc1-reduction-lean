import DC1.Found.API

/-!
# Formal models at `t = 0` for §5 (`sec:indicial`)

One generic model: `V` a `ℂ`-module with an endomorphism `N`; `TV V = HahnModule ℤ ℂ V` is the
space of Laurent series `Σ_n u_n t^{(n)}` with `u_n ∈ V` (`n` = *position*), a module over
`ℂ((t))`. `θ` acts at position `n` by `N + n`, `f ∈ ℂ(t)` by its Laurent expansion at `0`,
`∂ = t⁻¹ θ`. This gives `act N : ℂ(t)[∂] →+* End_ℂ (TV V)`.

* `V = ℂ`, `N = β`: `T_β = t^β ℂ((t))`;
* `V = 𝕜` (commutative `ℂ`-algebra), `N = β'·`: e.g. `𝕜 = ℂ[ε]/ε²`, `β' = β + ε`: `T_{β,2}`;
* `V = ℂ[L]`, `N = β + d/dL`: `t^β ℂ((t))[log t]`.
-/

noncomputable section

namespace DC1.Indicial

open DC1 AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open scoped nonZeroDivisors

/-- Laurent series over `ℂ`. -/
abbrev LS : Type := LaurentSeries ℂ

/-- The Laurent expansion at `t = 0`. -/
def lser : Kt →+* LS where
  toFun f := ((toRat f : RatFunc ℂ) : LaurentSeries ℂ)
  map_one' := by simp
  map_mul' a b := by simp
  map_zero' := by simp
  map_add' a b := by simp

theorem lser_coeff (f : Kt) (n : ℤ) : (lser f).coeff n = coeff0 f n := rfl

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Laurent series with coefficients in `V`. -/
abbrev TV (V : Type*) [AddCommGroup V] [Module ℂ V] : Type _ := HahnModule ℤ ℂ V

/-- The coefficient at position `n`. -/
def cf (u : TV V) (n : ℤ) : V := ((HahnModule.of ℂ).symm u).coeff n

@[ext] theorem TV.ext {u v : TV V} (h : ∀ n, cf u n = cf v n) : u = v :=
  HahnModule.ext _ _ (funext h)

@[simp] theorem cf_add (u v : TV V) (n : ℤ) : cf (u + v) n = cf u n + cf v n := rfl
@[simp] theorem cf_sub (u v : TV V) (n : ℤ) : cf (u - v) n = cf u n - cf v n := rfl
@[simp] theorem cf_neg (u : TV V) (n : ℤ) : cf (-u) n = - cf u n := rfl
@[simp] theorem cf_zero (n : ℤ) : cf (0 : TV V) n = 0 := rfl
@[simp] theorem cf_smul (c : ℂ) (u : TV V) (n : ℤ) : cf (c • u) n = c • cf u n := rfl

/-- Build an element of `TV V` from coefficients with support bounded below. -/
def mkT (g : ℤ → V) (hg : BddBelow (Function.support g)) : TV V :=
  HahnModule.of ℂ (HahnSeries.ofSuppBddBelow g hg)

@[simp] theorem cf_mkT (g : ℤ → V) (hg : BddBelow (Function.support g)) (n : ℤ) :
    cf (mkT g hg) n = g n := rfl

theorem bddBelow_support (u : TV V) : BddBelow (Function.support (cf u)) := by
  by_cases h : u = 0
  · subst h; exact ⟨0, fun n hn => absurd (rfl : cf (0 : TV V) n = 0) hn⟩
  · refine ⟨((HahnModule.of ℂ).symm u).order, fun n hn => ?_⟩
    exact HahnSeries.order_le_of_coeff_ne_zero hn

/-- Multiplication by a Laurent series. -/
def mulT : LS →+* Module.End ℂ (TV V) where
  toFun a :=
    { toFun := fun u => a • u
      map_add' := fun u v => smul_add a u v
      map_smul' := fun c u => (smul_comm c a u).symm }
  map_one' := LinearMap.ext fun u => one_smul _ u
  map_mul' a b := LinearMap.ext fun u => mul_smul a b u
  map_zero' := LinearMap.ext fun _ => HahnModule.zero_smul'
  map_add' a b := LinearMap.ext fun u => add_smul a b u

theorem mulT_apply (a : LS) (u : TV V) : mulT a u = a • u := by
  unfold mulT; rfl

/-- `θ` with `N` at position `0`: multiplies the coefficient at position `n` by `N + n`. -/
def thetaT (N : Module.End ℂ V) : Module.End ℂ (TV V) where
  toFun u := HahnModule.of ℂ
    { coeff := fun n => N (cf u n) + (n : ℂ) • cf u n
      isPWO_support' := ((HahnModule.of ℂ).symm u).isPWO_support.mono (fun n hn => by
        simp only [Function.mem_support, ne_eq] at hn ⊢
        intro h0
        apply hn
        change cf u n = 0 at h0
        rw [h0, map_zero, smul_zero, add_zero]) }
  map_add' u v := by
    ext n
    change N (cf (u + v) n) + (n : ℂ) • cf (u + v) n =
      (N (cf u n) + (n : ℂ) • cf u n) + (N (cf v n) + (n : ℂ) • cf v n)
    rw [cf_add, map_add, smul_add]; abel
  map_smul' c u := by
    ext n
    change N (cf (c • u) n) + (n : ℂ) • cf (c • u) n = c • (N (cf u n) + (n : ℂ) • cf u n)
    rw [cf_smul, map_smul, smul_add, smul_comm (n : ℂ) c]

@[simp] theorem cf_thetaT (N : Module.End ℂ V) (u : TV V) (n : ℤ) :
    cf (thetaT N u) n = N (cf u n) + (n : ℂ) • cf u n := rfl

/-- The Euler derivation `θ₀ = t d/dt` on Laurent series. -/
def eul (a : LS) : LS :=
  { coeff := fun n => (n : ℂ) * a.coeff n
    isPWO_support' := a.isPWO_support.mono (fun n hn => by
      simp only [Function.mem_support, ne_eq] at hn ⊢
      exact right_ne_zero_of_mul hn) }

@[simp] theorem eul_coeff (a : LS) (n : ℤ) : (eul a).coeff n = (n : ℂ) * a.coeff n := rfl

/-- `t⁻¹`. -/
def tinv : LS := HahnSeries.single (-1 : ℤ) (1 : ℂ)

/-- `t`. -/
def tser : LS := HahnSeries.single (1 : ℤ) (1 : ℂ)


/-- Leibniz rule `θ (a u) = θ₀(a) u + a θ u`. -/
theorem thetaT_smul (N : Module.End ℂ V) (a : LS) (u : TV V) :
    thetaT N (a • u) = eul a • u + a • thetaT N u := by
  ext p
  have hsa : (eul a).support ⊆ a.support := fun n hn => by
    simp only [HahnSeries.mem_support, eul_coeff, ne_eq] at hn ⊢
    exact right_ne_zero_of_mul hn
  have hsu : ((HahnModule.of ℂ).symm (thetaT N u)).support ⊆
      ((HahnModule.of ℂ).symm u).support := fun n hn => by
    simp only [HahnSeries.mem_support, ne_eq] at hn ⊢
    intro h0; apply hn
    change N (cf u n) + (n : ℂ) • cf u n = 0
    change cf u n = 0 at h0
    rw [h0, map_zero, smul_zero, add_zero]
  rw [cf_thetaT, cf_add]
  unfold cf
  rw [HahnModule.coeff_smul_left a.isPWO_support hsa,
    HahnModule.coeff_smul_right ((HahnModule.of ℂ).symm u).isPWO_support hsu,
    HahnModule.coeff_smul, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_vaddAntidiagonal] at hij
  obtain ⟨-, -, hij⟩ := hij
  change i + j = p at hij
  subst hij
  change N (a.coeff i • cf u j) + ((i + j : ℤ) : ℂ) • (a.coeff i • cf u j) =
    ((i : ℂ) * a.coeff i) • cf u j + a.coeff i • (N (cf u j) + (j : ℂ) • cf u j)
  rw [map_smul, smul_add, Int.cast_add, add_smul, smul_smul, smul_smul, smul_smul,
    mul_comm (j : ℂ)]
  abel


theorem eul_add (a b : LS) : eul (a + b) = eul a + eul b := by
  ext n; simp [mul_add]

theorem eul_mul (a b : LS) : eul (a * b) = eul a * b + a * eul b := by
  ext p
  have hsa : (eul a).support ⊆ a.support := fun n hn => by
    simp only [HahnSeries.mem_support, eul_coeff, ne_eq] at hn ⊢
    exact right_ne_zero_of_mul hn
  have hsb : (eul b).support ⊆ b.support := fun n hn => by
    simp only [HahnSeries.mem_support, eul_coeff, ne_eq] at hn ⊢
    exact right_ne_zero_of_mul hn
  rw [HahnSeries.coeff_add, HahnSeries.coeff_mul_left' a.isPWO_support hsa,
    HahnSeries.coeff_mul_right' b.isPWO_support hsb, eul_coeff, HahnSeries.coeff_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  obtain ⟨-, -, hij⟩ := hij
  subst hij
  simp only [eul_coeff, Int.cast_add]
  ring

theorem eul_C (c : ℂ) : eul (HahnSeries.C c) = 0 := by
  ext n
  simp only [eul_coeff, HahnSeries.coeff_zero, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs with h <;> simp [h]

theorem eul_tser : eul tser = tser := by
  ext n
  simp only [eul_coeff, tser, HahnSeries.coeff_single]
  split_ifs with h <;> simp [h]

theorem lser_C (c : ℂ) : lser (algebraMap ℂ[X] Kt (Polynomial.C c)) = HahnSeries.C c := by
  have := RatFunc.coe_coe (F := ℂ) (Polynomial.C c)
  simp only [lser, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, AlgEquiv.commutes]
  erw [← this]
  rw [Polynomial.coe_C]
  exact PowerSeries.coe_C c

theorem lser_X : lser (algebraMap ℂ[X] Kt Polynomial.X) = tser := by
  simp only [lser, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, AlgEquiv.commutes,
    RatFunc.algebraMap_X]
  exact RatFunc.coe_X

theorem dKt_algebraMap (p : ℂ[X]) :
    dKt (algebraMap ℂ[X] Kt p) = algebraMap ℂ[X] Kt (Polynomial.derivative p) :=
  Der.extDer_algebraMap _ p

open TrivSqZeroExt in
/-- `f ↦ (lser f, t · lser f')`. -/
def dual1 : Kt →+* TrivSqZeroExt LS LS where
  toFun f := inl (lser f) + inr (tser * lser (dKt f))
  map_one' := by ext <;> simp
  map_mul' f g := by
    ext
    · simp
    · simp only [snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr,
        zero_add, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        Derivation.leibniz, map_add, map_mul]
      ring_nf
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp [mul_add]

open TrivSqZeroExt in
/-- `f ↦ (lser f, θ₀ (lser f))`. -/
def dual2 : Kt →+* TrivSqZeroExt LS LS where
  toFun f := inl (lser f) + inr (eul (lser f))
  map_one' := by
    ext
    · simp
    · simp only [map_one, snd_add, snd_inl, snd_inr, zero_add, snd_one]
      rw [← HahnSeries.C_one, eul_C]
  map_mul' f g := by
    ext
    · simp
    · simp only [snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr,
        zero_add, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, map_mul,
        eul_mul]
      ring_nf
  map_zero' := by
    ext
    · simp
    · simp [eul_coeff]
  map_add' f g := by ext <;> simp [eul_add]

/-- **M1**: the Laurent expansion at `0` commutes with `t d/dt`. -/
theorem eul_lser (f : Kt) : eul (lser f) = tser * lser (dKt f) := by
  have h : dual1 = dual2 := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors ℂ[X])
    apply Polynomial.ringHom_ext
    · intro c
      ext
      · rfl
      · simp only [dual1, dual2, RingHom.coe_comp, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, Function.comp_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, zero_add, dKt_algebraMap, Polynomial.derivative_C, map_zero,
          mul_zero, lser_C, eul_C]
    · ext
      · rfl
      · simp only [dual1, dual2, RingHom.coe_comp, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, Function.comp_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, zero_add, dKt_algebraMap, Polynomial.derivative_X, map_one,
          mul_one, lser_X, eul_tser]
  have := congrArg (fun φ : Kt →+* TrivSqZeroExt LS LS => (φ f).snd) h
  simpa [dual1, dual2] using this.symm

theorem tinv_mul_tser : tinv * tser = 1 := by
  rw [tinv, tser, HahnSeries.single_mul_single]; simp

/-- `∂ = t⁻¹ θ`. -/
def dT (N : Module.End ℂ V) : Module.End ℂ (TV V) := mulT tinv * thetaT N

theorem mulT_relation (N : Module.End ℂ V) (c : Kt) :
    dT N * mulT (lser c) = mulT (lser c) * dT N + mulT (lser (oreD c)) := by
  apply LinearMap.ext
  intro u
  simp only [dT, Module.End.mul_apply, LinearMap.add_apply, mulT_apply, thetaT_smul, smul_add,
    eul_lser]
  have hm : ∀ (a b : LS) (x : TV V), a • b • x = (a * b) • x := fun a b x => (mul_smul a b x).symm
  rw [hm, hm, hm, ← mul_assoc, tinv_mul_tser, one_mul, mul_comm tinv (lser c), add_comm]
  rfl

/-- The action of `ℂ(t)[∂]` on `TV V`, `θ` acting at position `0` by `N`. -/
def act (N : Module.End ℂ V) : Rt →+* Module.End ℂ (TV V) :=
  oreLift oreD ⟨(mulT : LS →+* Module.End ℂ (TV V)).comp lser, dT N, mulT_relation N⟩

theorem act_coefficient (N : Module.End ℂ V) (c : Kt) :
    act N (normalCoefficient oreD c) = mulT (lser c) := by
  simp [act]

theorem act_variable (N : Module.End ℂ V) : act N (normalVariable oreD) = dT N := by
  simp [act]

end DC1.Indicial
