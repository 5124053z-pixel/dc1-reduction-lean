import DC1.Found.API

/-!
# Formal solutions at `t = 0` (§`sec:indicial`, §`ssec:S`, Lemma `lem:logU2`)

Objects of `dc1_paper_C.tex` §5 used by Lemma `C:lem:halfint`, in the concrete form needed there.

* `T_β = t^β ℂ((t))` is modelled by `LaurentSeries ℂ`: the series `u` stands for
  `t^β Σ_n u_n t^n`; `n` is the *position* (exponent relative to `β`).
* `M_β = t^β ℂ((t))[log t]` is modelled by `(LaurentSeries ℂ)[X]`, the polynomial variable
  being `L = log t`.
* `ℂ(t)[∂]` acts on `M_β` (`actM β`): `f ∈ ℂ(t)` by multiplication with its Laurent expansion at
  `0`, and `∂ (t^{β+n} L^j) = (β+n) t^{β+n-1} L^j + j t^{β+n-1} L^{j-1}`.
* `U1 β P` is `U_1(β) = S` (bounded `P`-orbit, §`ssec:S`); `U2 β P` is `U_2(β)`, defined through
  the injective map `j` of the proof of Lemma `lem:logU2`
  (`t^{β+ε+n} ↦ t^{β+n}(1+εL)`): `v₁ ∈ U_2(β)` iff `v₁ L + v₀` has bounded orbit for some `v₀`.
* `kerT β P` is the space of log-free formal solutions of `P u = 0` in `T_β`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 200000

namespace DC1.HalfInt

open DC1 AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open scoped nonZeroDivisors

/-- Laurent series in `t` (positions relative to `t^β`). -/
abbrev LS : Type := LaurentSeries ℂ

/-- Log-series: `g : ℕ → LS` stands for `Σ_j g j · (log t)^j`. Only finitely supported `g` are
log-series of `t^β ℂ((t))[log t]`; the action below is defined on all of `ℕ → LS`, and the solution
space `kerM` is cut down to finite support. (`(LaurentSeries ℂ)[X]` and `ℕ →₀ LaurentSeries ℂ`
are avoided: instance diamonds on `LaurentSeries ℂ` block `Ring (Module.End ℂ _)` for them.) -/
abbrev LogSer : Type := ℕ → LS

theorem ls_smul_eq (c : ℂ) (u : LS) : c • u = HahnSeries.C c * u :=
  HahnSeries.C_mul_eq_smul.symm

/-- Multiplication by `a` on `T_β`. -/
def mulLS (a : LS) : Module.End ℂ LS where
  toFun u := a * u
  map_add' := mul_add a
  map_smul' c u := by
    show a * (c • u) = c • (a * u)
    rw [ls_smul_eq, ls_smul_eq]; ring

/-- The Laurent expansion at `t = 0`. -/
def lser : Kt →+* LS where
  toFun f := ((toRat f : RatFunc ℂ) : LaurentSeries ℂ)
  map_one' := by simp
  map_mul' a b := by simp
  map_zero' := by simp
  map_add' a b := by simp

/-- `θ = t∂` on `T_β`: multiplies the coefficient at position `n` by `β + n`. -/
def thetaL (β : ℂ) : LS →ₗ[ℂ] LS where
  toFun u :=
    { coeff := fun n => (β + n) * u.coeff n
      isPWO_support' := u.isPWO_support.mono (fun n hn => by
        simp only [Function.mem_support, ne_eq] at hn ⊢
        exact right_ne_zero_of_mul hn) }
  map_add' u v := by ext n; simp [mul_add]
  map_smul' c u := by ext n; simp; ring

/-- `t⁻¹`. -/
def tinv : LS := HahnSeries.single (-1 : ℤ) (1 : ℂ)

/-- `∂` on log-series: `∂ (u L^j) = t⁻¹ (θu) L^j + j t⁻¹ u L^{j-1}`, i.e.
`(∂g)_j = t⁻¹ (θ g_j + (j+1) g_{j+1})`. -/
def dM (β : ℂ) : Module.End ℂ LogSer where
  toFun g j := tinv * (thetaL β (g j) + ((j : ℂ) + 1) • g (j + 1))
  map_add' g h := by
    funext j
    simp only [Pi.add_apply, map_add, smul_add]
    ring
  map_smul' c g := by
    funext j
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    simp only [ls_smul_eq]
    ring

/-- Multiplication by the Laurent expansion of `f ∈ ℂ(t)`. -/
def mulM : Kt →+* Module.End ℂ LogSer where
  toFun c :=
    { toFun := fun g j => lser c * g j
      map_add' := fun g h => by funext j; simp [mul_add]
      map_smul' := fun a g => by
        funext j
        simp only [Pi.smul_apply, RingHom.id_apply]
        rw [ls_smul_eq, ls_smul_eq]; ring }
  map_one' := by ext g j : 2; simp
  map_mul' a b := by ext g j : 2; simp [mul_assoc]
  map_zero' := by ext g j : 2; simp
  map_add' a b := by ext g j : 2; simp [add_mul]

/-! ## The Leibniz rule for the Laurent expansion -/

/-- `t`. -/
def tone : LS := HahnSeries.single (1 : ℤ) (1 : ℂ)

theorem tinv_mul_tone : tinv * tone = 1 := by
  rw [tinv, tone, HahnSeries.single_mul_single]
  norm_num

theorem thetaL_coeff (β : ℂ) (u : LS) (n : ℤ) : (thetaL β u).coeff n = (β + n) * u.coeff n := rfl

theorem support_thetaL (β : ℂ) (u : LS) : (thetaL β u).support ⊆ u.support := by
  intro n hn
  simp only [Function.mem_support, ne_eq, HahnSeries.mem_support, thetaL_coeff] at hn ⊢
  exact right_ne_zero_of_mul hn

theorem thetaL_eq (β : ℂ) (u : LS) : thetaL β u = β • u + thetaL 0 u := by
  ext n
  simp only [thetaL_coeff, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul]
  ring

/-- `θ = t d/dt` is a derivation of `ℂ((t))`. -/
theorem thetaL_zero_mul (u v : LS) :
    thetaL 0 (u * v) = u * thetaL 0 v + thetaL 0 u * v := by
  ext n
  rw [HahnSeries.coeff_add, thetaL_coeff,
    HahnSeries.coeff_mul_right' v.isPWO_support (support_thetaL 0 v),
    HahnSeries.coeff_mul_left' u.isPWO_support (support_thetaL 0 u), HahnSeries.coeff_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ij hij => ?_)
  rw [Finset.mem_antidiagonal] at hij
  rw [thetaL_coeff, thetaL_coeff, ← hij.2.2]
  push_cast
  ring

theorem thetaL_mul (β : ℂ) (u v : LS) :
    thetaL β (u * v) = u * thetaL β v + thetaL 0 u * v := by
  rw [thetaL_eq, thetaL_eq β v, thetaL_zero_mul, ls_smul_eq, ls_smul_eq]
  ring

theorem dKt_algebraMap (p : ℂ[X]) :
    dKt (algebraMap ℂ[X] Kt p) = algebraMap ℂ[X] Kt (derivative p) := by
  show (Der.dualLift _ (algebraMap ℂ[X] Kt p)).snd = _
  rw [Der.dualLift_algebraMap]
  simp [Algebra.smul_def]

theorem lser_algebraMap (p : ℂ[X]) : lser (algebraMap ℂ[X] Kt p) = ((p : PowerSeries ℂ) : LS) := by
  show ((toRat (algebraMap ℂ[X] Kt p) : RatFunc ℂ) : LaurentSeries ℂ) = _
  rw [AlgEquiv.commutes, RatFunc.coe_coe]
  rfl

/-- The defect `θ(f) - t f'` of the Laurent expansion. -/
def lserDefect (c : Kt) : LS := thetaL 0 (lser c) - tone * lser (dKt c)

theorem lserDefect_add (a b : Kt) : lserDefect (a + b) = lserDefect a + lserDefect b := by
  simp only [lserDefect, map_add, mul_add]; abel

theorem lserDefect_mul (a b : Kt) :
    lserDefect (a * b) = lser a * lserDefect b + lserDefect a * lser b := by
  simp only [lserDefect, map_mul, thetaL_zero_mul, Derivation.leibniz, smul_eq_mul, map_add]
  ring

theorem lserDefect_poly (p : ℂ[X]) : lserDefect (algebraMap ℂ[X] Kt p) = 0 := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [lserDefect, dKt_algebraMap, derivative_C, map_zero, map_zero, mul_zero, sub_zero,
      lser_algebraMap, Polynomial.coe_C, PowerSeries.coe_C]
    ext n
    rw [thetaL_coeff, HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs with h
    · subst h; simp
    · simp
  | add p q hp hq => rw [map_add, lserDefect_add, hp, hq, add_zero]
  | monomial n a h =>
    have hX : lserDefect (algebraMap ℂ[X] Kt X) = 0 := by
      rw [lserDefect, dKt_algebraMap, derivative_X, map_one, map_one, mul_one,
        lser_algebraMap, Polynomial.coe_X, PowerSeries.coe_X]
      ext n
      rw [HahnSeries.coeff_sub, thetaL_coeff, tone, HahnSeries.coeff_single]
      split_ifs with h
      · subst h; simp
      · simp
    rw [pow_succ, ← mul_assoc, map_mul, lserDefect_mul, h, hX, mul_zero, zero_mul, add_zero]

theorem lserDefect_eq_zero (c : Kt) : lserDefect c = 0 := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) c
  have hq' : algebraMap ℂ[X] Kt q ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
  have h := lserDefect_mul (algebraMap ℂ[X] Kt q) (algebraMap ℂ[X] Kt p / algebraMap ℂ[X] Kt q)
  rw [mul_div_cancel₀ _ hq', lserDefect_poly, lserDefect_poly, zero_mul, add_zero] at h
  have hl : lser (algebraMap ℂ[X] Kt q) ≠ 0 := (map_ne_zero lser).2 hq'
  exact (mul_eq_zero.1 h.symm).resolve_left hl

/-- `θ(f) = t f'` for the Laurent expansion of `f ∈ ℂ(t)`. -/
theorem thetaL_lser (c : Kt) : thetaL 0 (lser c) = tone * lser (dKt c) :=
  sub_eq_zero.1 (lserDefect_eq_zero c)

/-- Proof obligation (infrastructure): the Leibniz rule `∂ f = f ∂ + f'` on log-series, i.e. the
Laurent expansion at `0` commutes with `d/dt` (`θ(f u) = f θu + t f' u`). -/
theorem mulM_relation (β : ℂ) (c : Kt) :
    dM β * mulM c = mulM c * dM β + mulM (oreD c) := by
  ext g j : 2
  show tinv * (thetaL β (lser c * g j) + ((j : ℂ) + 1) • (lser c * g (j + 1))) =
    lser c * (tinv * (thetaL β (g j) + ((j : ℂ) + 1) • g (j + 1))) + lser (dKt c) * g j
  rw [thetaL_mul, thetaL_lser]
  have h1 := tinv_mul_tone
  simp only [ls_smul_eq]
  linear_combination (lser (dKt c) * g j) * h1

/-- The action of `ℂ(t)[∂]` on `t^β ℂ((t))[log t]`. -/
def actM (β : ℂ) : Rt →+* Module.End ℂ LogSer :=
  oreLift oreD ⟨mulM, dM β, mulM_relation β⟩

/-- `T_β ⊂ M_β` (constants in `log t`). -/
def Cl : LS →ₗ[ℂ] LogSer := LinearMap.single ℂ (fun _ : ℕ => LS) 0

/-- `v₁ L + v₀`. -/
def lin1 (v₁ v₀ : LS) : LogSer := Pi.single 1 v₁ + Pi.single 0 v₀

/-- The exponents of all `P^k p` are bounded below, uniformly in `k`. -/
def BddOrbit (β : ℂ) (P : Rt) (p : LogSer) : Prop :=
  ∃ N : ℤ, ∀ (k j : ℕ) (m : ℤ), m < N → ((actM β P ^ k) p j).coeff m = 0

theorem bddOrbit_zero (β : ℂ) (P : Rt) : BddOrbit β P 0 :=
  ⟨0, fun k j m _ => by simp⟩

theorem bddOrbit_add {β : ℂ} {P : Rt} {p q : LogSer} (hp : BddOrbit β P p)
    (hq : BddOrbit β P q) : BddOrbit β P (p + q) := by
  obtain ⟨N, hN⟩ := hp
  obtain ⟨N', hN'⟩ := hq
  refine ⟨min N N', fun k j m hm => ?_⟩
  rw [map_add, Pi.add_apply, HahnSeries.coeff_add,
    hN k j m (lt_of_lt_of_le hm (min_le_left _ _)),
    hN' k j m (lt_of_lt_of_le hm (min_le_right _ _)), add_zero]

theorem bddOrbit_smul {β : ℂ} {P : Rt} {p : LogSer} (c : ℂ) (hp : BddOrbit β P p) :
    BddOrbit β P (c • p) := by
  obtain ⟨N, hN⟩ := hp
  refine ⟨N, fun k j m hm => ?_⟩
  rw [map_smul, Pi.smul_apply, HahnSeries.coeff_smul, hN k j m hm, smul_zero]

/-- `U_1(β) = S`: elements of `T_β` with bounded `P`-orbit (§`ssec:S`). -/
def U1 (β : ℂ) (P : Rt) : Submodule ℂ LS where
  carrier := {u | BddOrbit β P (Cl u)}
  zero_mem' := by simpa using bddOrbit_zero β P
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, map_add] at hu hv ⊢
    exact bddOrbit_add hu hv
  smul_mem' c u hu := by
    simp only [Set.mem_ofPred_eq, map_smul] at hu ⊢
    exact bddOrbit_smul c hu

theorem lin1_add (u v u₀ v₀ : LS) : lin1 (u + v) (u₀ + v₀) = lin1 u u₀ + lin1 v v₀ := by
  simp only [lin1, Pi.single_add]; abel

theorem lin1_smul (c : ℂ) (v v₀ : LS) : lin1 (c • v) (c • v₀) = c • lin1 v v₀ := by
  funext j; simp only [lin1, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_add]
  split_ifs <;> simp

/-- `U_2(β)`, through the map `j` of Lemma `lem:logU2`: `v₁ ∈ U_2(β)` iff some `v₁ L + v₀`
has bounded `P`-orbit. -/
def U2 (β : ℂ) (P : Rt) : Submodule ℂ LS where
  carrier := {v | ∃ v₀ : LS, BddOrbit β P (lin1 v v₀)}
  zero_mem' := ⟨0, by simpa [lin1] using bddOrbit_zero β P⟩
  add_mem' {u v} hu hv := by
    obtain ⟨u₀, hu⟩ := hu
    obtain ⟨v₀, hv⟩ := hv
    exact ⟨u₀ + v₀, lin1_add u v u₀ v₀ ▸ bddOrbit_add hu hv⟩
  smul_mem' c v hv := by
    obtain ⟨v₀, hv⟩ := hv
    exact ⟨c • v₀, (lin1_smul c v v₀).symm ▸ bddOrbit_smul c hv⟩

/-- Log-free formal solutions of `P u = 0` in `T_β`. -/
def kerT (β : ℂ) (P : Rt) : Submodule ℂ LS := LinearMap.ker (actM β P ∘ₗ Cl)

/-- Finitely supported elements of `ℕ → LS`: the log-series `t^β ℂ((t))[log t]`. -/
def finLog : Submodule ℂ LogSer where
  carrier := {g | (Function.support g).Finite}
  zero_mem' := by simp
  add_mem' {g h} hg hh := (hg.union hh).subset (Function.support_add g h)
  smul_mem' c g hg := hg.subset (Function.support_const_smul_subset c g)

/-- All formal solutions of `P u = 0` in `t^β ℂ((t))[log t]`. -/
def kerM (β : ℂ) (P : Rt) : Submodule ℂ LogSer := LinearMap.ker (actM β P) ⊓ finLog

/-- `Λ(U)`: positions of the lowest terms of nonzero elements of `U`. -/
def positions (U : Submodule ℂ LS) : Set ℤ := {n | ∃ u ∈ U, u ≠ 0 ∧ u.order = n}

/-- `I ⊂ {0,…,e-1}` is the class set of `U` (Lemma `lem:high`): for large `n`,
`n ∈ Λ(U) ↔ n mod e ∈ I`. -/
def IsClassSet (U : Submodule ℂ LS) (e : ℕ) (I : Finset ℕ) : Prop :=
  I ⊆ Finset.range e ∧ ∃ N : ℤ, ∀ n ≥ N, n ∈ positions U ↔ (n % (e : ℤ)).toNat ∈ I

/-- The indicial polynomial `f = f_{-w}` of `P` at `0`. -/
abbrev indic (P : Rt) (w : ℕ) : ℂ[X] := shiftPoly P (-(w : ℤ))

/-- The local setting at `t = 0` of §5 in `𝒞` (§`C:ssec:indicial`), with the normalisation
`ι(W₀) = 0`: `x` realised, `P = ιR Pt`, `Q = ιR Qt`, lowest shift `-w < 0` of `P`, value group
`eℤ` of `E` at `0`. -/
structure At0 (x : CElt) (Pt Qt : Rt) (w e : ℕ) : Prop where
  real : x.Realised
  hP : ιR Pt = x.P
  hQ : ιR Qt = x.Q
  low : HasLowestShift Pt (-(w : ℤ))
  wpos : 0 < w
  epos : 1 ≤ e
  vg : x.valueGroup = AddSubgroup.zmultiples (e : ℤ)
  index : IndexZero x.I

/-! ## Small facts -/

/-- A Laurent series has exponents bounded below. -/
theorem LS.coeff_eq_zero_of_lt (u : LS) {m : ℤ} (hm : m < u.order) : u.coeff m = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order hm

/-- A log-free solution has bounded orbit: `ker(P|T_β) ⊂ U_1(β)` (proof of `C:lem:halfint`). -/
theorem kerT_le_U1 (β : ℂ) (P : Rt) : kerT β P ≤ U1 β P := by
  intro u hu
  have hu' : actM β P (Cl u) = 0 := hu
  refine ⟨u.order, fun k j m hm => ?_⟩
  rcases k with _ | k
  · simp only [pow_zero, Module.End.one_apply, Cl, LinearMap.coe_single]
    by_cases hj : j = 0
    · subst hj; simpa using LS.coeff_eq_zero_of_lt u hm
    · simp [Pi.single_apply, hj]
  · rw [pow_succ, Module.End.mul_apply, hu', map_zero]
    rfl

/-- If no formal solution has a logarithm, the formal solutions are the log-free ones. -/
theorem finrank_kerM_eq (β : ℂ) (P : Rt)
    (hlog : ∀ g ∈ kerM β P, ∀ j, j ≠ 0 → g j = 0) :
    Module.finrank ℂ (kerM β P) = Module.finrank ℂ (kerT β P) := by
  have hinj : Function.Injective Cl := fun u v h => by
    simpa [Cl] using congrFun h 0
  have hmap : kerM β P = (kerT β P).map Cl := by
    have hC : ∀ g ∈ kerM β P, g = Cl (g 0) := by
      intro g hg
      funext j
      by_cases hj : j = 0
      · subst hj; simp [Cl]
      · simp [Cl, Pi.single_apply, hj, hlog g hg j hj]
    ext g
    constructor
    · intro hg
      refine ⟨g 0, ?_, (hC g hg).symm⟩
      show actM β P (Cl (g 0)) = 0
      rw [← hC g hg]
      exact hg.1
    · rintro ⟨u, hu, rfl⟩
      refine ⟨hu, ?_⟩
      show (Function.support (Cl u)).Finite
      exact (Set.finite_singleton 0).subset (fun j hj => by
        by_contra h
        simp only [Set.mem_singleton_iff] at h
        exact hj (by simp [Cl, Pi.single_eq_of_ne h]))
  rw [hmap]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Cl hinj (kerT β P))).symm

end DC1.HalfInt
