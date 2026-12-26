import DC1.Found.API

/-!
# Rotations, gauges, and Hilbert 90 for `ℂ(x)/ℂ(x^e)`

* `affK α β` : the automorphism `f(x) ↦ f(α x + β)` of `ℂ(x)` (`α ≠ 0`); `rotK λ = affK λ 0`.
* `RotInvAt λ c L` : `L = Σ_j ℓ_j ∂^j` is invariant under the rotation `x - c ↦ λ (x - c)`
  (with `∂ ↦ λ⁻¹ ∂`): `ℓ_j(c + λ(x - c)) = λ^j ℓ_j(x)`.
* `gaugeR μ` : the automorphism `∂ ↦ ∂ + μ` of `ℂ(x)[∂]` (conjugation `h⁻¹ L h` with `h'/h = μ`).
* `hilbert90_rot` : Hilbert's Theorem 90 for the cyclic extension `ℂ(x)/ℂ(x^e)` in the form used in
  Lemma `C:lem:gauge`: if `∏_{i<e} R(ζ^i x) = 1` then `R = R₀ / R₀(ζ x)`.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open scoped nonZeroDivisors

/-- `p(x) ↦ p(α x + β)` on `ℂ[x]`. -/
def affPoly (α β : ℂ) (hα : α ≠ 0) : ℂ[X] ≃ₐ[ℂ] ℂ[X] :=
  algEquivOfCompEqX (C α * X + C β) (C α⁻¹ * (X - C β))
    (by
      simp only [add_comp, mul_comp, C_comp, X_comp]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hα, C_1, one_mul, sub_add_cancel])
    (by
      simp only [mul_comp, sub_comp, C_comp, X_comp]
      rw [add_sub_cancel_right, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hα, C_1, one_mul])

/-- `f(x) ↦ f(α x + β)` on `ℂ(x)`. -/
def affK (α β : ℂ) (hα : α ≠ 0) : Kt ≃ₐ[ℂ] Kt :=
  IsFractionRing.fieldEquivOfAlgEquiv ℂ Kt Kt (affPoly α β hα)

theorem affK_algebraMap (α β : ℂ) (hα : α ≠ 0) (p : ℂ[X]) :
    affK α β hα (algebraMap ℂ[X] Kt p) = algebraMap ℂ[X] Kt (p.comp (C α * X + C β)) := by
  rw [affK, IsFractionRing.fieldEquivOfAlgEquiv_algebraMap]
  simp [affPoly, comp_eq_aeval]

/-- Two `ℂ`-algebra endomorphisms of `ℂ(x)` agreeing on `x` are equal. -/
theorem Kt_algHom_ext {f g : Kt →ₐ[ℂ] Kt}
    (h : f (algebraMap ℂ[X] Kt X) = g (algebraMap ℂ[X] Kt X)) : f = g := by
  have hp : ∀ p : ℂ[X], f (algebraMap ℂ[X] Kt p) = g (algebraMap ℂ[X] Kt p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, h]
      congr 1
      have hC : algebraMap ℂ[X] Kt (C a) = algebraMap ℂ Kt a := by
        rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_eq]
      rw [hC, f.commutes, g.commutes]
  refine AlgHom.ext fun x => ?_
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) x
  simp only [map_div₀, hp]

/-- `f(x) ↦ f(λ x)`. -/
def rotK (l : ℂ) (hl : l ≠ 0) : Kt ≃ₐ[ℂ] Kt := affK l 0 hl

theorem rotK_X (l : ℂ) (hl : l ≠ 0) :
    rotK l hl (algebraMap ℂ[X] Kt X) = algebraMap ℂ (Kt) l * algebraMap ℂ[X] Kt X := by
  rw [rotK, affK_algebraMap]
  simp [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt]

/-- `rotK (λ μ) = rotK λ ∘ rotK μ`. -/
theorem rotK_mul (l m : ℂ) (hl : l ≠ 0) (hm : m ≠ 0) (f : Kt) :
    rotK (l * m) (mul_ne_zero hl hm) f = rotK l hl (rotK m hm f) := by
  have : (rotK (l * m) (mul_ne_zero hl hm) : Kt →ₐ[ℂ] Kt) =
      ((rotK l hl : Kt →ₐ[ℂ] Kt).comp (rotK m hm : Kt →ₐ[ℂ] Kt)) := by
    apply Kt_algHom_ext
    simp only [AlgEquiv.coe_toAlgHom, AlgHom.comp_apply, rotK_X, map_mul, AlgEquiv.commutes]
    ring
  exact congrArg (fun φ : Kt →ₐ[ℂ] Kt => φ f) this

theorem rotK_congr {l m : ℂ} (h : l = m) (hl : l ≠ 0) (hm : m ≠ 0) (f : Kt) :
    rotK l hl f = rotK m hm f := by
  subst h; rfl

theorem rotK_pow (l : ℂ) (hl : l ≠ 0) (k : ℕ) (f : Kt) :
    rotK (l ^ k) (pow_ne_zero k hl) f = (rotK l hl)^[k] f := by
  induction k generalizing f with
  | zero =>
    have : (rotK (l ^ 0) (pow_ne_zero 0 hl) : Kt →ₐ[ℂ] Kt) = AlgHom.id ℂ Kt := by
      apply Kt_algHom_ext
      show rotK (l ^ 0) _ (algebraMap ℂ[X] Kt X) = _
      rw [rotK_X, pow_zero, map_one, one_mul]; rfl
    exact congrArg (fun φ : Kt →ₐ[ℂ] Kt => φ f) this
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    have := rotK_mul l (l ^ k) hl (pow_ne_zero k hl) f
    rw [← this]
    exact rotK_congr (by ring) _ _ f

/-- `L = Σ ℓ_j ∂^j` is invariant under `x - c ↦ λ (x - c)`, `∂ ↦ λ⁻¹ ∂`. -/
def RotInvAt (l c : ℂ) (hl : l ≠ 0) (L : Rt) : Prop :=
  ∀ j, affK l (c - l * c) hl ((coeffs L).coeff j) = l ^ j • (coeffs L).coeff j

/-- The gauge `∂ ↦ ∂ + μ`, i.e. `L ↦ h⁻¹ L h` for `h'/h = μ`. -/
def gaugeR (μ : Kt) : Rt →+* Rt :=
  oreLift oreD ⟨normalCoefficient oreD, dR + normalCoefficient oreD μ, fun c => by
    rw [add_mul, mul_add, dR, normalVariable_mul_coefficient, ← map_mul, ← map_mul, mul_comm μ c]
    abel⟩

/-! ## Hilbert 90 for the rotation -/

/-- Hilbert 90 for `ℂ(x)/ℂ(x^e)` with generator `ρ = rotK ζ` (`ζ` a primitive `e`-th root of
unity): if `R ρ(R) ⋯ ρ^{e-1}(R) = 1` then `R = b / ρ(b)` for some `b ≠ 0`
(Lemma `C:lem:gauge`). -/
theorem hilbert90_rot {e : ℕ} (he : 0 < e) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ e) (R : Kt)
    (hN : ∏ i ∈ Finset.range e, (rotK ζ (hζ.ne_zero he.ne'))^[i] R = 1) :
    ∃ b : Kt, b ≠ 0 ∧ R = b / rotK ζ (hζ.ne_zero he.ne') b := by
  classical
  set hz := hζ.ne_zero he.ne'
  set ρ := rotK ζ hz
  -- the characters `ρ^k`, `k < e`
  let χ : Fin e → (Kt →* Kt) := fun k => ((ρ : Kt ≃ₐ[ℂ] Kt).toRingEquiv.toRingHom ^ (k : ℕ) :
    Kt →+* Kt).toMonoidHom
  have hχ : ∀ k : Fin e, ∀ f, χ k f = ρ^[k] f := by
    intro k f
    simp only [χ, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    rw [RingHom.coe_pow]; rfl
  have hinj : Function.Injective χ := by
    intro k k' hkk
    have h1 := congrArg (fun φ : Kt →* Kt => φ (algebraMap ℂ[X] Kt X)) hkk
    simp only [hχ] at h1
    rw [← rotK_pow, ← rotK_pow, rotK_X, rotK_X] at h1
    have hX : algebraMap ℂ[X] Kt X ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective ℂ[X] Kt)]; exact X_ne_zero
    have h2 := mul_right_cancel₀ hX h1
    have h3 : ζ ^ (k : ℕ) = ζ ^ (k' : ℕ) := (algebraMap ℂ Kt).injective h2
    exact Fin.ext (hζ.pow_inj k.2 k'.2 h3)
  have hli := (linearIndependent_monoidHom Kt Kt).comp χ hinj
  -- `N k = R ρ(R) ⋯ ρ^{k-1}(R)`
  let N : ℕ → Kt := fun k => ∏ i ∈ Finset.range k, ρ^[i] R
  have hN0 : N 0 = 1 := by simp [N]
  have hNs : ∀ k, R * ρ (N k) = N (k + 1) := by
    intro k
    simp only [N, map_prod, Finset.prod_range_succ']
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [Function.iterate_succ_apply']
  -- choose `c` with `b = Σ N_k ρ^k c ≠ 0`
  have hex : ∃ c : Kt, ∑ k : Fin e, N k * χ k c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hsum : ∑ k : Fin e, N k • (χ k : Kt → Kt) = 0 := by
      funext c; simpa [Finset.sum_apply] using hcon c
    have := (Fintype.linearIndependent_iff.1 hli) (fun k => N k) hsum ⟨0, he⟩
    simp [hN0] at this
  obtain ⟨c, hc⟩ := hex
  set b := ∑ k : Fin e, N k * χ k c with hb
  refine ⟨b, hc, ?_⟩
  have hρb : ρ b ≠ 0 := by simpa using hc
  rw [eq_div_iff hρb]
  -- `R ρ(b) = Σ_k N_{k+1} ρ^{k+1} c = b`
  have hρe : ρ^[e] c = c := by
    rw [← rotK_pow]
    have : (rotK (ζ ^ e) (pow_ne_zero e hz) : Kt →ₐ[ℂ] Kt) = AlgHom.id ℂ Kt := by
      apply Kt_algHom_ext
      show rotK (ζ ^ e) _ (algebraMap ℂ[X] Kt X) = _
      rw [rotK_X, hζ.pow_eq_one, map_one, one_mul]; rfl
    exact congrArg (fun φ : Kt →ₐ[ℂ] Kt => φ c) this
  have key : R * ρ b = ∑ k ∈ Finset.range e, N (k + 1) * ρ^[k + 1] c := by
    rw [hb, map_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, ← mul_assoc, hNs, hχ, Function.iterate_succ_apply']
  have hb' : b = ∑ k ∈ Finset.range e, N k * ρ^[k] c := by
    rw [hb, ← Fin.sum_univ_eq_sum_range]
    simp only [hχ]
  have h1 := Finset.sum_range_succ' (fun k => N k * ρ^[k] c) e
  have h2 := Finset.sum_range_succ (fun k => N k * ρ^[k] c) e
  beta_reduce at h1 h2
  have hfe : N e * ρ^[e] c = c := by rw [show N e = 1 from hN, one_mul, hρe]
  have hf0 : N 0 * ρ^[0] c = c := by rw [hN0, one_mul, Function.iterate_zero, id_eq]
  rw [key, hb']
  linear_combination h1.symm.trans h2 + hfe - hf0

end DC1
