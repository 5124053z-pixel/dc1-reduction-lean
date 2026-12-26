import DC1.H1C.Tower
import DC1.GGV.PBWExp

/-!
# The common exit (steps (e), (f) of `C:thm:cyclic`; `C:thm:onerootdesc`)

`exit_core`: let `X` be the x-side realisation of `y`, `z = (x - c)^{-e}`, and `T_z, V_z` with
`z^* T_z = gaugeR μ T`, `z^* V_z = gaugeR μ V`. If after a gauge `φ` on the `z`-side there is a space
`W ⊂ ℂ(z)` with `s ℂ[z] ⊂ W ⊂ q⁻¹ ℂ[z]`, stable under `T'' = gaugeR φ T_z` and `V'' = gaugeR φ V_z`,
then there is an element of `𝒞` with `e · N = N(y)`.

* `pole_bound` : the elements of a realised ideal send `ℂ[x]` into `q⁻¹ℂ[x]` for one `q ≠ 0`.
* `not_mem_EndI_of_pole` : a rational function with a pole at some `c` is not in `End(I)`
  (its powers would have unbounded pole order).
* `compK_zK_poly` : `f((x - c)^{-e}) = P / (x - c)^{e deg f}` with `P(c) = lc f ≠ 0`.
-/

noncomputable section

namespace DC1.H1C

open DC1 AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open DC1.H1B DC1.Found
open scoped nonZeroDivisors

attribute [local instance 10000] Found.ringD

local notation "ι" => algebraMap ℂ[X] Kt

/-! ## Pole orders -/

theorem act_clear (L : Rt) : ∃ q : ℂ[X], q ≠ 0 ∧
    ∀ p : ℂ[X], ι q * act L (ι p) ∈ (algebraMap ℂ[X] Kt).range := by
  obtain ⟨q, hq, a, ha⟩ := Found.exists_clear L
  refine ⟨q, hq, fun p => ?_⟩
  obtain ⟨p', hp'⟩ := Aprime.act_jA_poly a p
  refine ⟨p', ?_⟩
  rw [← hp', ← ha, map_mul, Module.End.mul_apply, Aprime.act_coeff]

/-- `C:lem:W`(1), upper bound: one denominator for all of `I`. -/
theorem pole_bound (x : CElt) (hx : x.Realised) : ∃ q : ℂ[X], q ≠ 0 ∧
    ∀ L : Rt, ιR L ∈ x.I → ∀ p : ℂ[X], ι q * act L (ι p) ∈ (algebraMap ℂ[X] Kt).range := by
  classical
  obtain ⟨S, hS⟩ := x.frac.1
  have hSR : ∀ w ∈ S, ∃ L : Rt, ιR L = w := fun w hw =>
    hx.1 w (hS ▸ Submodule.subset_span hw)
  choose! Lw hLw using hSR
  have hcl : ∀ w, ∃ q : ℂ[X], q ≠ 0 ∧
      ∀ p : ℂ[X], ι q * act (Lw w) (ι p) ∈ (algebraMap ℂ[X] Kt).range := fun w => act_clear _
  choose qw hqw0 hqw using hcl
  set q := ∏ w ∈ S, qw w
  have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => hqw0 w
  let G : Submodule Aᵐᵒᵖ 𝒟 :=
    { carrier := {z | ∃ L : Rt, ιR L = z ∧
        ∀ p : ℂ[X], ι q * act L (ι p) ∈ (algebraMap ℂ[X] Kt).range}
      add_mem' := by
        rintro _ _ ⟨L1, rfl, h1⟩ ⟨L2, rfl, h2⟩
        exact ⟨L1 + L2, map_add _ _ _, fun p => by
          rw [map_add, LinearMap.add_apply, mul_add]; exact Subring.add_mem _ (h1 p) (h2 p)⟩
      zero_mem' := ⟨0, map_zero _, fun p => by
        rw [map_zero, LinearMap.zero_apply, mul_zero]; exact Subring.zero_mem _⟩
      smul_mem' := by
        rintro c _ ⟨L, rfl, h⟩
        refine ⟨L * jA c.unop, ?_, fun p => ?_⟩
        · rw [map_mul, ιR_jA]; rfl
        · obtain ⟨p', hp'⟩ := Aprime.act_jA_poly c.unop p
          rw [map_mul, Module.End.mul_apply, hp']; exact h p' }
  have hIG : x.I ≤ G := by
    rw [← hS, Submodule.span_le]
    intro w hw
    refine ⟨Lw w, hLw w hw, fun p => ?_⟩
    obtain ⟨r, hr⟩ := hqw w p
    have hdvd : qw w ∣ q := Finset.dvd_prod_of_mem _ hw
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨t * r, ?_⟩
    rw [ht, map_mul, map_mul, hr]
    ring
  refine ⟨q, hq0, fun L hL p => ?_⟩
  obtain ⟨L', hL', h⟩ := hIG hL
  rw [ιR_injective hL'] at h
  exact h p

/-- A rational function with a pole of order `N ≥ 1` at `c` does not lie in `End(I)`. -/
theorem not_mem_EndI_of_pole (x : CElt) (hx : x.Realised) (c : ℂ) {N : ℕ} (hN : 0 < N)
    (P : ℂ[X]) (hP : P.eval c ≠ 0) (g : Kt) (hg : g * ι (X - C c) ^ N = ι P) :
    ιR (ncR g) ∉ EndI x.I := by
  intro hmem
  obtain ⟨q, hq0, hq⟩ := pole_bound x hx
  obtain ⟨_, p0, hp0, hp0I⟩ := hx
  -- `g^m p0 ∈ I`
  have hpow : ∀ m : ℕ, ιR (ncR (g ^ m * ι p0)) ∈ x.I := by
    intro m
    induction m with
    | zero => rw [pow_zero, one_mul]; exact hp0I
    | succ m ih =>
      have := hmem _ ih
      rwa [← map_mul, ← map_mul, ← mul_assoc, ← pow_succ'] at this
  set D := (q * p0).natDegree
  have hm := hq _ (hpow (D + 1)) 1
  rw [Aprime.act_coeff, map_one, mul_one] at hm
  obtain ⟨r, hr⟩ := hm
  -- `q P^m p0 = r (x - c)^{N m}`
  have hu : ι (X - C c) ≠ 0 := Found.algebraMap_ne_zero (X_sub_C_ne_zero c)
  have hg' : g = ι P / ι (X - C c) ^ N := by rw [eq_div_iff (pow_ne_zero _ hu), hg]
  have heq : q * P ^ (D + 1) * p0 = r * (X - C c) ^ (N * (D + 1)) := by
    apply IsFractionRing.injective ℂ[X] Kt
    simp only [map_mul, map_pow]
    rw [hr, hg', div_pow, ← pow_mul]
    field_simp
  -- `(x - c)^{N(D+1)} ∣ q p0`
  have hcop : IsCoprime ((X - C c) ^ (N * (D + 1))) (P ^ (D + 1)) := by
    apply IsCoprime.pow
    exact (Polynomial.irreducible_X_sub_C c).coprime_iff_not_dvd.2 (by
      rw [dvd_iff_isRoot]; exact hP)
  have hdvd : (X - C c) ^ (N * (D + 1)) ∣ q * p0 := by
    apply hcop.dvd_of_dvd_mul_left
    refine ⟨r, ?_⟩
    rw [show P ^ (D + 1) * (q * p0) = q * P ^ (D + 1) * p0 by ring, heq, mul_comm]
  have hne : q * p0 ≠ 0 := mul_ne_zero hq0 hp0
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd hne
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hdeg
  have : D + 1 ≤ N * (D + 1) := Nat.le_mul_of_pos_left _ hN
  omega

/-- `f((x - c)^{-e}) (x - c)^{e·deg f} = P` with `P(c) = lc f`. -/
theorem compK_zK_poly (c : ℂ) {e : ℕ} (he : 0 < e) (f : ℂ[X]) :
    compK (zK c e) (dKt_zK_ne_zero c he) (ι f) * ι (X - C c) ^ (e * f.natDegree) =
      ι ((reverse f).comp ((X - C c) ^ e)) := by
  have hu : uK c ≠ 0 := uK_ne_zero c
  let _ : Invertible (zK c e) := invertibleOfNonzero (inv_ne_zero (pow_ne_zero _ hu))
  have h := eval₂_reverse_mul_pow (algebraMap ℂ Kt) (zK c e) f
  have hinv : ⅟(zK c e) = uK c ^ e := by
    rw [invOf_eq_inv, zK, inv_inv]
  rw [hinv] at h
  rw [compK_algebraMap, aeval_def, ← h, mul_assoc, ← uK, pow_mul, ← mul_pow, zK,
    inv_mul_cancel₀ (pow_ne_zero _ hu), one_pow, mul_one]
  rw [comp_eq_aeval, ← aeval_algebraMap_apply, aeval_def, map_pow, uK]

theorem eval_reverse_comp (c : ℂ) {e : ℕ} (he : 0 < e) (f : ℂ[X]) :
    ((reverse f).comp ((X - C c) ^ e)).eval c = f.leadingCoeff := by
  rw [eval_comp, eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow he.ne', ← coeff_zero_eq_eval_zero,
    coeff_zero_reverse]

end DC1.H1C
