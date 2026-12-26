import DC1.H1B.AtZero
import DC1.H1B.K1
import DC1.H1C.Build

/-!
# Local lattices on the `z`-line and their gluing (step (e) of `C:thm:cyclic`, first half)

Convention (as in `DC1/H1B/K1.lean`): the local picture of `P ∈ ℂ(z)[∂]` at `z_* ∈ ℂ` is
`actL (transR z_* P)` on `ℂ((u))`, `u = z - z_*`, and `f ∈ ℂ(z)` is seen as `lser (transK z_* f)`.

* `transK_act` : `transK r (P f) = (transR r P)(transK r f)`.
* `poly_of_regular` : a rational function regular at every point of `ℂ` is a polynomial.
* `glue` : stable lattices `𝓛(z_*)` at every `z_* ∈ ℂ`, equal to `ℂ[[u]]` off a finite set, give
  `W = {f ∈ ℂ(z) : f ∈ 𝓛(z_*) ∀ z_*}` with `s ℂ[z] ⊂ W ⊂ q⁻¹ ℂ[z]`, stable under `P, Q`.
  This is exactly the input of `DC1.H1C.exit_core`.
-/

noncomputable section

namespace DC1.H1C

open DC1 DC1.HalfInt DC1.H1Band DC1.H1B AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity
  OreLocalization Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

/-- Translation commutes with the action on `ℂ(z)`. -/
theorem transK_act (r : ℂ) (P : Rt) (f : Kt) :
    transK r (act P f) = act (transR r P) (transK r f) := by
  induction P using Found.Rt_induction generalizing f with
  | hadd L M hL hM => simp only [map_add, LinearMap.add_apply, hL, hM]
  | hmono n c =>
    rw [act_mono, map_mul (transR r), map_pow (transR r), transR_ncR, transR_dR, act_mono, map_mul]
    congr 1
    induction n generalizing f with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, dKt_transK]

/-- The local expansion at `r`. -/
abbrev locAt (r : ℂ) (f : Kt) : LS := lser (transK r f)

theorem locAt_act (r : ℂ) (P : Rt) (f : Kt) :
    locAt r (act P f) = actL (transR r P) (locAt r f) := by
  rw [locAt, transK_act, lser_act]

theorem locAt_poly (r : ℂ) (p : ℂ[X]) : locAt r (ι p) ∈ ballLS 0 := by
  rw [locAt, transK_ι]; exact lser_ι_mem _

theorem lser_ι_coeff_zero (p : ℂ[X]) : (lser (ι p)).coeff 0 = p.eval 0 := by
  rw [lser_ι_coeff, if_neg (lt_irrefl 0), Int.natAbs_zero, coeff_zero_eq_eval_zero]

theorem lser_X_pow_mul (M : ℕ) (p : ℂ[X]) : lser (ι (X ^ M * p)) ∈ ballLS M := by
  intro m hm
  rw [lser_ι_coeff]
  split_ifs with h
  · rfl
  · rw [coeff_X_pow_mul']
    rw [if_neg]
    omega

/-- A rational function regular at every point of `ℂ` is a polynomial. -/
theorem poly_of_regular (f : Kt) (h : ∀ r : ℂ, locAt r f ∈ ballLS 0) :
    f ∈ (algebraMap ℂ[X] Kt).range := by
  set n := (toRat f).num
  set d := (toRat f).denom
  have hf : f = ι n / ι d := by
    apply toRat.injective
    rw [map_div₀, AlgEquiv.commutes, AlgEquiv.commutes]
    exact (RatFunc.num_div_denom _).symm
  have hd0 : d ≠ 0 := (toRat f).denom_ne_zero
  by_cases hdeg : d.natDegree = 0
  · have hd1 : d = 1 := by
      have := (toRat f).monic_denom
      change d.Monic at this
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at this ⊢
      rw [Monic, leadingCoeff_C] at this
      rw [this, C_1]
    exact ⟨n, by rw [hf, hd1, map_one, div_one]⟩
  exfalso
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root d (by
    rw [degree_eq_natDegree hd0]; exact_mod_cast hdeg)
  have hdvd : X - C r ∣ d := dvd_iff_isRoot.2 hr
  obtain ⟨d1, hd1⟩ := hdvd
  have hnr : n.eval r ≠ 0 := by
    intro hn
    have hcop := (toRat f).isCoprime_num_denom
    have h1 : X - C r ∣ n := dvd_iff_isRoot.2 hn
    have := hcop.isUnit_of_dvd' h1 ⟨d1, hd1⟩
    exact Polynomial.not_isUnit_X_sub_C r this
  -- `transK r f · x · d1(x + r) = n(x + r)`
  have hdK : ι d ≠ 0 := Found.algebraMap_ne_zero hd0
  have key : transK r f * ι (X * d1.comp (X + C r)) = ι (n.comp (X + C r)) := by
    have hcomp : d.comp (X + C r) = X * d1.comp (X + C r) := by
      rw [hd1, mul_comp, sub_comp, X_comp, C_comp]; ring
    rw [← hcomp, ← transK_ι, ← transK_ι, ← map_mul, hf, div_mul_cancel₀ _ hdK]
  have h2 := congrArg (fun g => (lser g).coeff 0) key
  rw [lser_ι_coeff_zero, eval_comp] at h2
  simp only [eval_add, eval_X, eval_C, zero_add] at h2
  rw [map_mul] at h2
  have hmem := mul_mem_ballLS (h r) (show lser (ι (X * d1.comp (X + C r))) ∈ ballLS 1 by
    have := lser_X_pow_mul 1 (d1.comp (X + C r)); rwa [pow_one] at this)
  rw [zero_add] at hmem
  rw [hmem 0 (by norm_num)] at h2
  exact hnr h2.symm

/-- **Gluing** (step (e) of `C:thm:cyclic`, construction of `W''`). -/
theorem glue (P Q : Rt) (L : ℂ → Submodule ℂ LS) (M : ℕ)
    (hball : ∀ r, ballLS M ≤ L r ∧ L r ≤ ballLS (-(M : ℤ)))
    (S : Finset ℂ) (hS : ∀ r ∉ S, L r = ballLS 0)
    (hP : ∀ r, ∀ u ∈ L r, actL (transR r P) u ∈ L r)
    (hQ : ∀ r, ∀ u ∈ L r, actL (transR r Q) u ∈ L r) :
    ∃ (W : Submodule ℂ Kt) (s q : ℂ[X]), s ≠ 0 ∧ q ≠ 0 ∧
      (∀ p : ℂ[X], ι (s * p) ∈ W) ∧ (∀ w ∈ W, ι q * w ∈ (algebraMap ℂ[X] Kt).range) ∧
      (∀ w ∈ W, act P w ∈ W) ∧ (∀ w ∈ W, act Q w ∈ W) := by
  classical
  let W : Submodule ℂ Kt :=
    { carrier := {f | ∀ r, locAt r f ∈ L r}
      add_mem' := fun hf hg r => by rw [locAt, map_add, map_add]; exact (L r).add_mem (hf r) (hg r)
      zero_mem' := fun r => by rw [locAt, map_zero, map_zero]; exact (L r).zero_mem
      smul_mem' := fun c f hf r => by
        rw [locAt, Algebra.smul_def, map_mul, transK_algebraMap_C, map_mul, lser_algebraMap_C,
          ← ls_smul_eq]
        exact (L r).smul_mem c (hf r) }
  set s := ∏ r ∈ S, (X - C r) ^ M
  have hs0 : s ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ => pow_ne_zero _ (X_sub_C_ne_zero r)
  -- `s` vanishes to order `M` at every point of `S`
  have hsloc : ∀ r ∈ S, ∀ p : ℂ[X], locAt r (ι (s * p)) ∈ ballLS M := by
    intro r hr p
    obtain ⟨t, ht⟩ : (X - C r) ^ M ∣ s := Finset.dvd_prod_of_mem _ hr
    rw [locAt, transK_ι, ht, mul_assoc, mul_comp, pow_comp, sub_comp, X_comp, C_comp,
      add_sub_cancel_right]
    exact lser_X_pow_mul M _
  refine ⟨W, s, s, hs0, hs0, ?_, ?_, ?_, ?_⟩
  · intro p r
    by_cases hr : r ∈ S
    · exact (hball r).1 (hsloc r hr p)
    · rw [hS r hr]; exact locAt_poly r _
  · intro w hw
    apply poly_of_regular
    intro r
    rw [locAt, map_mul, map_mul]
    by_cases hr : r ∈ S
    · have h1 : lser (transK r (ι s)) ∈ ballLS M := by
        have := hsloc r hr 1; rwa [mul_one] at this
      have := mul_mem_ballLS h1 ((hball r).2 (hw r))
      rwa [add_neg_cancel] at this
    · have := mul_mem_ballLS (locAt_poly r s) (by rw [← hS r hr]; exact hw r)
      rwa [add_zero] at this
  · intro w hw r
    rw [locAt_act]; exact hP r _ (hw r)
  · intro w hw r
    rw [locAt_act]; exact hQ r _ (hw r)

/-- Stable lattices of `P, Q` at every point of the `z`-line (local pictures via `transR z_*`),
uniformly bounded, equal to `ℂ[[u]]` off a finite set. -/
def LocalLattices (P Q : Rt) : Prop :=
  ∃ (L : ℂ → Submodule ℂ LS) (M : ℕ) (S : Finset ℂ),
    (∀ r, ballLS M ≤ L r ∧ L r ≤ ballLS (-(M : ℤ))) ∧ (∀ r ∉ S, L r = ballLS 0) ∧
    (∀ r, ∀ u ∈ L r, actL (transR r P) u ∈ L r) ∧ (∀ r, ∀ u ∈ L r, actL (transR r Q) u ∈ L r)

theorem lattice_of_local {P Q : Rt} (h : LocalLattices P Q) :
    ∃ (W : Submodule ℂ Kt) (s q : ℂ[X]), s ≠ 0 ∧ q ≠ 0 ∧
      (∀ p : ℂ[X], ι (s * p) ∈ W) ∧ (∀ w ∈ W, ι q * w ∈ (algebraMap ℂ[X] Kt).range) ∧
      (∀ w ∈ W, act P w ∈ W) ∧ (∀ w ∈ W, act Q w ∈ W) := by
  obtain ⟨L, M, S, hb, hS, hP, hQ⟩ := h
  exact glue P Q L M hb S hS hP hQ

end DC1.H1C
