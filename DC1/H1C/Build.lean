import DC1.H1C.ExtD
import DC1.Aprime.K4
import DC1.Reduction.Realise

/-!
# An element of `𝒞` from a stable space of rational functions

Step (e) of the proof of Theorem `C:thm:cyclic` (used verbatim in `C:thm:onerootdesc`):
for `W ⊂ ℂ(z)` with `s ℂ[z] ⊂ W ⊂ q⁻¹ ℂ[z]` (`s, q ≠ 0`), the set
`J = {L ∈ ℂ(z)[∂] : L ℂ[z] ⊂ W}` is a fractional right ideal, every operator preserving `W`
lies in `End(J)`, and so does the polynomial `f = z s q`.

* `coeff_poly_of_preserves` (Lemma `C:lem:K1`, polynomial part): an operator preserving `ℂ[z]`
  has polynomial coefficients.
* `Jsub W`, `Jsub_fg`, `mem_EndI_Jsub`, `mkCElt`.
-/

noncomputable section

namespace DC1.H1C

open DC1 AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open DC1.H1B DC1.Found
open scoped nonZeroDivisors

local notation "ι" => algebraMap ℂ[X] Kt

/-! ## Operators preserving `ℂ[z]` -/

theorem act_mono (c : Kt) (j : ℕ) (g : Kt) : act (ncR c * dR ^ j) g = c * (dKt^[j] g) := by
  rw [map_mul, map_pow, Module.End.mul_apply, Aprime.act_coeff]
  congr 1
  induction j generalizing g with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, Aprime.act_dR, ih, Function.iterate_succ_apply]

theorem act_sum_range (L : Rt) (n : ℕ) (hn : ordR L < n) (g : Kt) :
    act L g = ∑ j ∈ Finset.range n, (coeffs L).coeff j * (dKt^[j] g) := by
  have hL : L = ∑ j ∈ Finset.range n, ncR ((coeffs L).coeff j) * dR ^ j := by
    apply (normalFormAddEquiv oreD).symm.injective
    change coeffs L = coeffs _
    rw [coeffs_sum]
    simp only [coeffs_mono]
    exact as_sum_range' (coeffs L) n hn
  conv_lhs => rw [hL]
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => act_mono _ _ _

theorem dKt_iter_poly (j : ℕ) (p : ℂ[X]) : dKt^[j] (ι p) = ι (derivative^[j] p) :=
  DC1.oreD_iter_poly j p

/-- Lemma `C:lem:K1` (polynomial part): an operator mapping `ℂ[z]` into `ℂ[z]` has polynomial
coefficients. -/
theorem coeff_poly_of_preserves {L : Rt} (h : ∀ p : ℂ[X], act L (ι p) ∈ (algebraMap ℂ[X] Kt).range) :
    ∀ k, (coeffs L).coeff k ∈ (algebraMap ℂ[X] Kt).range := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  set n := ordR L + k + 1
  have hsum := act_sum_range L n (by omega) (ι (X ^ k))
  have hterm : ∀ j ∈ Finset.range n, j ≠ k →
      (coeffs L).coeff j * dKt^[j] (ι (X ^ k)) ∈ (algebraMap ℂ[X] Kt).range := by
    intro j _ hjk
    rw [dKt_iter_poly, iterate_derivative_X_pow_eq_C_mul]
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact Subring.mul_mem _ (ih j hlt) ⟨_, rfl⟩
    · rw [(Nat.descFactorial_eq_zero_iff_lt).2 hgt, Nat.cast_zero, C_0, zero_mul, map_zero,
        mul_zero]
      exact Subring.zero_mem _
  have hk : k ∈ Finset.range n := Finset.mem_range.2 (by omega)
  rw [← Finset.add_sum_erase _ _ hk] at hsum
  have hrest : ∑ j ∈ (Finset.range n).erase k, (coeffs L).coeff j * dKt^[j] (ι (X ^ k)) ∈
      (algebraMap ℂ[X] Kt).range :=
    Subring.sum_mem _ fun j hj => hterm j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  have hmain : (coeffs L).coeff k * dKt^[k] (ι (X ^ k)) ∈ (algebraMap ℂ[X] Kt).range := by
    have := Subring.sub_mem _ (h (X ^ k)) hrest
    rw [hsum, add_sub_cancel_right] at this
    exact this
  rw [dKt_iter_poly, iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_self, Nat.sub_self,
    pow_zero, mul_one] at hmain
  obtain ⟨p, hp⟩ := hmain
  refine ⟨C ((k.factorial : ℂ)⁻¹) * p, ?_⟩
  have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hfK : ι (C (k.factorial : ℂ)) ≠ 0 := Found.algebraMap_ne_zero (by simpa using hf)
  rw [map_mul, hp, mul_comm, mul_assoc, ← map_mul, ← C_mul, mul_inv_cancel₀ hf, C_1, map_one,
    mul_one]

theorem jA_of_preserves {L : Rt} (h : ∀ p : ℂ[X], act L (ι p) ∈ (algebraMap ℂ[X] Kt).range) :
    ∃ a : A, L = jA a := by
  apply DC1.bd_one_jA
  intro k
  obtain ⟨p, hp⟩ := coeff_poly_of_preserves h k
  rw [← hp, Mq, map_one, inv_one]
  have : ι p = p • (1 : Kt) := by rw [Algebra.smul_def, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-! ## The ideal `J = {L : L ℂ[z] ⊂ W}` -/

variable (W : Submodule ℂ Kt)

/-- `J = {L ∈ ℂ(z)[∂] : L ℂ[z] ⊂ W}` as a right `A`-submodule of `𝒟`. -/
def Jsub : Submodule Aᵐᵒᵖ 𝒟 where
  carrier := {x | ∃ L : Rt, ιR L = x ∧ ∀ p : ℂ[X], act L (ι p) ∈ W}
  add_mem' := by
    rintro _ _ ⟨L1, rfl, h1⟩ ⟨L2, rfl, h2⟩
    exact ⟨L1 + L2, map_add _ _ _, fun p => by
      rw [map_add, LinearMap.add_apply]; exact W.add_mem (h1 p) (h2 p)⟩
  zero_mem' := ⟨0, map_zero _, fun p => by rw [map_zero, LinearMap.zero_apply]; exact W.zero_mem⟩
  smul_mem' := by
    rintro c _ ⟨L, rfl, h⟩
    refine ⟨L * jA c.unop, ?_, fun p => ?_⟩
    · rw [map_mul, ιR_jA]; rfl
    · obtain ⟨p', hp'⟩ := Aprime.act_jA_poly c.unop p
      rw [map_mul, Module.End.mul_apply, hp']; exact h p'

theorem mem_Jsub {x : 𝒟} : x ∈ Jsub W ↔ ∃ L : Rt, ιR L = x ∧ ∀ p : ℂ[X], act L (ι p) ∈ W :=
  Iff.rfl

/-- Operators preserving `W` lie in `End(J)`. -/
theorem mem_EndI_Jsub {M : Rt} (hM : ∀ w ∈ W, act M w ∈ W) : ιR M ∈ EndI (Jsub W) := by
  rintro _ ⟨L, rfl, hL⟩
  refine ⟨M * L, map_mul _ _ _, fun p => ?_⟩
  rw [map_mul, Module.End.mul_apply]
  exact hM _ (hL p)

theorem ncR_mem_Jsub {s : ℂ[X]} (hs : ∀ p : ℂ[X], ι (s * p) ∈ W) : ιR (ncR (ι s)) ∈ Jsub W :=
  ⟨ncR (ι s), rfl, fun p => by rw [Aprime.act_coeff, ← map_mul]; exact hs p⟩

theorem Jsub_fg {q : ℂ[X]} (hq : q ≠ 0) (hWq : ∀ w ∈ W, ι q * w ∈ (algebraMap ℂ[X] Kt).range) :
    (Jsub W).FG := by
  set v : 𝒟 := (ιR (ncR (ι q)))⁻¹
  let g : A →ₗ[Aᵐᵒᵖ] 𝒟 :=
    { toFun := fun a => v * ιA a
      map_add' := fun a b => by rw [map_add, mul_add]
      map_smul' := fun c a => by
        change v * ιA (a * c.unop) = v * ιA a * ιA c.unop
        rw [map_mul, mul_assoc] }
  have hle : Jsub W ≤ LinearMap.range g := by
    rintro _ ⟨L, rfl, hL⟩
    obtain ⟨a, ha⟩ := jA_of_preserves (L := ncR (ι q) * L) (fun p => by
      rw [map_mul, Module.End.mul_apply, Aprime.act_coeff]; exact hWq _ (hL p))
    refine ⟨a, ?_⟩
    change v * ιA a = ιR L
    have hq0 : ιR (ncR (ι q)) ≠ 0 :=
      ιR_ne_zero' (fun e => Found.algebraMap_ne_zero hq (ncR_injective (by rw [e, map_zero])))
    rw [← ιR_jA, ← ha, map_mul, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
  have := BernsteinSymbol_noeth
  have hfg : (Submodule.comap g (Jsub W)).FG := IsNoetherian.noetherian _
  have heq : Submodule.map g (Submodule.comap g (Jsub W)) = Jsub W :=
    Submodule.map_comap_eq_of_le hle
  rw [← heq]
  exact hfg.map g
where
  BernsteinSymbol_noeth : IsNoetherian Aᵐᵒᵖ A :=
    AlgebraicAnalysis.Weyl.BernsteinSymbol.isNoetherian_right ℂ 1

/-- The element of `𝒞` built from `W` (step (e) of `C:thm:cyclic`). -/
def mkCElt (T V : Rt) (hc : T * V - V * T = 1) (s q : ℂ[X]) (hs0 : s ≠ 0) (hq0 : q ≠ 0)
    (hs : ∀ p : ℂ[X], ι (s * p) ∈ W) (hWq : ∀ w ∈ W, ι q * w ∈ (algebraMap ℂ[X] Kt).range)
    (hTW : ∀ w ∈ W, act T w ∈ W) (hVW : ∀ w ∈ W, act V w ∈ W)
    (hnot : ιR (ncR (ι (X * s * q))) ∉ Bsub (ιR T) (ιR V)) : CElt where
  I := Jsub W
  P := ιR T
  Q := ιR V
  frac := ⟨Jsub_fg W hq0 hWq, by
    intro hb
    have h1 := ncR_mem_Jsub W hs
    rw [hb, Submodule.mem_bot] at h1
    exact Found.algebraMap_ne_zero hs0 (ncR_injective (ιR_injective (by rw [h1, map_zero, map_zero])))⟩
  comm := by
    have := congrArg ιR hc
    rw [map_sub, map_mul, map_mul, map_one] at this
    exact this
  P_mem := mem_EndI_Jsub W hTW
  Q_mem := mem_EndI_Jsub W hVW
  ne := by
    intro heq
    apply hnot
    have hf : ιR (ncR (ι (X * s * q))) ∈ EndI (Jsub W) := by
      apply mem_EndI_Jsub
      intro w hw
      obtain ⟨p, hp⟩ := hWq w hw
      rw [Aprime.act_coeff, show ι (X * s * q) * w = ι (X * s) * (ι q * w) by
        rw [map_mul ι (X * s) q, mul_assoc], ← hp, ← map_mul,
        show X * s * p = s * (X * p) by ring]
      exact hs _
    rw [← heq] at hf
    exact hf

theorem mkCElt_P (T V : Rt) (hc) (s q : ℂ[X]) (hs0 hq0 hs hWq hTW hVW hnot) :
    (mkCElt W T V hc s q hs0 hq0 hs hWq hTW hVW hnot).P = ιR T := rfl

theorem mkCElt_Q (T V : Rt) (hc) (s q : ℂ[X]) (hs0 hq0 hs hWq hTW hVW hnot) :
    (mkCElt W T V hc s q hs0 hq0 hs hWq hTW hVW hnot).Q = ιR V := rfl

end DC1.H1C
