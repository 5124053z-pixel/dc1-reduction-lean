import DC1.HalfInt.LogDer
import DC1.Indicial.HalfIntBridge
import DC1.Sec5B.Spec0
import DC1.Sec5B.Spec2
import DC1.Sec5B.Calib
import DC1.Sec5B.PropLog
import DC1.Sec5B.PropLogB
import DC1.Indicial.StarMain

/-!
# §5 inputs of Lemma `C:lem:halfint` (EXTERNAL)

**These are placeholders for results of §`sec:indicial` owned by `DC1/Indicial/`.** They are
stated here, in the form Lemma `C:lem:halfint` uses them, with the objects of
`DC1/HalfInt/Formal.lean`, because `DC1/Indicial/` does not exist yet. When it exports these
results, each theorem below should become a one-line consequence (or be replaced by an import).
Every statement is in the setting `At0` (realised `x ∈ 𝒞`, point `t = 0`, lowest shift `-w < 0`
of `P`, value group `eℤ`, `ι(W₀) = 0`), as in §`C:ssec:indicial` (input (C3)).
-/

noncomputable section

namespace DC1.HalfInt

open DC1 Polynomial

variable {x : CElt} {Pt Qt : Rt} {w e : ℕ}

/-- Proof of Corollary `cor:rational` (solving `Pu = 0` upwards from the highest root of `f` in
`β + ℤ`): a root `β` of the indicial polynomial gives `U_1(β) ≠ 0`. -/
theorem U1_ne_bot_of_root (h : At0 x Pt Qt w e) (β : ℂ) (hβ : (indic Pt w).eval β = 0) :
    U1 β Pt ≠ ⊥ :=
  DC1.Indicial.U1_ne_bot_of_root h β hβ

/-- Lemma `lem:high` (with Remark `rem:highproof`) for `U = U_1(β)`: a class set exists. -/
theorem exists_classSet_U1 (h : At0 x Pt Qt w e) (β : ℂ) :
    ∃ I : Finset ℕ, IsClassSet (U1 β Pt) e I ∧ (U1 β Pt ≠ ⊥ → I.Nonempty) :=
  DC1.Sec5B.exists_classSet_U1' h β

/-- Lemma `lem:high` (with Remark `rem:highproof`) for `U = U_2(β)`. -/
theorem exists_classSet_U2 (h : At0 x Pt Qt w e) (β : ℂ) :
    ∃ I : Finset ℕ, IsClassSet (U2 β Pt) e I ∧ (U2 β Pt ≠ ⊥ → I.Nonempty) :=
  DC1.Sec5B.exists_classSet_U2' h β

/-- Proposition `prop:star` with the calibration of Proposition `C:prop:calib` (`ι(W₀) = 0`):
`(*)` `kβ + Σ_{i∈I} i - k(e-1)/2 ∈ eℤ`, for `U = U_1(β)`. -/
theorem star_U1 (h : At0 x Pt Qt w e) (β : ℂ) (I : Finset ℕ) (hI : IsClassSet (U1 β Pt) e I) :
    ∃ m : ℤ, (I.card : ℂ) * β + (∑ i ∈ I, (i : ℂ)) - (I.card : ℂ) * ((e : ℂ) - 1) / 2 =
      (e : ℂ) * m := 
  DC1.Indicial.star_U1' h β I hI

/-- `(*)` for `U = U_2(β)` (Proposition `prop:star` holds for every `U_r`). -/
theorem star_U2 (h : At0 x Pt Qt w e) (β : ℂ) (I : Finset ℕ) (hI : IsClassSet (U2 β Pt) e I) :
    ∃ m : ℤ, (I.card : ℂ) * β + (∑ i ∈ I, (i : ℂ)) - (I.card : ℂ) * ((e : ℂ) - 1) / 2 =
      (e : ℂ) * m := 
  DC1.Indicial.star_U2' h β I hI

/-- Proposition `C:prop:calib`: `U_1(0) = W₀`, whose class set is all of `ℤ/e`. -/
theorem classSet_U1_zero (h : At0 x Pt Qt w e) : IsClassSet (U1 0 Pt) e (Finset.range e) :=
  DC1.Sec5B.classSet_U1_zero' h

/-- `U_2 ⊂ U_1` (§`ssec:S`; here: `∂_L` commutes with the action and does not lower
exponents). -/
theorem U2_le_U1 (β : ℂ) (P : Rt) : U2 β P ≤ U1 β P :=
  U2_le_U1' β P

/-- Proposition `prop:log`, case `β = 1/2`, `e = 2`, `I₁ = {c}`: `U_2(1/2) = 0`. -/
theorem U2_half_eq_bot_of_card (h : At0 x Pt Qt w 2) (I₁ : Finset ℕ)
    (h₁ : IsClassSet (U1 (1 / 2) Pt) 2 I₁) (hc : I₁.card = 1) : U2 (1 / 2) Pt = ⊥ :=
  DC1.Sec5B.U2_half_eq_bot' h I₁ h₁ hc

/-- Proposition `prop:log`, case `I₁ = ℤ/e` (the lattice case). -/
theorem card_classSet_U2_lt_full (h : At0 x Pt Qt w e) (β : ℂ) (hU : U2 β Pt ≠ ⊥) (I : Finset ℕ)
    (h₁ : IsClassSet (U1 β Pt) e (Finset.range e)) (h₂ : IsClassSet (U2 β Pt) e I) :
    I.card < e :=
  DC1.Sec5B.card_classSet_U2_lt_full' h β hU I h₁ h₂

/-- Lemma `lem:logU2` (`λ = 0`): a formal solution with a logarithm gives `U_2(β) ≠ 0`. -/
theorem logU2 (β : ℂ) (P : Rt) (g : LogSer) (hg : g ∈ kerM β P) (j : ℕ) (hj : j ≠ 0)
    (hgj : g j ≠ 0) : U2 β P ≠ ⊥ :=
  logU2' β P g hg j hj hgj

/-- Lemma `lem:surj` (`λ = 0`) for `U = U_1(β)`: `dim ker(P|_U) = (w/e)·k`. (`ker(P|_U)` is
`kerT`, since `kerT ⊂ U_1`, `kerT_le_U1`.) -/
theorem finrank_kerT (h : At0 x Pt Qt w e) (β : ℂ) (I : Finset ℕ)
    (hI : IsClassSet (U1 β Pt) e I) : e * Module.finrank ℂ (kerT β Pt) = w * I.card :=
  DC1.Sec5B.finrank_kerT' h β I hI

/-- Lemma `lem:fuchs`(2) (Fuchs' theorem): at a regular singular point of full degree, the formal
solutions in the classes `β + ℤ` (`β` running over representatives of all classes that contain a
root of the indicial polynomial) form a space of dimension `ord L`. -/
theorem fuchs_full (L : Rt) (w : ℤ) (hL : RegSingFull L w) (s : Finset ℂ)
    (hs : ∀ β ∈ s, ∀ β' ∈ s, ∀ n : ℤ, β - β' = n → β = β')
    (hcov : ∀ z : ℂ, (shiftPoly L (-w)).eval z = 0 → ∃ β ∈ s, ∃ n : ℤ, z = β + n) :
    ∑ β ∈ s, Module.finrank ℂ (kerM β L) = ordR L :=
  DC1.Indicial.fuchs_full L w hL s hs hcov

end DC1.HalfInt
