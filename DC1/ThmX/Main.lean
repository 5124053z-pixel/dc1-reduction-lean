import DC1.ThmX.Nodes
import DC1.ThmX.Steps

/-!
# Theorem X in `𝒞` (`C:thm:X`), (H`η`) part: `thmX_Heta'`

Same statement as `DC1.thmX_Heta` (`DC1/H1/Nodes.lean`). Proof: transport `y = 0` to `t = 0`
(`ιInf`), Steps 1 and 3 of `e3:thm:X` (`DC1/ThmX/Steps.lean`) with the §5 inputs of
`DC1/ThmX/Nodes.lean`, and `Θ = -θ_x` (`heta_of_comp_neg`). See `PLAN.md`.
-/

noncomputable section

namespace DC1.ThmX

open DC1 DC1.HalfInt Polynomial

/-- **X1** (Theorem `C:thm:X` with Lemma `C:lem:transportk`): for `H = 1`, the roots of the
lowest part `φ̂` of `T` at `x = ∞` satisfy (H`η`). -/
theorem thmX_Heta' (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) (X : XSide y a b a' b') : Heta X.phiHat e := by
  obtain ⟨-, Pt, Qt, -, -, -, -, ha0, hab, -, -, -, -, he2, -, -⟩ := id hy
  -- `H = 1`: `w = b - a = e·a`
  have hba : ((b : ℚ) - a) ≠ 0 := by
    have : (a : ℚ) < b := by exact_mod_cast hab
    linarith
  have hwq : (e : ℚ) * a = b - a := by
    rw [div_eq_iff hba, one_mul] at hH; exact hH
  set w := b - a with hwdef
  have hw : w = e * a := by
    have : ((b - a : ℕ) : ℚ) = (e * a : ℕ) := by push_cast [hab.le]; linarith
    exact_mod_cast this
  have hwz : (w : ℤ) = (b : ℤ) - a := by rw [hwdef]; push_cast [hab.le]; ring
  have he : 0 < e := by omega
  have ha : 1 ≤ a := ha0
  -- transport to `t = 0`
  set M := ιInf X.T
  obtain ⟨hlow, hpoly⟩ := hasLowestShift_ιInf X.lowT.1
  rw [← hwz] at hlow hpoly
  have hφ : X.phiHat ≠ 0 := X.lowT.1.1
  have hdeg : (shiftPoly M (-(w : ℤ))).natDegree = a := by
    rw [hpoly, natDegree_comp, natDegree_neg, natDegree_X, mul_one]
    have := X.lowT.2
    rw [← hwz] at this
    exact this
  set f := shiftPoly M (-(w : ℤ))
  have hf : f ≠ 0 := hlow.1
  -- a class with `U_1 ≠ 0`
  obtain ⟨β, hβ⟩ := Complex.exists_root (f := f) (by
    rw [degree_eq_natDegree hf, hdeg]; exact_mod_cast ha)
  have hU : U1 β M ≠ ⊥ := by
    obtain ⟨u, hu0, hu⟩ := Indicial.exists_ker_of_root β M _ hlow hβ
    intro hbot
    have hk : Indicial.toLS u ∈ kerT β M := (Indicial.mem_kerT_iff β M u).2 hu
    have := kerT_le_U1 β M hk
    rw [hbot, Submodule.mem_bot] at this
    exact hu0 (congrArg Indicial.ofLS this)
  -- §5 at `y = 0`
  obtain ⟨I, hI, hIne⟩ := classSet_U1_inf hy X β
  have hsurj := finrank_kerT_inf hy X β I hI
  rw [← hwdef] at hsurj
  obtain ⟨hI1, hR, hcov⟩ := step1 hw he ha hlow hdeg β I (hIne hU) hsurj
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hI1
  have hcong := step3 hw he ha hlow β i hI (lowerBd_U1_inf hy X β) hR
  have hHf : Heta f e := heta_of_steps hf hcov hcong
  rw [show f = X.phiHat.comp (-Polynomial.X) by rw [hpoly, XSide.phiHat, hwz]] at hHf
  exact heta_of_comp_neg hφ hHf

end DC1.ThmX
