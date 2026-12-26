import DC1.Aprime.Edge

/-!
# Theorem A′ in `𝒞` at `t = 0` (node T0 of `DC1/Aprime/PLAN.md`)
-/

noncomputable section

namespace DC1.Aprime

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open DC1.Found

attribute [local instance 10000] ringD

theorem _root_.DC1.aprime_C' (y : CElt) (hy : y.Realised) (Pt : Rt) (hP : ιR Pt = y.P)
    (hlt : ord0 (lead Pt) < ordR Pt) :
    ∃ w : ℤ, 1 ≤ w ∧ RegSingFull Pt w ∧ ord0 (lead Pt) = ordR Pt - w := by
  have hP0 : Pt ≠ 0 := by rintro rfl; exact y.P_ne_zero (by rw [← hP, map_zero])
  have hs := lowShift_spec hP0
  set w := -lowShift Pt with hwdef
  have hs' : HasLowestShift Pt (-w) := by rw [hwdef, neg_neg]; exact hs
  by_cases hw : w ≤ 0
  · exfalso
    have := case1 hP0 hs (by omega)
    omega
  push_neg at hw
  have hdw := K4 y hy Pt hP hw hs'
  have hdn := shiftPoly_natDegree_le Pt (-w)
  rcases eq_or_lt_of_le hdn with heq | hlt'
  · exact ⟨w, hw, case3 hP0 hs' heq⟩
  · exfalso
    obtain ⟨Qt, hQ⟩ := endI_mem_range hy y.Q_mem
    have hPQ : Pt * Qt - Qt * Pt = 1 := ιR_injective' (by
      rw [map_sub, map_mul, map_mul, hP, hQ, map_one]; exact y.comm)
    have := edge_case Pt Qt hPQ hw hs' hdw hlt'
    omega

end DC1.Aprime
