import DC1.Aprime.K4
import DC1.Aprime.Newton
import DC1.Aprime.T5c
import DC1.Aprime.Lemma6

/-!
# Node T5 of `DC1/Aprime/PLAN.md`: case (2) of Theorem A′ is impossible in `𝒞`

Paper: Lemma 1′, §`ssec:edge`, Lemmas 3–6, Prop. 3.1, Prop. 7 and part (2) of the proof of
Theorem A′ (l. 1612–1885), with the changes of §`C:ssec:Aprime`.
Assembly (T5f) of: T5a `first_edge` (`Newton.lean`), T5c `exact_sstar` (`T5c.lean`, which
uses T5b `Model.lean`/`Symbol.lean` and T5d `Model.Ctx.lemma3`), T5e `lemma6` (`Lemma6.lean`).
-/

set_option maxHeartbeats 400000

noncomputable section

namespace DC1.Aprime

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open DC1.Found

/-- T5: if `[P, Q] = 1` in `ℂ(t)[∂]`, `P` has lowest shift `-w` at `0` with `w ≥ 1`, its
indicial polynomial has degree `d ≥ w` and `n = ord P > d`, then `ord₀ ℓ_n > n`
(indeed `≥ n + W(δ - 1)` with `δ ≥ 2`). -/
theorem edge_case (Pt Qt : Rt) (hPQ : Pt * Qt - Qt * Pt = 1) {w : ℤ} (hw : 1 ≤ w)
    (h : HasLowestShift Pt (-w)) (hdw : w ≤ (shiftPoly Pt (-w)).natDegree)
    (hdn : (shiftPoly Pt (-w)).natDegree < ordR Pt) : (ordR Pt : ℤ) < ord0 (lead Pt) := by
  obtain ⟨q, hq, Kq, F₀, α, he, hF, hα, h0, hαr, hdeg, hdegn, hp1, hp2, hconv⟩ :=
    first_edge hw h hdw hdn
  set d := (shiftPoly Pt (-w)).natDegree with hd
  set n := ordR Pt with hn
  set b := F₀.natDegree with hb
  set Wq : ℤ := (Kq - q) * d + q * w with hWq
  have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have hd1 : (1 : ℤ) ≤ d := le_trans hw hdw
  have hW : Kq - q < Wq := by
    have : 0 ≤ (Kq - q) * ((d : ℤ) - 1) := mul_nonneg (by omega) (by omega)
    nlinarith
  have hW0 : (0 : ℤ) < Wq := by omega
  obtain ⟨g, hg⟩ := exact_sstar hq he hW hF hPQ hp1 hp2
  have hW0r : (0 : ℝ) < Wq := by exact_mod_cast hW0
  have hs : (((q : ℝ) - Kq) / Wq) < 0 :=
    div_neg_of_neg_of_pos (by
      have : ((q : ℤ) : ℝ) < (Kq : ℝ) := by exact_mod_cast he
      push_cast at this; linarith) hW0r
  have h6 := lemma6 hF hα h0 hαr hs hg
  -- `2 ≤ (Kq - q) b / Wq`
  have h7 : 2 * (Wq : ℝ) ≤ ((Kq : ℝ) - q) * b := by
    have e : -(((q : ℝ) - Kq) / Wq) * (b : ℝ) = ((Kq : ℝ) - q) * b / Wq := by
      field_simp; ring
    rw [e, le_div_iff₀ hW0r] at h6
    linarith
  have h8 : 2 * Wq ≤ (Kq - q) * (b : ℤ) := by exact_mod_cast h7
  have hbn : (b : ℤ) ≤ n := by exact_mod_cast hdegn
  have h9 : 0 ≤ (Kq - q) * ((n : ℤ) - b) := mul_nonneg (by omega) (by omega)
  have h10 : 0 < (q : ℤ) * (ord0 (lead Pt) - n) := by nlinarith
  by_contra hc
  push Not at hc
  have : (q : ℤ) * (ord0 (lead Pt) - n) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  omega

end DC1.Aprime
