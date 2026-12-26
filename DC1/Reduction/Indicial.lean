import DC1.Reduction.Basic
import DC1.Indicial.E1

/-!
# The case `e = 1` in `𝒞` (Theorem `C:thm:e1`)

Derived from `DC1.Indicial.e1` (owned by `DC1/Indicial/`).
-/

noncomputable section

namespace DC1

/-- Theorem `C:thm:e1` (only `d ≤ w` is used, paper l. 1591). -/
theorem e1_C (y : CElt) (hy : y.Realised) (Pt : Rt) (hP : ιR Pt = y.P) (w : ℤ) (hw : 1 ≤ w)
    (hreg : RegSingFull Pt w) (he : y.valueGroup = ⊤) : (ordR Pt : ℤ) ≤ w := by
  obtain ⟨Qt, hQ⟩ := endI_mem_range hy y.Q_mem
  exact Indicial.e1 y Pt Qt hP hQ w hw hreg he

end DC1
