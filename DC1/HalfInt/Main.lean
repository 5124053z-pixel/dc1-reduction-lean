import DC1.Found.API
import DC1.HalfInt.Count

noncomputable section

namespace DC1

/-- Lemma `C:lem:halfint`: for `e = 2`, `H = 1`. -/
theorem halfint (y : CElt) (a b a' b' : ℕ) (hy : y.IsTypeF a b a' b' 2) :
    (2 : ℚ) * a / ((b : ℚ) - a) = 1 := by
  obtain ⟨hreal, Pt, Qt, hP, hQ, hsubP, -, ha, hab, -, -, hregP, -, -, hvg, hidx⟩ := hy
  have hw : ((b : ℤ) - a) = ((b - a : ℕ) : ℤ) := by omega
  rw [hw] at hregP
  have h0 : HalfInt.At0 y Pt Qt (b - a) 2 :=
    { real := hreal, hP := hP, hQ := hQ, low := hregP.1, wpos := by omega, epos := by norm_num,
      vg := hvg, index := hidx }
  obtain ⟨d, hd, hd'⟩ := HalfInt.count_e2 h0 hregP
  rw [hsubP.1] at hd
  have hb : b = 3 * a := by omega
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [hb]
  push_cast
  field_simp
  ring

end DC1
