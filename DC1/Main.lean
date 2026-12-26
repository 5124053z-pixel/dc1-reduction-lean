import DC1.Minimal.Main
import DC1.Reduction.Main
import DC1.HalfInt.Main
import DC1.H1.Main
import DC1.Empty.Main

/-!
# The main theorem: (G3) ⇒ `𝒞 = ∅` ⇒ `DC₁`

The proof of §`sec:conclusion` of `dc1_paper_C.tex`, from five interface theorems.
Each interface theorem is proved in its own file (see `PLAN.md`).
-/

noncomputable section

namespace DC1

/-- **Main theorem** (Theorem `thm:main`): (G3) implies `DC₁`. -/
theorem dixmierOne_of_G3 (hG3 : G3) : DixmierOne := by
  apply dixmierOne_of_empty
  intro x
  obtain ⟨m, hm⟩ := exists_minimal x
  obtain ⟨y, a, b, a', b', e, hform, hF, hN⟩ := reduction m hm
  have he2 : 2 ≤ e := by
    obtain ⟨-, Pt, Qt, -, -, -, -, -, -, -, -, -, -, h2, -⟩ := hF
    exact h2
  have hsmall : ∀ z : CElt, ¬ z.N < y.N := fun z hz => by
    have := hm z
    have hle : m.N ≤ z.N := by
      have h := (Prod.Lex.le_iff (x := m.key) (y := z.key)).1 this
      rcases h with h | h
      · exact le_of_lt h
      · exact le_of_eq h.1
    omega
  by_cases hH : (e : ℚ) * a / ((b : ℚ) - a) = 1
  · obtain ⟨z, hz⟩ := H1 y a b a' b' e hF hH
    exact hsmall z hz
  · rcases Nat.lt_or_ge e 3 with he | he
    · have he' : e = 2 := by omega
      subst he'
      exact hH (by simpa using halfint y a b a' b' hF)
    · exact hG3 m y a b a' b' e hm hform hF he hH

end DC1
