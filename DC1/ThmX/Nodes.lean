import DC1.ThmX.InfMap
import DC1.HalfInt.Formal
import DC1.Sec5B.SpecInf

/-!
# §5 at `y = 0` on the `x`-side (input (C3))

The results of §`sec:indicial` in the form Theorem X (Steps 1 and 3) uses them, proved in
`DC1/Sec5B/` (`SpecInf.lean`, specialising `General.lean`). The point `y = 0` of the `x`-side
realisation `X` (§`C:ssec:xside`) is transported to `t = 0` by `ιInf` (`x ↦ 1/t`,
`∂_x ↦ -t²∂_t`, `DC1/ThmX/InfMap.lean`), so the spaces are those of `DC1/HalfInt/Formal.lean` for
the operator `ιInf X.T`.

Paper: `e3:lem:transport`(b) and `C:lem:transportk` (first sentence): the §5 lemmas hold at `y = 0`
for `(T, V)`. Used: `[T, V] = 1`, lowest shift `-w` of `T` at `y = 0` (`XSide.lowT`), and the value
group `eℤ` at `y = 0` (`e3:lem:transport`(a): `ν∞(κ𝓕(c)κ⁻¹) = ν₀(c)`, `extendD_fourierX`,
`ext_conj`), entering through node VG (`DC1/Sec5B/VG.lean`). Lemma `lem:Lfield`, the conjugation
`C` of Lemma `lem:C` and the finiteness `C:lem:finite` are not needed for these three statements.
-/

noncomputable section

namespace DC1.ThmX

open DC1 DC1.HalfInt

variable {y : CElt} {a b a' b' e : ℕ}

/-- Lemma `lem:high` (with Remark `rem:highproof`) at `y = 0` for `U = U_1(β)`: a class set. -/
theorem classSet_U1_inf (hy : y.IsTypeF a b a' b' e) (X : XSide y a b a' b') (β : ℂ) :
    ∃ I : Finset ℕ, IsClassSet (U1 β (ιInf X.T)) e I ∧ (U1 β (ιInf X.T) ≠ ⊥ → I.Nonempty) :=
  Sec5B.classSet_U1_inf' hy X β

/-- Lemma `lem:S` at `y = 0`: `U_1(β) ⊂ S` has a common lower bound. -/
theorem lowerBd_U1_inf (hy : y.IsTypeF a b a' b' e) (X : XSide y a b a' b') (β : ℂ) :
    ∃ N₀ : ℤ, ∀ n ∈ positions (U1 β (ιInf X.T)), N₀ ≤ n :=
  Sec5B.lowerBd_U1_inf' hy X β

/-- Lemma `lem:surj` (`λ = 0`) at `y = 0` for `U = U_1(β)`: `dim ker(T|_U) = (w/e)·k`,
`w = b - a`. -/
theorem finrank_kerT_inf (hy : y.IsTypeF a b a' b' e) (X : XSide y a b a' b') (β : ℂ)
    (I : Finset ℕ) (hI : IsClassSet (U1 β (ιInf X.T)) e I) :
    e * Module.finrank ℂ (kerT β (ιInf X.T)) = (b - a) * I.card :=
  Sec5B.finrank_kerT_inf' hy X β I hI

end DC1.ThmX
