import DC1.H1.Defs
import DC1.H1.Poly
import DC1.H1.Leaves
import DC1.Common.Finite
import DC1.Reduction.LemmaG
import DC1.HalfInt.XSide

/-!
# The main nodes of Corollary `C:cor:H1` (§§8–11 of `dc1_paper_C.tex`)

Each theorem below is one result of the paper, stated with the objects of `DC1/ClassC.lean` and
`DC1/H1/Defs.lean`. See `DC1/H1/PLAN.md` for the dependency tree below each node.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open scoped nonZeroDivisors

/-- `[T, V] = 1` in `ℂ(x)[∂_x]` for the x-side realisation. -/
theorem XSide.comm {y : CElt} {a b a' b' : ℕ} (X : XSide y a b a' b') :
    X.T * X.V - X.V * X.T = 1 := by
  apply ιR_injective
  rw [map_sub, map_mul, map_mul, map_one, X.hT, X.hV]
  exact X.z.comm

/-- **X0** (§`C:ssec:xside`, Lemma `C:lem:I12`): a type-(F) element has an x-side realisation
(Fourier automorphism, Lemma `C:lem:real` in `x`, (I1), (I2)). -/
theorem exists_xside (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e) :
    Nonempty (XSide y a b a' b') :=
  HalfInt.exists_xside' y a b a' b' e hy

/-- **G0** (Lemma `C:lem:G`, i.e. Lemma `lem:G` = GGV Thm 4.1 in direction `(0,1)`, for operators
with rational coefficients and polynomial leading coefficient): if `[T, V] = 1`, `ord T = n ≥ 1`
and the leading coefficient of `T` is the polynomial `σ`, there is `G ∈ ℂ[x]` with
`n σ G' - σ' G = n σ`. -/
theorem lemG (T V : Rt) (n : ℕ) (σ : ℂ[X]) (hn : 1 ≤ n) (hord : ordR T = n)
    (hlc : (coeffs T).coeff n = algebraMap ℂ[X] Kt σ) (hcomm : T * V - V * T = 1) :
    ∃ G : ℂ[X], H1Poly.LemGEq σ G n := by
  have hlead : lead T = algebraMap ℂ[X] Kt σ := by
    rw [lead, Polynomial.leadingCoeff, ← hlc, ← hord]; rfl
  obtain ⟨G, hG⟩ := lemmaG_exists T V hcomm (hord ▸ hn) σ hlead
  rw [hord] at hG
  exact ⟨G, hG⟩

end DC1
