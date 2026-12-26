import DC1.ClassC

/-!
# The generators `t`, `∂` of `ℂ(t)[∂]`

Split out of `DC1/Found/API.lean` so that the proof files can use them.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial

/-- `t ∈ ℂ(t)[∂]`. -/
def tR : Rt := normalCoefficient oreD (algebraMap ℂ[X] Kt Polynomial.X)

/-- `∂ ∈ ℂ(t)[∂]`. -/
def dR : Rt := normalVariable oreD

end DC1
