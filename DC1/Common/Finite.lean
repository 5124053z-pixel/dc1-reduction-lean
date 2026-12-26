import DC1.Found.API
import DC1.Common.FiniteCount

/-!
# Lemma `C:lem:finite`: `𝒟` is finite-dimensional over `E`, and `N ≥ 1`

Statement fixed by the coordinator (shared by several parts).
-/

noncomputable section

namespace DC1

/-- Lemma `C:lem:finite` (left): `𝒟` is finite-dimensional over `E = Frac B` (left multiplication). -/
theorem CElt.finiteDimensional (y : CElt) : FiniteDimensional y.E 𝒟 := by
  obtain ⟨d, hd, hdI⟩ := exists_left_denom_of_fg y.I y.frac.1
  obtain ⟨cP, hcP⟩ := endI_step hd hdI y.P_mem
  obtain ⟨cQ, hcQ⟩ := endI_step hd hdI y.Q_mem
  have H : ∀ s : Finset 𝒟, (LinearIndependent y.E fun i : s => (i : 𝒟)) →
      s.card ≤ (cP + cQ) ^ 2 := by
    intro s hs
    have := card_le_of_linIndep y hd hdI hcP hcQ _ hs
    simpa using this
  exact Module.rank_lt_aleph0_iff.mp
    (lt_of_le_of_lt (rank_le H) (Cardinal.natCast_lt_aleph0))

/-- `N(B) ≥ 1`. -/
theorem CElt.N_pos (y : CElt) : 0 < y.N := by
  have := y.finiteDimensional
  exact Module.finrank_pos (R := y.E) (M := 𝒟)

end DC1
