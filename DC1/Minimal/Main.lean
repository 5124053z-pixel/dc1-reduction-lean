import DC1.Found.API
import DC1.Minimal.Valuation

noncomputable section

namespace DC1

/-- Minimal elements exist (Lemmas `C:lem:finite`, `C:lem:K3`). -/
theorem exists_minimal (x : CElt) : ∃ m : CElt, m.IsMinimal := by
  -- `key` with second coordinate in `ℕ` (it is `≥ 0`, `CElt.vD_add_nonneg`).
  let f : CElt → ℕ ×ₗ ℕ := fun c => toLex (c.N, (vD 1 1 c.P + vD 1 1 c.Q).toNat)
  obtain ⟨m, -, hm⟩ := (InvImage.wf f wellFounded_lt).has_min Set.univ ⟨x, trivial⟩
  refine ⟨m, fun y => ?_⟩
  have h : f m ≤ f y := not_lt.mp (hm y trivial)
  have hm0 := CElt.vD_add_nonneg 1 1 m
  have hy0 := CElt.vD_add_nonneg 1 1 y
  simp only [f, Prod.Lex.toLex_le_toLex] at h
  unfold CElt.key
  rw [Prod.Lex.toLex_le_toLex]
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, by omega⟩

end DC1
