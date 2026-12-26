import DC1.Sec5B.U2

/-!
# Lemma `lem:high` for `U_2(β)` at `t = 0` in `𝒞`: `exists_classSet_U2'`

Statement of `DC1.HalfInt.exists_classSet_U2` (`DC1/HalfInt/IndicialExt.lean`).
-/

noncomputable section

namespace DC1.Sec5B

open DC1 DC1.HalfInt AlgebraicAnalysis OreLocalization Polynomial

attribute [local instance 10000] Found.ringD

/-- The value group at `t = 0` for any subring of operators containing `P, Q` and the constants
(node VG). -/
theorem vg_subring (x : CElt) {Pt Qt : Rt} (hP : ιR Pt = x.P) (hQ : ιR Qt = x.Q) {e : ℕ}
    (hvg : x.valueGroup = AddSubgroup.zmultiples (e : ℤ)) (S : Subring Rt) (hPS : Pt ∈ S)
    (hQS : Qt ∈ S) (hc : ∀ r, cR r ∈ S) :
    (e : ℤ) ∈ AddSubgroup.closure (lowShift '' {Z | Z ∈ S ∧ Z ≠ 0}) := by
  have he : (e : ℤ) ∈ x.valueGroup := by rw [hvg]; exact AddSubgroup.mem_zmultiples _
  have h1 := closure_E_le x lowShift (fun L M hL hM => lowShift_mul L M hL hM) he
  refine (AddSubgroup.closure_le _).2 ?_ h1
  rintro _ ⟨b, ⟨hb, hb0⟩, rfl⟩
  obtain ⟨Z, hZ, rfl⟩ := bsub_lift x hP hQ S hPS hQS hc b hb
  have hZ0 : Z ≠ 0 := by rintro rfl; exact hb0 (map_zero _)
  exact AddSubgroup.subset_closure ⟨Z, ⟨hZ, hZ0⟩, (ν0D_ιR hZ0).symm⟩

variable {x : CElt} {Pt Qt : Rt} {w e : ℕ}

/-- Lemma `lem:high` (with Remark `rem:highproof`) for `U = U_2(β)`.
(Statement of `DC1.HalfInt.exists_classSet_U2`.) -/
theorem exists_classSet_U2' (h : At0 x Pt Qt w e) (β : ℂ) :
    ∃ I : Finset ℕ, IsClassSet (U2 β Pt) e I ∧ (U2 β Pt ≠ ⊥ → I.Nonempty) := by
  have hPQ := comm_of_ιR x h.hP h.hQ
  obtain ⟨N₀, hN₀⟩ := lowerBd_U1 (β := β) h.wpos h.low
  exact exists_classSetU h.wpos h.low P_mem_StabU2 hPQ (Q_mem_StabU2 hPQ)
    ⟨N₀, fun u hu => hN₀ u (U2_le_U1' β Pt hu)⟩ h.epos
    (vg_subring x h.hP h.hQ h.vg _ P_mem_StabU2 (Q_mem_StabU2 hPQ) (fun r => cR_mem_StabU2 r))

end DC1.Sec5B
