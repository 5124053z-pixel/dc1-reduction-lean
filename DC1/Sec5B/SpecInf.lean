import DC1.Sec5B.Spec0
import DC1.Reduction.Forms
import DC1.H1.Defs

/-!
# §5 at `y = 0` on the `x`-side (`e3:lem:transport`(b), `C:lem:transportk`)

For the `x`-side realisation `X` of a type-(F) element `y`, transported to `t = 0` by `ιInf`
(`M = ιInf T`, `M' = ιInf V`, `[M, M'] = 1`, lowest shift `-w`, `w = b - a`):
* the value group at `y = 0` is `eℤ` (`e3:lem:transport`(a)): for `b ∈ B_y ∖ 0`,
  `ν∞(κ 𝓕(b) κ⁻¹) = ν₀(b)` (`extendD_fourierX`, `ext_conj`), `κ 𝓕(B_y) κ⁻¹ = B_z`, and
  `ν∞ = ν₀ ∘ ιInf` on `ℂ(x)[∂_x]` (`hasLowestShift_ιInf`); with node VG this gives the hypothesis
  of `DC1/Sec5B/General.lean` for `M`;
* hence `classSet_U1_inf'`, `lowerBd_U1_inf'`, `finrank_kerT_inf'` (the nodes E1–E3 of
  `DC1/ThmX/Nodes.lean`).
-/

noncomputable section

namespace DC1.Sec5B

open DC1 DC1.HalfInt DC1.ThmX AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization
  Polynomial

attribute [local instance 10000] Found.ringD

variable {y : CElt} {a b a' b' e : ℕ}

theorem xside_psi (X : XSide y a b a' b') : X.ψ = fourierX := by
  apply AlgEquiv.coe_algHom_injective
  apply algHom_ext_A
  · show X.ψ tA = fourierX tA; rw [X.ψ_t, fourierX_tA]
  · show X.ψ dA = fourierX dA; rw [X.ψ_d, fourierX_dA]

theorem ιInf_cR (r : ℂ) : ιInf (cR r) = cR r := by
  rw [cR, ιInf_coeff, invK_poly, φ0, coe_eval₂RingHom, eval₂_C, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]

theorem lowShiftInf_mul' : ∀ L M : Rt, L ≠ 0 → M ≠ 0 → lowShiftInf (L * M) = lowShiftInf L + lowShiftInf M :=
  fun L M hL hM => lowShiftInf_mul L M hL hM

theorem xside_comm (X : XSide y a b a' b') : ιInf X.T * ιInf X.V - ιInf X.V * ιInf X.T = 1 := by
  have := comm_of_ιR X.z X.hT X.hV
  rw [← map_mul, ← map_mul, ← map_sub, this, map_one]

theorem xside_low (X : XSide y a b a' b') (hab : a < b) :
    HasLowestShift (ιInf X.T) (-((b - a : ℕ) : ℤ)) := by
  have h := (hasLowestShift_ιInf X.lowT.1).1
  rwa [show ((b : ℤ) - a) = ((b - a : ℕ) : ℤ) by push_cast [hab.le]; ring] at h

/-- The value group at `y = 0` (`e3:lem:transport`(a)) in the form needed for `lem:high`. -/
theorem xside_vg (hy : y.IsTypeF a b a' b' e) (X : XSide y a b a' b') (β : ℂ) :
    (e : ℤ) ∈ AddSubgroup.closure (lowShift '' {Z | Z ∈ Stab β (ιInf X.T) ∧ Z ≠ 0}) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hvg, -⟩ := id hy
  have he : (e : ℤ) ∈ y.valueGroup := by rw [hvg]; exact AddSubgroup.mem_zmultiples _
  have h1 := closure_E_le y lowShift (fun L M hL hM => lowShift_mul L M hL hM) he
  refine (AddSubgroup.closure_le _).2 ?_ h1
  rintro _ ⟨c, ⟨hc, hc0⟩, rfl⟩
  -- `c ↦ κ 𝓕(c) κ⁻¹ ∈ B_z`
  set c' := formAlg X.ψ X.κ c with hc'def
  have hc' : c' ∈ Bsub X.z.P X.z.Q := by
    have hPz : X.z.P = formAlg X.ψ X.κ y.P := X.hP
    have hQz : X.z.Q = formAlg X.ψ X.κ y.Q := X.hQ
    rw [hPz, hQz, bsub_map]
    exact ⟨c, hc, rfl⟩
  have hψc0 : extAut X.ψ c ≠ 0 := fun h => hc0 ((extAut_bijective X.ψ).1 (by rw [h, map_zero]))
  have hc'0 : c' ≠ 0 := by
    rw [hc'def, formAlg_apply]
    exact mul_ne_zero (mul_ne_zero X.κ.ne_zero hψc0) (X.κ⁻¹).ne_zero
  have hval : ν0D c = extendD lowShiftInf c' := by
    rw [hc'def, formAlg_apply, ext_conj lowShiftInf lowShiftInf_mul' X.κ hψc0, xside_psi X,
      extendD_fourierX hc0]
    rfl
  -- lift `c'` to `Z ∈ ℂ(x)[∂_x]` with `ιInf Z` preserving `U_1(β)`
  let S : Subring Rt := (Stab β (ιInf X.T)).comap ιInf
  obtain ⟨Z, hZ, hZc⟩ := bsub_lift X.z X.hT X.hV S (show ιInf X.T ∈ Stab β (ιInf X.T) from P_mem_Stab)
    (show ιInf X.V ∈ Stab β (ιInf X.T) from Q_mem_Stab (xside_comm X))
    (fun r => show ιInf (cR r) ∈ Stab β (ιInf X.T) by rw [ιInf_cR]; exact cR_mem_Stab r) c' hc'
  have hZ0 : Z ≠ 0 := by rintro rfl; rw [map_zero] at hZc; exact hc'0 hZc.symm
  have hlowZ := (hasLowestShift_ιInf (lowShiftInf_spec hZ0)).1
  have hιZ0 : ιInf Z ≠ 0 := by
    rintro h; apply hlowZ.1; rw [h]; unfold shiftPoly coeffs; simp
  refine AddSubgroup.subset_closure ⟨ιInf Z, ⟨hZ, hιZ0⟩, ?_⟩
  show lowShift (ιInf Z) = ν0D c
  rw [hval, ← hZc, ext_ιR lowShiftInf lowShiftInf_mul' hZ0, lowShift_of_has hlowZ]

theorem xside_dvd (hy : y.IsTypeF a b a' b' e) : e ∣ b - a := by
  obtain ⟨-, Pt, Qt, hP, -, -, -, -, hab, -, -, hreg, -, -, hvg, -⟩ := id hy
  have hlow := hreg.1
  rw [show -((b : ℤ) - a) = -((b - a : ℕ) : ℤ) by push_cast [hab.le]; ring] at hlow
  exact dvd_of_vg y hP hvg hlow

/-- E1 (`lem:high` at `y = 0`). -/
theorem classSet_U1_inf' (hy : y.IsTypeF a b a' b' e) (X : XSide y a b a' b') (β : ℂ) :
    ∃ I : Finset ℕ, IsClassSet (U1 β (ιInf X.T)) e I ∧ (U1 β (ιInf X.T) ≠ ⊥ → I.Nonempty) := by
  obtain ⟨-, -, -, -, -, -, -, -, hab, -, -, -, -, he2, -, -⟩ := id hy
  exact exists_classSet_gen (xside_comm X) (by omega) (xside_low X hab) (by omega)
    (xside_vg hy X β)

/-- E2 (`lem:S` at `y = 0`). -/
theorem lowerBd_U1_inf' (hy : y.IsTypeF a b a' b' e) (X : XSide y a b a' b') (β : ℂ) :
    ∃ N₀ : ℤ, ∀ n ∈ positions (U1 β (ιInf X.T)), N₀ ≤ n := by
  obtain ⟨-, -, -, -, -, -, -, -, hab, -, -, -, -, -, -, -⟩ := id hy
  obtain ⟨N₀, hN₀⟩ := lowerBd_U1 (β := β) (show 0 < b - a by omega) (xside_low X hab)
  refine ⟨N₀, fun n ⟨u, hu, hu0, hn⟩ => ?_⟩
  rw [← hn]
  by_contra h; push Not at h
  exact (fun h0 => hu0 (HahnSeries.coeff_order_eq_zero.1 h0)) (hN₀ u hu _ h)

/-- E3 (`lem:surj`, `λ = 0`, at `y = 0`). -/
theorem finrank_kerT_inf' (hy : y.IsTypeF a b a' b' e) (X : XSide y a b a' b') (β : ℂ)
    (I : Finset ℕ) (hI : IsClassSet (U1 β (ιInf X.T)) e I) :
    e * Module.finrank ℂ (kerT β (ιInf X.T)) = (b - a) * I.card := by
  obtain ⟨-, -, -, -, -, -, -, -, hab, -, -, -, -, he2, -, -⟩ := id hy
  exact finrank_kerT_gen (xside_comm X) (by omega) (xside_low X hab) (by omega) (xside_dvd hy) I hI

end DC1.Sec5B
