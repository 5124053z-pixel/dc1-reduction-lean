import DC1.GGV.Main
import DC1.Reduction.Realise
import DC1.Reduction.K3
import DC1.Reduction.LemmaG
import DC1.Reduction.Translate
import DC1.Reduction.Normalise
import DC1.Reduction.Index
import DC1.Aprime.Main
import DC1.Reduction.Indicial

/-!
# Assembly of Theorem `C:thm:reduction` from the nodes (see `PLAN.md`, §0)
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial

theorem valueGroup_eq (y : CElt) : ∃ e : ℕ, y.valueGroup = AddSubgroup.zmultiples (e : ℤ) := by
  obtain ⟨g, hg⟩ := Int.subgroup_cyclic y.valueGroup
  exact ⟨g.natAbs, by rw [hg, ← AddSubgroup.zmultiples_eq_closure, Int.zmultiples_natAbs]⟩

theorem intDeg_algebraMap_asm (p : ℂ[X]) : intDeg (algebraMap ℂ[X] Kt p) = p.natDegree := by
  rw [intDeg, AlgEquiv.commutes, RatFunc.intDegree_polynomial]

theorem lead_eq_coeff {L : Rt} {b : ℕ} (h : ordR L = b) : (coeffs L).coeff b = lead L := by
  rw [lead, Polynomial.leadingCoeff, ← h]; rfl

theorem P_mem_E (y : CElt) : y.P ∈ y.E :=
  Subfield.subset_closure (Algebra.subset_adjoin (Set.mem_insert _ _))

theorem form_one_P (x : CElt) (ψ : A ≃ₐ[ℂ] A) : (x.form ψ 1).P = extAut ψ x.P := by
  simp

theorem form_one_Q (x : CElt) (ψ : A ≃ₐ[ℂ] A) : (x.form ψ 1).Q = extAut ψ x.Q := by
  simp

theorem comm_R {y : CElt} {P Q : Rt} (hP : ιR P = y.P) (hQ : ιR Q = y.Q) :
    P * Q - Q * P = 1 :=
  ιR_injective (by rw [map_sub, map_mul, map_mul, hP, hQ, map_one]; exact y.comm)

theorem ne_zero_R {y : CElt} {P : Rt} (hP : ιR P = y.P) : P ≠ 0 := by
  rintro rfl; exact y.P_ne_zero (by rw [← hP, map_zero])

theorem ne_zero_RQ {y : CElt} {Q : Rt} (hQ : ιR Q = y.Q) : Q ≠ 0 := by
  rintro rfl; exact y.Q_ne_zero (by rw [← hQ, map_zero])

theorem algebraMap_ℂ_Kt (c : ℂ) : algebraMap ℂ Kt c = algebraMap ℂ[X] Kt (Polynomial.C c) := by
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt]; rfl

theorem reduction_aux (x : CElt) (hx : x.IsMinimal) :
    ∃ (y : CElt) (a b a' b' e : ℕ), y.IsFormOf x ∧ y.IsTypeF a b a' b' e ∧ y.N = x.N := by
  -- 1. GGV
  obtain ⟨ψ, a, b, a', b', hSP, hSQ, ha, hab, ha', hrat⟩ := DC1.GGV.ggv_C' x hx
  set x₁ := x.form ψ 1 with hx₁
  -- 2. realisation
  obtain ⟨κ, hκ⟩ := exists_realised x₁
  set x₂ := x₁.form AlgEquiv.refl κ with hx₂
  obtain ⟨P₂, hP₂⟩ := endI_mem_range hκ x₂.P_mem
  obtain ⟨Q₂, hQ₂⟩ := endI_mem_range hκ x₂.Q_mem
  have hP₂0 := ne_zero_R hP₂
  have hQ₂0 := ne_zero_RQ hQ₂
  have hsP₂ : Subrect P₂ a b := by
    rw [subrect_iff_subrectD hP₂0, hP₂]
    exact (show SubrectD x₁.P a b by rw [form_one_P]; exact hSP).form κ x₁.P_ne_zero
  have hsQ₂ : Subrect Q₂ a' b' := by
    rw [subrect_iff_subrectD hQ₂0, hQ₂]
    exact (show SubrectD x₁.Q a' b' by rw [form_one_Q]; exact hSQ).form κ x₁.Q_ne_zero
  have hc₂ := comm_R hP₂ hQ₂
  -- 3. K3, Lemma G, single root
  obtain ⟨p, hp⟩ := K3_lead x₂ hκ P₂ (hP₂ ▸ x₂.P_mem) hP₂0
  have hord₂ : ordR P₂ = b := hsP₂.1
  have hpdeg : p.natDegree = a := by
    have h3 := hsP₂.2.2.1
    rw [lead_eq_coeff hord₂, hp, intDeg_algebraMap_asm] at h3
    exact_mod_cast h3
  obtain ⟨G, hG⟩ := lemmaG_exists P₂ Q₂ hc₂ (by omega) p hp
  rw [hord₂] at hG
  obtain ⟨c, r, hc, hpr⟩ := single_root b p G (by omega) (by omega) hG
  rw [hpdeg] at hpr
  -- 4. translation
  set x₃ := x₂.form (translate r) 1 with hx₃
  have hreal₃ : x₃.Realised := realised_translate r hκ
  set P₃ := transR r P₂
  set Q₃ := transR r Q₂
  have hP₃ : ιR P₃ = x₃.P := by rw [form_one_P, ← hP₂, extAut_translate_ιR]
  have hQ₃ : ιR Q₃ = x₃.Q := by rw [form_one_Q, ← hQ₂, extAut_translate_ιR]
  have hsP₃ : Subrect P₃ a b := subrect_transR r hsP₂
  have hsQ₃ : Subrect Q₃ a' b' := subrect_transR r hsQ₂
  have hlead₃ : lead P₃ = algebraMap ℂ[X] Kt (Polynomial.C c * Polynomial.X ^ a) := by
    rw [lead_transR, hp, transK_algebraMap, hpr]
    simp [Polynomial.mul_comp]
  have hP₃0 := ne_zero_R hP₃
  have hQ₃0 := ne_zero_RQ hQ₃
  -- 5. normalisation
  obtain ⟨k, hk⟩ := exists_indexZero hreal₃
  set h := tK ^ k
  have hh : h ≠ 0 := tK_zpow_ne_zero k
  set x₄ := x₃.form AlgEquiv.refl (hUnit h hh) with hx₄
  have hreal₄ : x₄.Realised := realised_hUnit hreal₃ h hh
  set P₄ := ncR h * P₃ * ncR h⁻¹
  set Q₄ := ncR h * Q₃ * ncR h⁻¹
  have hP₄ : ιR P₄ = x₄.P := by
    rw [← form_hUnit_ιR h hh P₃, hP₃]; rfl
  have hQ₄ : ιR Q₄ = x₄.Q := by
    rw [← form_hUnit_ιR h hh Q₃, hQ₃]; rfl
  have hP₄0 := ne_zero_R hP₄
  have hQ₄0 := ne_zero_RQ hQ₄
  have hsP₄ : Subrect P₄ a b := by
    rw [subrect_iff_subrectD hP₄0, ← form_hUnit_ιR h hh P₃]
    exact ((subrect_iff_subrectD hP₃0 a b).1 hsP₃).form _ (ιR_ne_zero hP₃0)
  have hsQ₄ : Subrect Q₄ a' b' := by
    rw [subrect_iff_subrectD hQ₄0, ← form_hUnit_ιR h hh Q₃]
    exact ((subrect_iff_subrectD hQ₃0 a' b').1 hsQ₃).form _ (ιR_ne_zero hQ₃0)
  have hlead₄ : lead P₄ = algebraMap ℂ[X] Kt (Polynomial.C c * Polynomial.X ^ a) := by
    rw [lead_conj hh hP₃0, hlead₃]
  have hordP₄ : ordR P₄ = b := hsP₄.1
  have hordQ₄ : ordR Q₄ = b' := hsQ₄.1
  -- 6. Theorem A′ for `P` and `Q` at `0`
  have hlt : ord0 (lead P₄) < ordR P₄ := by
    rw [hlead₄, ord0_monomial c hc, hordP₄]; exact_mod_cast hab
  obtain ⟨w, hw1, hreg, hw⟩ := aprime_C' x₄ hreal₄ P₄ hP₄ hlt
  rw [hlead₄, ord0_monomial c hc, hordP₄] at hw
  have hwb : w = (b : ℤ) - a := by omega
  have hc₄ := comm_R hP₄ hQ₄
  obtain ⟨μ, hμ, hprop⟩ := propor P₄ Q₄ hc₄ (by rw [hordP₄]; omega)
  have hμ0 : algebraMap ℂ Kt μ ≠ 0 := by
    rw [algebraMap_ℂ_Kt]
    simpa using (IsFractionRing.injective ℂ[X] Kt).ne (Polynomial.C_ne_zero.2 hμ)
  have hoQ : ord0 (lead Q₄) = a' := by
    have e := congrArg ord0 hprop
    rw [ord0_pow (lead_ne_zero hP₄0), ord0_mul hμ0 (pow_ne_zero _ (lead_ne_zero hQ₄0)),
      ord0_pow (lead_ne_zero hQ₄0), algebraMap_ℂ_Kt, ord0_C, hlead₄, ord0_monomial c hc,
      hordP₄, hordQ₄] at e
    have hb : (0 : ℤ) < b := by exact_mod_cast (show 0 < b by omega)
    have e2 : (b : ℤ) * ord0 (lead Q₄) = b * a' := by
      have : (a : ℤ) * b' = a' * b := by exact_mod_cast hrat
      linarith
    exact (mul_left_cancel₀ (ne_of_gt hb) e2)
  have hltQ : ord0 (lead Q₄) < ordR Q₄ := by
    rw [hoQ, hordQ₄]
    have : a' * b < b' * b := by
      calc a' * b = a * b' := hrat.symm
        _ < b * b' := Nat.mul_lt_mul_of_pos_right hab (by
          rcases Nat.eq_zero_or_pos b' with h0 | h0
          · rw [h0] at hrat; simp at hrat; omega
          · exact h0)
        _ = b' * b := Nat.mul_comm _ _
    exact_mod_cast Nat.lt_of_mul_lt_mul_right this
  obtain ⟨w', -, hregQ, -⟩ := aprime_C' x₄.swap (x₄.swap_realised hreal₄) Q₄ hQ₄ hltQ
  -- 7. the value group
  obtain ⟨e, he⟩ := valueGroup_eq x₄
  have hν : ν0D x₄.P = -w := by rw [← hP₄, ν0D_ιR hP₄0, lowShift_of_has hreg.1]
  have hmem : -w ∈ x₄.valueGroup :=
    AddSubgroup.subset_closure ⟨x₄.P, ⟨P_mem_E x₄, x₄.P_ne_zero⟩, hν⟩
  rw [he, Int.mem_zmultiples_iff] at hmem
  have he0 : e ≠ 0 := by
    rintro rfl; simp at hmem; omega
  have he1 : e ≠ 1 := by
    rintro rfl
    have htop : x₄.valueGroup = ⊤ := by
      rw [he, AddSubgroup.zmultiples_eq_closure]; simp
    have := e1_C x₄ hreal₄ P₄ hP₄ w hw1 hreg htop
    rw [hordP₄] at this
    have : (0 : ℤ) < a := by exact_mod_cast ha
    omega
  -- 8. conclusion
  refine ⟨x₄, a, b, a', b', e, ?_, ⟨hreal₄, P₄, Q₄, hP₄, hQ₄, hsP₄, hsQ₄, ha, hab, hrat,
    ⟨c, hc, ?_⟩, hwb ▸ hreg, ⟨w', hregQ⟩, by omega, he, hk⟩, ?_⟩
  · exact (x₃.form_isFormOf _ _).trans ((x₂.form_isFormOf _ _).trans
      ((x₁.form_isFormOf _ _).trans (x.form_isFormOf _ _)))
  · rw [lead_eq_coeff hordP₄, hlead₄, AlgEquiv.commutes, map_mul, map_pow, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X]
  · rw [hx₄, form_N, hx₃, form_N, hx₂, form_N, hx₁, form_N]

end DC1
