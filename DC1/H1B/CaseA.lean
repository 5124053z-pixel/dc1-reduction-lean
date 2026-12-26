import DC1.H1B.Nodes

/-!
# `caseA_steps_core'` (same statement as `DC1.caseA_steps_core`, `DC1/H1/CaseA.lean`)

Assembly: Lemma G gives `G`; `ℓ ≥ 2` (`ell_two_le`); Steps 1–3 (`descent_steps123`) give
`T', V' ∈ ℂ(z)[∂_z]` with `z^* T' = g⁻¹Tg`, `z^* V' = g⁻¹Vg`; `[T', V'] = 1` by injectivity of `z^*`;
`X̄, Ȳ` = pull-backs along `ξ ↦ ξ^ℓ` are invariant under `ξ ↦ λξ`, `λ = e^{2πi/ℓ}`; the lattice
`𝓛` of `lattice_at_zero` satisfies `R_λ 𝓛 = 𝓛` by K2 (`DC1.Lattice.K2_eq`).
-/

noncomputable section

namespace DC1.H1B

open DC1 DC1.H1Poly Polynomial HalfInt

local notation "ι" => algebraMap ℂ[X] Kt

/-- The span of `ξ^n`, `-M ≤ n < M`. -/
def Gsp (M : ℕ) : Submodule ℂ LS :=
  Submodule.span ℂ (Set.range fun n : Finset.Ico (-(M : ℤ)) M => HahnSeries.single (n : ℤ) (1 : ℂ))

instance (M : ℕ) : FiniteDimensional ℂ (Gsp M) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem ball_le_sup (M : ℕ) : ballLS (-(M : ℤ)) ≤ ballLS M ⊔ Gsp M := by
  intro w hw
  have ht : truncLS M w ∈ Gsp M := by
    have e : truncLS M w = ∑ n : Finset.Ico (-(M : ℤ)) M, w.coeff n • HahnSeries.single (n : ℤ) (1 : ℂ) := by
      ext m
      rw [truncLS_coeff, HahnSeries.coeff_sum]
      simp only [HahnSeries.coeff_smul, HahnSeries.coeff_single, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      by_cases hm : -(M : ℤ) ≤ m ∧ m < M
      · rw [if_pos hm.2, Finset.sum_eq_single ⟨m, Finset.mem_Ico.2 hm⟩]
        · simp
        · intro b _ hb
          rw [if_neg]
          intro h; apply hb; ext; exact h.symm
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · split_ifs with h1
          · exact hw m (by omega)
          · rfl
        · intro b _
          rw [if_neg]
          intro h
          have := Finset.mem_Ico.1 b.2
          apply hm; rw [h]; exact this
    rw [e]
    exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  have : w = (w - truncLS M w) + truncLS M w := by abel
  rw [this]
  exact Submodule.add_mem_sup (sub_truncLS_mem M w) ht

theorem scaleLS_scaleLS {l m : ℂ} (u : LS) : scaleLS l (scaleLS m u) = scaleLS (l * m) u := by
  ext n; simp only [scaleLS_coeff, mul_zpow]; ring

/-- K2 makes a stable lattice `R_λ`-stable. -/
theorem lattice_rot_stable {l : ℂ} (hl : l ≠ 0) {Xb Yb : Rt} (hc : Xb * Yb - Yb * Xb = 1)
    (invX : ∀ j, rotK l hl ((coeffs Xb).coeff j) = l ^ j • (coeffs Xb).coeff j)
    (invY : ∀ j, rotK l hl ((coeffs Yb).coeff j) = l ^ j • (coeffs Yb).coeff j)
    (L : Submodule ℂ LS) (M : ℕ) (lo : ballLS M ≤ L) (hi : L ≤ ballLS (-(M : ℤ)))
    (stX : ∀ u ∈ L, actL Xb u ∈ L) (stY : ∀ u ∈ L, actL Yb u ∈ L) :
    ∀ u ∈ L, scaleLS l u ∈ L := by
  set L₂ := L.map (scaleLS l)
  have st₂ : ∀ (Z : Rt), (∀ j, rotK l hl ((coeffs Z).coeff j) = l ^ j • (coeffs Z).coeff j) →
      (∀ u ∈ L, actL Z u ∈ L) → ∀ u ∈ L₂, actL Z u ∈ L₂ := by
    intro Z hZ hst u hu
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hu
    rw [← H1Band.scaleLS_actL l hl Z hZ]
    exact Submodule.mem_map_of_mem (hst v hv)
  have hball : ∀ w ∈ ballLS M, w ∈ L₂ := by
    intro w hw
    refine Submodule.mem_map.2 ⟨scaleLS l⁻¹ w, lo (scaleLS_mem_ballLS _ hw), ?_⟩
    rw [scaleLS_scaleLS, mul_inv_cancel₀ hl]
    ext n; simp [scaleLS_coeff]
  have h2 : L₂ ≤ ballLS (-(M : ℤ)) := by
    rintro _ ⟨v, hv, rfl⟩; exact scaleLS_mem_ballLS _ (hi hv)
  have heq := Lattice.K2_eq (actL Xb) (actL Yb) (H1Band.actL_comm hc) L L₂ (Gsp M) (Gsp M)
    stX stY (st₂ Xb invX stX) (st₂ Yb invY stY)
    (h2.trans ((ball_le_sup M).trans (sup_le_sup_right lo _)))
    (hi.trans ((ball_le_sup M).trans (sup_le_sup_right hball _)))
  intro u hu
  rw [heq]
  exact Submodule.mem_map_of_mem hu

theorem dKt_X_pow {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : dKt (ι Polynomial.X ^ ℓ) ≠ 0 := by
  rw [Derivation.leibniz_pow, dKt_poly, derivative_X, map_one, smul_eq_mul, mul_one, nsmul_eq_mul]
  exact mul_ne_zero (by exact_mod_cast (show ℓ ≠ 0 by omega))
    (pow_ne_zero _ (Found.algebraMap_ne_zero X_ne_zero))

/-- **Steps 1–3 of `roots:thm:A`** + lattice at `g₀` + Step 4 (same statement as
`DC1.caseA_steps_core`). -/
theorem caseA_steps_core' (hcov : H1Cover.CoverGm) (y : CElt) (a b a' b' e : ℕ)
    (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) (X : XSide y a b a' b') (hη : Heta X.phiHat e)
    (h2 : 2 ≤ nRoots X.σ) (he : nRoots X.σ ≤ e) :
    ∃ (ℓ : ℕ) (l : ℂ), 2 ≤ ℓ ∧ IsPrimitiveRoot l ℓ ∧ Nonempty (TwLat l) := by
  have hy' := hy
  obtain ⟨-, Pt, Qt, -, -, -, -, ha0, hab, -, -, -, -, he2, -, -⟩ := hy'
  have hb : b = a * (e + 1) := H1Poly.b_eq_of_H1 hab hH
  obtain ⟨G, hG⟩ := lemG X.T X.V a X.σ ha0 X.ordT X.lcT X.comm
  have hσdeg : X.σ.natDegree = a * (e + 1) := X.degσ.trans hb
  have hσ : X.σ ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hσdeg
    have : 0 < a * (e + 1) := Nat.mul_pos ha0 (by omega)
    omega
  set ℓ := ell X.σ a with hℓdef
  have hℓ2 : 2 ≤ ℓ := ell_two_le ha0 hσdeg (by omega) hG h2
  have hz := dKt_zfun_ne_zero ha0 hσ hG
  obtain ⟨T', V', hT', hV'⟩ := descent_steps123 hcov y a b a' b' e hy hH X hη h2 he G hG hz
  -- `[T', V'] = 1`
  have hcomm : T' * V' - V' * T' = 1 := by
    apply zPull_injective hz
    rw [map_sub, map_mul, map_mul, hT', hV', ← map_mul, ← map_mul, ← map_sub, X.comm, map_one,
      map_one]
  have hx : dKt (ι Polynomial.X ^ ℓ) ≠ 0 := dKt_X_pow (by omega)
  obtain ⟨L, M, lo, hi, stX, stY⟩ :=
    lattice_at_zero y a b a' b' e hy hH X hη h2 he G hG hz T' V' hT' hV' hx
  -- the root of unity
  have hℓ0 : ℓ ≠ 0 := by omega
  set l : ℂ := Complex.exp (2 * Real.pi * Complex.I / ℓ)
  have hl : IsPrimitiveRoot l ℓ := Complex.isPrimitiveRoot_exp ℓ hℓ0
  have hl0 : l ≠ 0 := hl.ne_zero hℓ0
  set Xb := zPull (ι Polynomial.X ^ ℓ) hx T'
  set Yb := zPull (ι Polynomial.X ^ ℓ) hx V'
  have invX := rot_inv_of_fixed l hl0 (rotR_zPull_pow hx l hl0 hl.pow_eq_one T')
  have invY := rot_inv_of_fixed l hl0 (rotR_zPull_pow hx l hl0 hl.pow_eq_one V')
  have hc : Xb * Yb - Yb * Xb = 1 := by
    simp only [Xb, Yb]; rw [← map_mul, ← map_mul, ← map_sub, hcomm, map_one]
  exact ⟨ℓ, l, hℓ2, hl, ⟨⟨hl0, Xb, Yb, hc, invX, invY, L, M, lo, hi, stX, stY,
    lattice_rot_stable hl0 hc invX invY L M lo hi stX stY⟩⟩⟩

end DC1.H1B
