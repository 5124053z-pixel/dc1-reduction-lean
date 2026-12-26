import DC1.H1C.Renorm
import DC1.H1B.AtZeroMain

/-!
# `renorm_K5'`: K5 at the points `x_*` with `σ(x_*) ≠ 0`

`W = Wsp I` gives a stable lattice of `T(x + g)` (`lattice_at`); `K5_res` gives
`r(x + g) ∈ u⁻¹ℂ[[u]]` with `Res r = a μ σ(g)`, `μ ∈ ℤ`; so `μ₀(x + g) = -r/(aσ) = -μ u⁻¹ + ℂ[[u]]`.
-/

noncomputable section

namespace DC1.H1C

open DC1 DC1.HalfInt DC1.H1Band DC1.H1B AlgebraicAnalysis Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

/-- The Laurent expansion of `μ₀ = -r/(aσ)` at `g` from the K5 data. -/
theorem muZero_at {y : CElt} {a b a' b' : ℕ} (X : XSide y a b a' b') (ha : 1 ≤ a) (g : ℂ)
    (hσ : X.σ.eval g ≠ 0)
    (hc : lser ((coeffs (transR g X.T)).coeff (a - 1)) ∈ ballLS (-1)) {μ : ℤ}
    (hμ : (lser ((coeffs (transR g X.T)).coeff (a - 1))).coeff (-1) =
      a * μ * (lser (ι (X.σ.comp (Polynomial.X + C g)))).coeff 0) :
    lser (transK g (muZero X)) - HahnSeries.single (-1) (-(μ : ℂ)) ∈ ballLS 0 := by
  set S := lser (ι (X.σ.comp (Polynomial.X + C g)))
  have hS := lser_ι_isU0 hσ
  set X1 := lser ((coeffs (transR g X.T)).coeff (a - 1))
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hform : lser (transK g (muZero X)) = -(X1 * ((a : LS))⁻¹ * S⁻¹) := by
    simp only [muZero, X1, S, map_neg, map_div₀, map_mul, map_natCast, transK_ι, coeff_transR]
    ring
  have hK : ((a : LS))⁻¹ = HahnSeries.C ((a : ℂ)⁻¹) := by rw [natCast_LS, map_inv₀]
  have hKS : HahnSeries.C ((a : ℂ)⁻¹) * S⁻¹ ∈ ballLS 0 := by
    have := mul_mem_ballLS (C_mem_ballLS ((a : ℂ)⁻¹)) hS.inv.1; rwa [add_zero] at this
  have hKS0 : (HahnSeries.C ((a : ℂ)⁻¹) * S⁻¹).coeff 0 = (a : ℂ)⁻¹ * (S.coeff 0)⁻¹ := by
    rw [IsU0.coeff_mul (C_mem_ballLS _) hS.inv.1, hS.inv_coeff, HahnSeries.C_apply,
      HahnSeries.coeff_single, if_pos rfl]
  have hA : X1 * (HahnSeries.C ((a : ℂ)⁻¹) * S⁻¹) ∈ ballLS (-1) := by
    have := mul_mem_ballLS hc hKS; rwa [add_zero] at this
  have hAc : (X1 * (HahnSeries.C ((a : ℂ)⁻¹) * S⁻¹)).coeff (-1) = (μ : ℂ) := by
    rw [show (-1 : ℤ) = -1 + 0 by ring, coeff_mul_ball hc hKS, hKS0, hμ]
    have h2 : S.coeff 0 ≠ 0 := hS.2
    field_simp
  have hsg : HahnSeries.single (-1) (μ : ℂ) - X1 * (HahnSeries.C ((a : ℂ)⁻¹) * S⁻¹) ∈ ballLS 0 := by
    have h1 : HahnSeries.single (-1) (μ : ℂ) - X1 * (HahnSeries.C ((a : ℂ)⁻¹) * S⁻¹) ∈ ballLS (-1) :=
      (ballLS (-1)).sub_mem (single_mem_ballLS le_rfl _) hA
    have := mem_ballLS_succ h1 (by
      rw [HahnSeries.coeff_sub, hAc, HahnSeries.coeff_single, if_pos rfl, sub_self])
    simpa using this
  rw [hform, hK]
  have e : -(X1 * HahnSeries.C ((a : ℂ)⁻¹) * S⁻¹) - HahnSeries.single (-1) (-(μ : ℂ)) =
      HahnSeries.single (-1) (μ : ℂ) - X1 * (HahnSeries.C ((a : ℂ)⁻¹) * S⁻¹) := by
    rw [show HahnSeries.single (-1) (-(μ : ℂ)) = -HahnSeries.single (-1) (μ : ℂ) by simp]
    ring
  rw [e]
  exact hsg

/-- **Sub-node 2** (`DC1.H1C.renorm_K5`). -/
theorem renorm_K5' {y : CElt} {a b a' b' : ℕ} (X : XSide y a b a' b') (ha : 1 ≤ a) (g : ℂ)
    (hσg : X.σ.eval g ≠ 0) :
    ∃ k : ℤ, lser (transK g (muZero X)) - HahnSeries.single (-1) (k : ℂ) ∈ ballLS 0 := by
  obtain ⟨s, q, hs0, hq0, hs, hq⟩ := Wsp_sandwich X.z X.real
  obtain ⟨L, M, h1, h2, h3, -, -⟩ := lattice_at (Wsp X.z.I) s q hs0 hq0 hs hq X.T X.V
    (fun w hw => Aprime.act_mem_Wsp X.z X.hT hw) (fun w hw => DC1.H1C.act_mem_Wsp_Q X.z X.hV hw) g
  set Pg := transR g X.T
  have hordP : (coeffs Pg).natDegree = a := by
    show ordR Pg = a; rw [ordR_transR]; exact X.ordT
  have hleadP : (coeffs Pg).coeff a = ι (X.σ.comp (Polynomial.X + C g)) := by
    rw [coeff_transR, X.lcT, transK_ι]
  obtain ⟨hLB, μ, hμ⟩ := K5_res Pg ha hordP (by rw [hleadP]; exact lser_ι_isU0 hσg) L M h1 h2 h3
  have hc : lser ((coeffs Pg).coeff (a - 1)) ∈ ballLS (-1) := fun k hk =>
    hLB (a - 1) k (by push_cast [Nat.cast_sub ha]; omega)
  refine ⟨-μ, ?_⟩
  rw [Int.cast_neg]
  exact muZero_at X ha g hσg hc (by rw [hμ, hleadP])

end DC1.H1C
