import DC1.HalfInt.FourierLow

/-!
# §`C:ssec:xside`: the x-side realisation and Lemma `C:lem:I12` ((I1), (I2))

Paper `dc1_paper_C.tex` l. 2651–2682. The Fourier isomorphism of §`rot:ssec:not` is
`𝓕 : t ↦ -∂_x, ∂_t ↦ x`; with `DC1.fourier` (`t ↦ ∂, ∂ ↦ -t`) it is `fourier.symm`.

`exists_xside'` has exactly the statement of `DC1.exists_xside` (`DC1/H1/Nodes.lean`) and is
assembled from the nodes below. (Lemma `C:lem:halfint` itself does not use the x-side.)
-/

noncomputable section

namespace DC1.HalfInt

open DC1 AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open scoped nonZeroDivisors

/-! F1 `vD_fourierX` is in `DC1/HalfInt/FourierV.lean`, F2 `lowShiftInf_transport` in
`DC1/HalfInt/FourierLow.lean` (with `DC1/HalfInt/LowInf.lean`). -/

/-! ## The nodes -/

theorem conj_ne_zero (κ : 𝒟ˣ) {z : 𝒟} (hz : z ≠ 0) :
    (κ : 𝒟) * extAut fourierX z * (κ⁻¹ : 𝒟ˣ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero κ.ne_zero ((_root_.map_ne_zero _).2 hz)) (κ⁻¹).ne_zero

theorem ne_zero_of_conj (κ : 𝒟ˣ) {L L' : Rt} (hL : L ≠ 0)
    (hL' : ιR L' = κ * extAut fourierX (ιR L) * κ⁻¹) : L' ≠ 0 := by
  rintro rfl
  rw [map_zero] at hL'
  exact conj_ne_zero κ (ιR_ne_zero hL) hL'.symm

theorem vD_conj_fourierX (ρ σ : ℕ) (κ : 𝒟ˣ) {L L' : Rt} (hL : L ≠ 0)
    (hL' : ιR L' = κ * extAut fourierX (ιR L) * κ⁻¹) : vR ρ σ L' = vR σ ρ L := by
  have hL'0 := ne_zero_of_conj κ hL hL'
  rw [← vD_ιR ρ σ hL'0, hL', vD_conj ρ σ κ ((_root_.map_ne_zero _).2 (ιR_ne_zero hL)),
    vD_fourierX σ ρ (ιR_ne_zero hL), vD_ιR σ ρ hL]

/-- **X0a** (Lemma `C:lem:ops`(2) for `𝓕`, then Lemma `C:lem:real` on the x-side): the image of
`y` under `𝓕` has a realisation `κ`. -/
theorem xside_realise (y : CElt) : ∃ (κ : 𝒟ˣ) (z : CElt),
    (z.I : Set 𝒟) = (fun u => (κ : 𝒟) * extAut fourierX u) '' (y.I : Set 𝒟) ∧
    z.P = κ * extAut fourierX y.P * κ⁻¹ ∧ z.Q = κ * extAut fourierX y.Q * κ⁻¹ ∧ z.Realised := by
  obtain ⟨κ, hκ⟩ := exists_realised (y.form fourierX 1)
  refine ⟨κ, (y.form fourierX 1).form AlgEquiv.refl κ, ?_, ?_, ?_, hκ⟩
  · rw [CElt.form_I, CElt.form_I, Set.image_image]
    congr 1
    funext u
    simp [extAut_refl]
  · simp [extAut_refl]
  · simp [extAut_refl]

/-- **X0b** (Lemma `C:lem:real`, last sentence): for a realised element, `End(I) ⊂ ℂ(t)[∂]`. -/
theorem realised_endI_mem (z : CElt) (hz : z.Realised) (L : 𝒟) (hL : L ∈ EndI z.I) :
    ∃ L' : Rt, ιR L' = L :=
  endI_mem_range hz hL

/-- **X0c** = (I1) of Lemma `C:lem:I12`: if `L ∈ ℂ(t)[∂]` is subrectangular with corner `(a, b)`
and `L' ∈ End(z.I) ∩ ℂ(x)[∂_x]` is `κ 𝓕(L) κ⁻¹`, then `L'` has order `a` and its leading
coefficient is a polynomial of degree `b` (`𝓕` exchanges `v_{1,0}` and `v_{0,1}`, and `v_{N,1}`,
`v_{1,N}`; `v` is invariant under `Ad κ`; K3). -/
theorem xside_I1 (y z : CElt) (hz : z.Realised) (κ : 𝒟ˣ) (L L' : Rt) (a b : ℕ)
    (hLy : ιR L ∈ EndI y.I)
    (hsub : Subrect L a b) (hL'z : ιR L' ∈ EndI z.I)
    (hL' : ιR L' = κ * extAut fourierX (ιR L) * κ⁻¹) :
    ordR L' = a ∧ ∃ σ : ℂ[X], (coeffs L').coeff a = algebraMap ℂ[X] Kt σ ∧ σ.natDegree = b := by
  have hL0 : L ≠ 0 := ne_zero_of_coeffs hsub.2.1
  have hL'0 := ne_zero_of_conj κ hL0 hL'
  have hord : ordR L' = a := by
    have h := vD_conj_fourierX 0 1 κ hL0 hL'
    rw [vR_zero_one hL'0, vR_one_zero_of_subrect hsub] at h
    exact_mod_cast h
  refine ⟨hord, ?_⟩
  obtain ⟨p, hp⟩ := K3_lead z hz L' hL'z hL'0
  have hlead : (coeffs L').coeff a = algebraMap ℂ[X] Kt p := by
    rw [← hp, lead, Polynomial.leadingCoeff, ← hord]; rfl
  refine ⟨p, hlead, ?_⟩
  obtain ⟨N₀, hN₀⟩ := vR_one_N_large hL'0
  have h1 := hN₀ (max N₀ (b + 1)) (le_max_left _ _)
  rw [vD_conj_fourierX 1 _ κ hL0 hL', vR_N_one_of_subrect hsub _ (by omega), hord, hlead,
    intDeg_algebraMap'] at h1
  have : (p.natDegree : ℤ) = b := by linarith
  exact_mod_cast this

/-- **X0d** = (I2) of Lemma `C:lem:I12`: the lowest `y`-shift of `L'` at `x = ∞` is the lowest
shift `-w` of `L` at `t = 0` (F2); its coefficient `φ̃` has degree `a`, since the term `σ ∂_x^a`
contributes `coeffInf(σ, b) = lc(σ) ≠ 0` and lower-order terms have degree `< a`. -/
theorem xside_I2 (y z : CElt) (κ : 𝒟ˣ) (L L' : Rt) (a b : ℕ) (w : ℤ) (hw : w = (b : ℤ) - a)
    (hLy : ιR L ∈ EndI y.I) (hlow : HasLowestShift L (-w)) (hL'z : ιR L' ∈ EndI z.I)
    (hL' : ιR L' = κ * extAut fourierX (ιR L) * κ⁻¹) (hord : ordR L' = a) (σ : ℂ[X])
    (hσ : (coeffs L').coeff a = algebraMap ℂ[X] Kt σ) (hdeg : σ.natDegree = b) :
    HasLowestShiftInf L' (-w) ∧ (shiftPolyInf L' (-w)).natDegree = a := by
  refine ⟨lowShiftInf_transport κ L L' hL' _ hlow, ?_⟩
  have hL0 : L ≠ 0 := by
    rintro rfl; exact hlow.1 (by
      unfold shiftPoly; rw [coeffs_zero']; simp)
  have hL'0 := ne_zero_of_conj κ hL0 hL'
  have hc : coeffs L' ≠ 0 := Found.coeffs_ne_zero' hL'0
  have hlc : (coeffs L').coeff a ≠ 0 := by
    rw [← hord]; exact leadingCoeff_ne_zero.2 hc
  unfold shiftPolyInf
  apply natDegree_sum_desc
  · intro j hj
    have := le_natDegree_of_mem_supp j hj
    rw [ordR] at hord; omega
  · exact mem_support_iff.2 hlc
  · rw [hσ, show ((a : ℤ) - -w) = (σ.natDegree : ℤ) by rw [hdeg, hw]; ring, coeffInf_poly_top]
    exact leadingCoeff_ne_zero.2 (by
      rintro rfl; exact hlc (by rw [hσ, map_zero]))

/-- **X0e** (Lemma `lem:propor` and the full-degree condition; used in the proof of (I2) for `V`,
l. 2679–2681): in type (F), the lowest shift of `Q` at `0` is `-w'` with `w' = b' - a'`.
(`lem:propor` gives `ord₀ ℓ_{b'}(Q) = a'`; full degree means `ord₀ ℓ_{b'}(Q) = b' - w'`.) -/
theorem typeF_wQ (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e) (Qt : Rt)
    (hQ : ιR Qt = y.Q) (w' : ℤ) (hw' : RegSingFull Qt w') : w' = (b' : ℤ) - a' := by
  obtain ⟨-, Pt, Qt₀, hP, hQ₀, hsP, hsQ, ha, hab, hprop, ⟨C₀, hC₀, hlP⟩, -, -, -⟩ := hy
  have hQQ : Qt₀ = Qt := ιR_injective (hQ₀.trans hQ.symm)
  subst hQQ
  have hcomm : Pt * Qt₀ - Qt₀ * Pt = 1 :=
    ιR_injective (by rw [map_sub, map_mul, map_mul, hP, hQ₀, map_one, y.comm])
  have hbP : ordR Pt = b := hsP.1
  have hbQ : ordR Qt₀ = b' := hsQ.1
  obtain ⟨c, hc, hpr⟩ := propor Pt Qt₀ hcomm (by omega)
  -- `ord₀ ℓ_b(P) = a`
  have hleadP : lead Pt = algebraMap ℂ[X] Kt (Polynomial.C C₀ * Polynomial.X ^ a) := by
    apply toRat.injective
    rw [AlgEquiv.commutes, lead, Polynomial.leadingCoeff, show (coeffs Pt).natDegree = b from hbP,
      hlP, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hoP : ord0 (lead Pt) = a := by rw [hleadP, ord0_monomial C₀ hC₀ a]
  have hPne : lead Pt ≠ 0 := by
    rw [lead, Polynomial.leadingCoeff, show (coeffs Pt).natDegree = b from hbP]
    exact hsP.2.1
  have hQne : lead Qt₀ ≠ 0 := by
    rw [lead, Polynomial.leadingCoeff, show (coeffs Qt₀).natDegree = b' from hbQ]
    exact hsQ.2.1
  have hcK : algebraMap ℂ Kt c = algebraMap ℂ[X] Kt (Polynomial.C c) := by
    rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  have hcne : algebraMap ℂ Kt c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have hord := congrArg ord0 hpr
  rw [ord0_pow hPne, ord0_mul hcne (pow_ne_zero _ hQne), ord0_pow hQne, hcK, ord0_C, hoP,
    hbP, hbQ] at hord
  have hoQ : ord0 (lead Qt₀) = a' := by
    have hb0 : (0 : ℤ) < b := by omega
    have h2 : (b : ℤ) * ord0 (lead Qt₀) = b * a' := by
      have : ((a * b' : ℕ) : ℤ) = ((a' * b : ℕ) : ℤ) := by rw [hprop]
      push_cast at this; linarith
    exact (mul_left_cancel₀ hb0.ne' h2)
  -- full degree: `ord₀ ℓ_{b'}(Q) = b' - w'`
  obtain ⟨hlow, hdeg⟩ := hw'
  rw [hbQ] at hdeg
  have htop := coeff_top_ne_zero_of_natDegree (coeffs Qt₀).support
    (fun j => coeff0 ((coeffs Qt₀).coeff j) (-w' + j)) b'
    (fun j hj => by have := le_natDegree_of_mem_supp j hj; rw [ordR] at hbQ; omega)
    hlow.1 hdeg
  have hvan := Found.low_vanish hlow b'
  have hlQ : lead Qt₀ = (coeffs Qt₀).coeff b' := by
    rw [lead, Polynomial.leadingCoeff, show (coeffs Qt₀).natDegree = b' from hbQ]
  have hord0 : ord0 ((coeffs Qt₀).coeff b') = -w' + b' := by
    have hne : toLS (toRat ((coeffs Qt₀).coeff b')) ≠ 0 := ord0_ne_zero (hlQ ▸ hQne)
    apply le_antisymm
    · exact HahnSeries.order_le_of_coeff_ne_zero htop.2
    · by_contra hlt
      push Not at hlt
      exact hne (HahnSeries.coeff_order_eq_zero.1 (hvan _ hlt))
  rw [← hlQ, hoQ] at hord0
  omega

/-- **X0** (`DC1.exists_xside`): a type-(F) element has an x-side realisation. -/
theorem exists_xside' (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e) :
    Nonempty (XSide y a b a' b') := by
  obtain ⟨κ, z, hI, hzP, hzQ, hzr⟩ := xside_realise y
  obtain ⟨T, hT⟩ := realised_endI_mem z hzr z.P z.P_mem
  obtain ⟨V, hV⟩ := realised_endI_mem z hzr z.Q z.Q_mem
  have hy' := hy
  obtain ⟨-, Pt, Qt, hP, hQ, hsP, hsQ, -, -, -, -, hregP, ⟨w', hregQ⟩, -⟩ := hy'
  have hw' := typeF_wQ y a b a' b' e hy Qt hQ w' hregQ
  have hPy : ιR Pt ∈ EndI y.I := hP ▸ y.P_mem
  have hQy : ιR Qt ∈ EndI y.I := hQ ▸ y.Q_mem
  have hTz : ιR T ∈ EndI z.I := hT ▸ z.P_mem
  have hVz : ιR V ∈ EndI z.I := hV ▸ z.Q_mem
  have hTc : ιR T = κ * extAut fourierX (ιR Pt) * κ⁻¹ := by rw [hT, hzP, hP]
  have hVc : ιR V = κ * extAut fourierX (ιR Qt) * κ⁻¹ := by rw [hV, hzQ, hQ]
  obtain ⟨hordT, σ, hσ, hdσ⟩ := xside_I1 y z hzr κ Pt T a b hPy hsP hTz hTc
  obtain ⟨hordV, τ, hτ, hdτ⟩ := xside_I1 y z hzr κ Qt V a' b' hQy hsQ hVz hVc
  have hlT := xside_I2 y z κ Pt T a b _ rfl hPy hregP.1 hTz hTc hordT σ hσ hdσ
  have hlV := xside_I2 y z κ Qt V a' b' _ rfl hQy (hw' ▸ hregQ.1) hVz hVc hordV τ hτ hdτ
  exact ⟨⟨fourierX, fourierX_tA, fourierX_dA, κ, z, hI, hzP, hzQ, hzr, T, V, hT, hV, σ, τ,
    hordT, hordV, hσ, hτ, hdσ, hdτ, hlT, hlV⟩⟩

end DC1.HalfInt
