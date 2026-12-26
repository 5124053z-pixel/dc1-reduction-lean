import DC1.H1B.AtZeroMain
import DC1.H1B.CaseA
import DC1.Aprime.Main
import DC1.H1.CaseA
import DC1.H1.Rot

/-!
# Ramified zeros of `s` (node C3 of `Cyclic.lean`, Proposition `C:prop:ramzero`)

A zero `c` of `s` of order `ν` (with `s^d = z = G^ℓ/ρ`) is a root of `σ` with `M_c < a` or a
regular point. With `ω₁ = ω - (δ/ν) s'/s` (`δ = Res_c ω`) the gauge `gaugeR ω₁` is regular at
`c`, so the lattice `L_c` gauged by a unit `E` (`E' = ω₁ E`) is stable under
`s^*(gaugeR (-(δ/ν)/X) T')`; pulled back along `ξ ↦ ξ^ν` (`ChangeVar`) it gives a twisted lattice.
-/

noncomputable section

namespace DC1.H1RZ

open DC1 DC1.HalfInt DC1.H1Band DC1.H1B AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity
  OreLocalization Polynomial
open scoped nonZeroDivisors

local notation "ι" => algebraMap ℂ[X] Kt

/-! ## Local expansions at `c` -/

/-- `p = (x - c)^M · unit` at `c`. -/
theorem loc_poly {p : ℂ[X]} (hp : p ≠ 0) (c : ℂ) :
    ∃ U : LS, IsU0 U ∧
      lser (transK c (ι p)) = HahnSeries.single (rootMultiplicity c p : ℤ) 1 * U := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp c
  have hqc : q.eval c ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
  refine ⟨lser (ι (q.comp (X + C c))), lser_ι_isU0 hqc, ?_⟩
  conv_lhs => rw [hq]
  rw [transK_ι, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right, map_mul,
    map_mul, map_pow, map_pow, lser_X, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]

/-- The logarithmic derivative of `u^M · U`. -/
theorem logder_single_mul {U : LS} (hU : IsU0 U) (M : ℤ) :
    dLS (HahnSeries.single M 1 * U) * (HahnSeries.single M 1 * U)⁻¹ -
      HahnSeries.single (-1) (M : ℂ) ∈ ballLS 0 := by
  have hs0 : (HahnSeries.single M (1 : ℂ) : LS) ≠ 0 := by simp
  rw [dLS_mul, dLS_single, mul_inv, single_inv]
  have h1 : (HahnSeries.single M (1 : ℂ) * dLS U + U * HahnSeries.single (M - 1) ((M : ℂ) * 1)) *
      (HahnSeries.single (-M) 1 * U⁻¹) =
      dLS U * U⁻¹ * (HahnSeries.single M (1 : ℂ) * HahnSeries.single (-M) 1) +
        (U * U⁻¹) * (HahnSeries.single (M - 1) ((M : ℂ) * 1) * HahnSeries.single (-M) 1) := by ring
  rw [h1, HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_inv_cancel₀ hU.ne_zero,
    show M + -M = 0 by ring, show M - 1 + -M = -1 by ring, mul_one, mul_one, one_mul,
    ← HahnSeries.C_apply, HahnSeries.C_one, mul_one, mul_one, add_sub_cancel_right]
  have := mul_mem_ballLS (dLS_mem_ballLS_zero hU.1) hU.inv.1
  rw [add_zero] at this
  simpa using this

theorem order_single_mul {U : LS} (hU : IsU0 U) (M : ℤ) :
    (HahnSeries.single M (1 : ℂ) * U).order = M := by
  rw [HahnSeries.order_mul (by simp) hU.ne_zero, HahnSeries.order_single one_ne_zero,
    (isU0_iff.1 hU).2, add_zero]

/-- A rational function with a zero of order `ν ≥ 1` at `c` is `(x - c)^ν · unit` there. -/
theorem loc_zero {s : Kt} (c : ℂ) {ν : ℕ} (hν : 1 ≤ ν)
    (hc : rootMultiplicity c (IsFractionRing.num ℂ[X] s) = ν) :
    ∃ W : LS, IsU0 W ∧ lser (transK c s) = HahnSeries.single (ν : ℤ) 1 * W := by
  set p := IsFractionRing.num ℂ[X] s
  set q : ℂ[X] := (IsFractionRing.den ℂ[X] s : ℂ[X])
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den ℂ[X] s).2
  have hp0 : p ≠ 0 := by
    intro h0; rw [h0, rootMultiplicity_zero] at hc; omega
  have hrel : IsRelPrime p q := IsFractionRing.num_den_reduced ℂ[X] s
  have hs : ι p / ι q = s := IsFractionRing.mk'_num_den' ℂ[X] s
  have hqc : q.eval c ≠ 0 := by
    intro hq
    have h1 : (X - C c) ∣ p := dvd_iff_isRoot.2 ((rootMultiplicity_pos hp0).1 (by omega))
    have h2 : (X - C c) ∣ q := dvd_iff_isRoot.2 hq
    exact not_isUnit_X_sub_C c (hrel h1 h2)
  obtain ⟨U, hU, hpU⟩ := loc_poly hp0 c
  have hqU : IsU0 (lser (transK c (ι q))) := by rw [transK_ι]; exact lser_ι_isU0 hqc
  refine ⟨U * (lser (transK c (ι q)))⁻¹, hU.mul hqU.inv, ?_⟩
  rw [← hs, map_div₀, map_div₀, hpU, hc, div_eq_mul_inv, mul_assoc]

/-- **A′ at `c`**: if `M_c < a`, the coefficient of `∂^{a-1}` of `T` has order `≥ M_c - 1` at
`c`. -/
theorem coeff_pred_bound {y : CElt} {a b a' b' : ℕ} (X : XSide y a b a' b') (ha : 1 ≤ a)
    (hσ : X.σ ≠ 0) (c : ℂ) (hM : rootMultiplicity c X.σ < a) :
    lser (transK c ((coeffs X.T).coeff (a - 1))) ∈ ballLS ((rootMultiplicity c X.σ : ℤ) - 1) := by
  set y₀ := X.z.form (translate c) 1
  have hy₀ : y₀.Realised := realised_translate c X.real
  set Pt := transR c X.T
  have hP : ιR Pt = y₀.P := form_P_translate X.z c X.hT
  have hord : ordR Pt = a := by rw [ordR_transR]; exact X.ordT
  have hlead : lead Pt = ι (X.σ.comp (Polynomial.X + C c)) := by
    rw [lead, Polynomial.leadingCoeff, show (coeffs Pt).natDegree = a from hord, coeff_transR,
      X.lcT, transK_ι]
  have hord0 : ord0 (lead Pt) = rootMultiplicity c X.σ := by
    obtain ⟨U, hU, hpU⟩ := loc_poly hσ c
    rw [transK_ι] at hpU
    rw [hlead]
    show (lser _).order = _
    rw [hpU, order_single_mul hU]
  obtain ⟨w, -, hreg, hw⟩ := aprime_C' y₀ hy₀ Pt hP (by rw [hord0, hord]; exact_mod_cast hM)
  rw [hord0, hord] at hw
  have hLB := Indicial.HasLowestShift.lowerBd hreg.1
  intro k hk
  have := hLB (a - 1) k (by push_cast [Nat.cast_sub ha]; omega)
  rwa [coeff_transR] at this

/-! ## Orders at `c` -/

theorem single_mul_eq {A B : ℤ} {U U' : LS} (hU : IsU0 U) (hU' : IsU0 U')
    (h : HahnSeries.single A (1 : ℂ) * U = HahnSeries.single B 1 * U') : A = B := by
  have := congrArg HahnSeries.order h
  rwa [order_single_mul hU, order_single_mul hU'] at this

theorem rootMult_pow {p : ℂ[X]} (hp : p ≠ 0) (c : ℂ) :
    ∀ n : ℕ, rootMultiplicity c (p ^ n) = n * rootMultiplicity c p
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), rootMult_pow hp c n]
    ring

/-- A zero of `s` (with `s^d = G^ℓ/ρ`) is a root of `σ` of multiplicity `M_c < a` (or not a root
of `σ` at all). -/
theorem Mc_lt {σ G : ℂ[X]} {a : ℕ} (ha : 0 < a) (hσ : σ ≠ 0) (hG : H1Poly.LemGEq σ G a) {d : ℕ}
    (hd : 0 < d) {s : Kt} (hs : s ^ d = zfun G σ a) (c : ℂ) {ν : ℕ} (hν : 1 ≤ ν)
    (hc : rootMultiplicity c (IsFractionRing.num ℂ[X] s) = ν) :
    rootMultiplicity c σ < a := by
  obtain ⟨W, hW, hsW⟩ := loc_zero c hν hc
  have hG0 := G_ne_zero' ha hσ hG
  obtain ⟨U1, hU1, h1⟩ := loc_poly hG0 c
  obtain ⟨U2, hU2, h2⟩ := loc_poly (rho_ne_zero (σ := σ) (a := a)) c
  set g := rootMultiplicity c G
  set m := rootMultiplicity c (rho σ a)
  set ℓ := ell σ a
  have e1 : lser (transK c (zfun G σ a)) = HahnSeries.single ((d : ℤ) * ν) 1 * W ^ d := by
    rw [← hs, map_pow, map_pow, hsW, mul_pow, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
  have hsplit : (HahnSeries.single ((ℓ : ℤ) * g - m) (1 : ℂ) : LS) =
      HahnSeries.single ((ℓ : ℤ) * g) 1 * HahnSeries.single (-(m : ℤ)) 1 := by
    rw [HahnSeries.single_mul_single, mul_one, sub_eq_add_neg]
  have e2 : lser (transK c (zfun G σ a)) =
      HahnSeries.single ((ℓ : ℤ) * g - m) 1 * (U1 ^ ℓ * U2⁻¹) := by
    rw [zfun, map_div₀, map_pow, map_div₀, map_pow, h1, h2, mul_pow, HahnSeries.single_pow, one_pow,
      nsmul_eq_mul, div_eq_mul_inv, mul_inv, single_inv, hsplit]
    ring
  have heq := single_mul_eq (hW.pow d) ((hU1.pow ℓ).mul hU2.inv) (e1.symm.trans e2)
  have hg1 : g ≤ 1 := G_simple_root ha.ne' hσ hG hG0 c
  have hpos : (1 : ℤ) ≤ d * ν := by
    have h1 : (1 : ℤ) ≤ d := by exact_mod_cast hd
    have h2 : (1 : ℤ) ≤ ν := by exact_mod_cast hν
    nlinarith
  have hmℓ : m < ℓ := by
    rcases Nat.lt_or_ge g 1 with h | h
    · have h0 : g = 0 := by omega
      rw [h0] at heq; push_cast at heq; omega
    · have h0 : g = 1 := by omega
      rw [h0] at heq; push_cast at heq; omega
  have hσm : rootMultiplicity c σ = kk σ a * m := by
    have hne : C σ.leadingCoeff * rho σ a ^ kk σ a ≠ 0 := by rw [← sigma_eq hσ]; exact hσ
    conv_lhs => rw [sigma_eq (a := a) hσ]
    rw [rootMultiplicity_mul hne, rootMultiplicity_C, zero_add, rootMult_pow rho_ne_zero]
  rw [hσm]
  calc kk σ a * m < kk σ a * ell σ a := Nat.mul_lt_mul_of_pos_left hmℓ (kk_pos ha)
    _ = a := kk_mul_ell

theorem lser_transK_const (c q : ℂ) : lser (transK c (algebraMap ℂ Kt q)) = HahnSeries.C q := by
  rw [transK_algebraMap_C, lser_algebraMap_C]

/-- `ω` has at most a simple pole at a point with `M_c < a`. -/
theorem omega_ball {y : CElt} {a b a' b' : ℕ} (X : XSide y a b a' b') (ha : 1 ≤ a)
    (hσ : X.σ ≠ 0) (c : ℂ) (hM : rootMultiplicity c X.σ < a) :
    lser (transK c (omegaG X.T X.σ a)) ∈ ballLS (-1) := by
  set M := rootMultiplicity c X.σ
  obtain ⟨U, hU, hσU⟩ := loc_poly hσ c
  have ht := coeff_pred_bound X ha hσ c hM
  have hσinv : (lser (transK c (ι X.σ)))⁻¹ ∈ ballLS (-(M : ℤ)) := by
    rw [hσU, mul_inv, single_inv]
    have := mul_mem_ballLS (single_mem_ballLS (le_refl (-(M : ℤ))) 1) hU.inv.1
    rwa [add_zero] at this
  have hlog : lser (transK c (ι (derivative X.σ))) * (lser (transK c (ι X.σ)))⁻¹ ∈
      ballLS (-1) := by
    have e : lser (transK c (ι (derivative X.σ))) = dLS (lser (transK c (ι X.σ))) := by
      rw [← dKt_poly, ← dKt_transK, lser_dKt]
    rw [e, hσU]
    have := (ballLS (-1)).add_mem (ballLS_mono (by norm_num) (logder_single_mul hU M))
      (single_mem_ballLS (le_refl (-1 : ℤ)) (M : ℂ))
    rwa [Int.cast_natCast, sub_add_cancel] at this
  have hω : omegaG X.T X.σ a = algebraMap ℂ Kt (-(a : ℂ)⁻¹) * ((coeffs X.T).coeff (a - 1) *
      (ι X.σ)⁻¹) + algebraMap ℂ Kt (((a : ℂ) - 1) / (2 * a)) * (ι (derivative X.σ) * (ι X.σ)⁻¹) := by
    simp only [omegaG, map_neg, map_inv₀, map_div₀, map_sub, map_mul, map_natCast, map_one,
      map_ofNat]
    ring
  rw [hω, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_inv₀,
    map_inv₀, lser_transK_const, lser_transK_const]
  refine (ballLS (-1)).add_mem ?_ ?_
  · have h2 := mul_mem_ballLS (C_mem_ballLS (-(a : ℂ)⁻¹)) (mul_mem_ballLS ht hσinv)
    exact ballLS_mono (by omega) h2
  · have h2 := mul_mem_ballLS (C_mem_ballLS (((a : ℂ) - 1) / (2 * a))) hlog
    rw [zero_add] at h2
    simpa only [map_mul, map_inv₀] using h2

/-! ## Gauge and pull-back -/

theorem rz_gaugeR_ncR (μ c : Kt) : gaugeR μ (ncR c) = ncR c := by
  rw [gaugeR, ncR, oreLift_coefficient]

theorem rz_gaugeR_dR (μ : Kt) : gaugeR μ dR = dR + ncR μ := by
  rw [gaugeR]; exact oreLift_variable oreD _

theorem rz_gaugeR_gaugeR (μ ν : Kt) (L : Rt) : gaugeR μ (gaugeR ν L) = gaugeR (μ + ν) L := by
  have := Rt_hom_ext (f := (gaugeR μ).comp (gaugeR ν)) (g := gaugeR (μ + ν))
    (fun c => by simp only [RingHom.comp_apply, rz_gaugeR_ncR])
    (by simp only [RingHom.comp_apply, rz_gaugeR_dR, map_add, rz_gaugeR_ncR]; rw [add_assoc])
  exact congrArg (fun F : Rt →+* Rt => F L) this

theorem rz_zPull_gaugeR {z : Kt} (hz : dKt z ≠ 0) (φ : Kt) (P : Rt) :
    zPull z hz (gaugeR φ P) = gaugeR (dKt z * compK z hz φ) (zPull z hz P) := by
  have := congrArg (fun F : Rt →+* Rt => F P)
    (Rt_hom_ext (f := (zPull z hz).comp (gaugeR φ))
      (g := (gaugeR (dKt z * compK z hz φ)).comp (zPull z hz)) ?_ ?_)
  · exact this
  · intro c
    simp only [RingHom.comp_apply]
    rw [rz_gaugeR_ncR, zPull_ncR, rz_gaugeR_ncR]
  · simp only [RingHom.comp_apply]
    rw [rz_gaugeR_dR, map_add, zPull_dR, zPull_ncR, map_mul, rz_gaugeR_ncR, rz_gaugeR_dR, mul_add,
      ← map_mul]
    congr 2
    field_simp

/-- **C3** (`roots:lem:zero` / `C:prop:ramzero`): a zero of `s` of order `ν ≥ 2` gives a
twisted lattice for a primitive `ν`-th root of unity. -/
theorem zero_lattice' {y : CElt} {a b a' b' : ℕ} (X : XSide y a b a' b') (ha : 1 ≤ a)
    (hσ : X.σ ≠ 0) (G : ℂ[X]) (hG : H1Poly.LemGEq X.σ G a) {d : ℕ} (hd : 0 < d) (s : Kt)
    (hs : s ^ d = zfun G X.σ a) (hs' : dKt s ≠ 0) (T' V' : Rt)
    (hT' : zPull s hs' T' = gaugeR (omegaG X.T X.σ a) X.T)
    (hV' : zPull s hs' V' = gaugeR (omegaG X.T X.σ a) X.V)
    (c : ℂ) (ν : ℕ) (hν : 2 ≤ ν) (hc : rootMultiplicity c (IsFractionRing.num ℂ[X] s) = ν) :
    ∃ l : ℂ, IsPrimitiveRoot l ν ∧ Nonempty (TwLat l) := by
  have hM := Mc_lt ha hσ hG hd hs c (by omega) hc
  -- 1. K1 at `c`
  set y₀ := X.z.form (translate c) 1
  have hy₀ : y₀.Realised := realised_translate c X.real
  obtain ⟨B, hB⟩ := Aprime.Wsp_bdd y₀ hy₀
  obtain ⟨K, hK⟩ := Aprime.Wsp_large y₀ hy₀
  obtain ⟨L₁, M₁, hlo₁, hhi₁, stP, stQ⟩ := lattice_of_W (Wsp y₀.I) hB hK (transR c X.T)
    (transR c X.V)
    (fun g hg => Aprime.act_mem_Wsp y₀ (form_P_translate X.z c X.hT) hg)
    (fun g hg => act_mem_Wsp_Q y₀ (form_Q_translate X.z c X.hV) hg)
  -- 2. the residue `δ` of `ω` at `c`, and `ω_t = ω - (δ/ν) s'/s` regular at `c`
  have hω := omega_ball X ha hσ c hM
  set ω₀ := lser (transK c (omegaG X.T X.σ a))
  set δ := ω₀.coeff (-1)
  have hω0 : ω₀ - HahnSeries.single (-1) δ ∈ ballLS 0 := by
    have h1 : ω₀ - HahnSeries.single (-1) δ ∈ ballLS (-1) :=
      (ballLS (-1)).sub_mem hω (single_mem_ballLS le_rfl _)
    have := mem_ballLS_succ h1 (by
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single, if_pos rfl, sub_self])
    simpa using this
  obtain ⟨W, hW, hsW⟩ := loc_zero c (by omega : 1 ≤ ν) hc
  have hν0 : (ν : ℂ) ≠ 0 := by exact_mod_cast (show ν ≠ 0 by omega)
  set β : ℂ := -δ / ν
  set φ : Kt := algebraMap ℂ Kt β / ι Polynomial.X
  have hs0 : s ≠ 0 := by rintro rfl; exact hs' (map_zero _)
  have hφ : dKt s * compK s hs' φ = algebraMap ℂ Kt β * (dKt s / s) := by
    simp only [φ, map_div₀, compK_X, AlgHom.commutes]
    ring
  set ωt := omegaG X.T X.σ a + algebraMap ℂ Kt β * (dKt s / s)
  have hβν : HahnSeries.C β * HahnSeries.single (-1) (ν : ℂ) = HahnSeries.single (-1) (-δ) := by
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add]
    congr 1
    simp only [β]; field_simp
  have hωt : lser (transK c ωt) ∈ ballLS 0 := by
    have hls : lser (transK c (dKt s / s)) =
        dLS (HahnSeries.single (ν : ℤ) 1 * W) * (HahnSeries.single (ν : ℤ) 1 * W)⁻¹ := by
      rw [map_div₀, map_div₀, ← dKt_transK, lser_dKt, hsW, div_eq_mul_inv]
    have hneg : HahnSeries.single (-1) (-δ) = -(HahnSeries.single (-1) δ : LS) := by
      ext n; simp only [HahnSeries.coeff_single, HahnSeries.coeff_neg]; split_ifs <;> simp
    have e : lser (transK c ωt) = (ω₀ - HahnSeries.single (-1) δ) + HahnSeries.C β *
        (dLS (HahnSeries.single (ν : ℤ) 1 * W) * (HahnSeries.single (ν : ℤ) 1 * W)⁻¹ -
          HahnSeries.single (-1) (ν : ℂ)) := by
      rw [map_add, map_add, map_mul, map_mul, lser_transK_const, hls, mul_sub, hβν, hneg]
      abel
    rw [e]
    exact (ballLS 0).add_mem hω0 (by
      have := mul_mem_ballLS (C_mem_ballLS β) (logder_single_mul hW ν)
      rwa [add_zero] at this)
  -- 3. the gauge by `E` with `E' = ω_t E`
  obtain ⟨E, hE0, hE1, hEd⟩ := exists_exp hωt
  have hEU : IsU0 E := ⟨hE0, by rw [hE1]; exact one_ne_zero⟩
  have hEh : E ∈ ballLS (-(0 : ℤ)) := by simpa using hE0
  have hEi : E⁻¹ ∈ ballLS (0 : ℤ) := hEU.inv.1
  obtain ⟨hlo₂, hhi₂⟩ := lattice_mul hEU.ne_zero hEh hEi L₁ M₁ hlo₁ hhi₁
  set L₂ := L₁.map (mulLS E⁻¹)
  have st₂ : ∀ P : Rt, (∀ u ∈ L₁, actL (transR c P) u ∈ L₁) →
      ∀ u ∈ L₂, actL (transR c (gaugeR ωt P)) u ∈ L₂ := by
    rintro P hP _ ⟨u, hu, rfl⟩
    show actL _ (E⁻¹ * u) ∈ L₂
    rw [actL_gauge c _ hEU.ne_zero hEd]
    exact ⟨_, hP u hu, rfl⟩
  -- 4. `T'' = gaugeR (β/x) T'`
  set T'' := gaugeR φ T'
  set V'' := gaugeR φ V'
  have hT'' : zPull s hs' T'' = gaugeR ωt X.T := by
    simp only [T'']
    rw [rz_zPull_gaugeR, hT', hφ, rz_gaugeR_gaugeR, add_comm]
  have hV'' : zPull s hs' V'' = gaugeR ωt X.V := by
    simp only [V'']
    rw [rz_zPull_gaugeR, hV', hφ, rz_gaugeR_gaugeR, add_comm]
  -- 5. the coordinate `ξ̃` with `ξ̃^ν = s` and the pull-back
  obtain ⟨r, hr, hrν⟩ := H1B.exists_root hW (by omega : 0 < ν)
  set η : LS := HahnSeries.single 1 1 * r
  have hη1 : η ∈ ballLS 1 := by
    have := mul_mem_ballLS (single_mem_ballLS (le_refl (1 : ℤ)) 1) hr.1
    rwa [add_zero] at this
  have hηc : η.coeff 1 ≠ 0 := by
    simp only [η]; rw [HahnSeries.coeff_single_mul]; simpa using hr.2
  have hη0 : η ≠ 0 := fun e => hηc (by rw [e]; rfl)
  have hηl : η ^ ν = lser (transK c s) := by
    rw [hsW, mul_pow, HahnSeries.single_pow, one_pow, hrν, nsmul_eq_mul, mul_one]
  have hx : dKt (ι Polynomial.X ^ ν) ≠ 0 := dKt_X_pow (by omega)
  obtain ⟨lo, hi, st⟩ := lattice_pullback c hs' hx hη1 hη0 hηl hηc L₂ (M₁ + (0 : ℤ).natAbs)
    hlo₂ hhi₂
  -- 6. the twisted lattice
  have hcommTV : T' * V' - V' * T' = 1 := by
    apply zPull_injective hs'
    rw [map_sub, map_mul, map_mul, hT', hV', ← map_mul, ← map_mul, ← map_sub, X.comm, map_one,
      map_one]
  have hcomm'' : T'' * V'' - V'' * T'' = 1 := by
    simp only [T'', V'']
    rw [← (gaugeR φ).map_mul, ← (gaugeR φ).map_mul, ← (gaugeR φ).map_sub, hcommTV, map_one]
  have hν0' : ν ≠ 0 := by omega
  set l : ℂ := Complex.exp (2 * Real.pi * Complex.I / ν)
  have hl : IsPrimitiveRoot l ν := Complex.isPrimitiveRoot_exp ν hν0'
  have hl0 : l ≠ 0 := hl.ne_zero hν0'
  set Xb := zPull (ι Polynomial.X ^ ν) hx T''
  set Yb := zPull (ι Polynomial.X ^ ν) hx V''
  have invX := rot_inv_of_fixed l hl0 (rotR_zPull_pow hx l hl0 hl.pow_eq_one T'')
  have invY := rot_inv_of_fixed l hl0 (rotR_zPull_pow hx l hl0 hl.pow_eq_one V'')
  have hc' : Xb * Yb - Yb * Xb = 1 := by
    simp only [Xb, Yb]
    rw [← (zPull _ hx).map_mul, ← (zPull _ hx).map_mul, ← (zPull _ hx).map_sub, hcomm'', map_one]
  have stX := st T'' (by rw [hT'']; exact st₂ X.T stP)
  have stY := st V'' (by rw [hV'']; exact st₂ X.V stQ)
  exact ⟨l, hl, ⟨⟨hl0, Xb, Yb, hc', invX, invY, _, _, lo, hi, stX, stY,
    lattice_rot_stable hl0 hc' invX invY _ _ lo hi stX stY⟩⟩⟩

end DC1.H1RZ
