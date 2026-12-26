import DC1.H1B.AtZero
import DC1.H1B.K5
import DC1.H1.Defs

/-!
# Proof of `lattice_at_zero` (`C:thm:A`, "Regularity at `ξ = 0`" replaced)

1. `g₀` a root of `G` with `σ(g₀) ≠ 0` (`exists_g0`).
2. K1 at `g₀`: a lattice `L₁ ⊂ ℂ((u))`, `u = x - g₀`, stable under the translates of `T, V`
   (`lattice_of_W` for `W` of the translated realised element).
3. K5(2) at `g₀` (`K5_res`): `ω(x + g₀) = -μ u⁻¹ + q`, `μ ∈ ℤ`, `q ∈ ℂ[[u]]`.
4. Gauge `h = u^{-μ} E`, `E' = q E` (`exists_exp`): `h⁻¹ L₁` is stable under the translates of
   `T⁰ = gaugeR ω T`, `V⁰` (`actL_gauge`).
5. The coordinate `ξ̃` with `z = ξ̃^ℓ` (`exists_eta`) and pull-back of the lattice
   (`lattice_pullback`).
-/

noncomputable section

namespace DC1.H1B

open DC1 DC1.HalfInt DC1.H1Band DC1.H1Poly Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

theorem single_inv (m : ℤ) : (HahnSeries.single m (1 : ℂ) : LS)⁻¹ = HahnSeries.single (-m) 1 := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [HahnSeries.single_mul_single]; simp

/-- Multiplying a lattice by `h` with `h ∈ u^{-μ}ℂ[[u]]^×`. -/
theorem lattice_mul {h : LS} (h0 : h ≠ 0) {μ : ℤ} (hh : h ∈ ballLS (-μ)) (hhi : h⁻¹ ∈ ballLS μ)
    (L : Submodule ℂ LS) (M : ℕ) (hlo : ballLS M ≤ L) (hhi' : L ≤ ballLS (-(M : ℤ))) :
    ballLS ((M + μ.natAbs : ℕ) : ℤ) ≤ L.map (mulLS h⁻¹) ∧
      L.map (mulLS h⁻¹) ≤ ballLS (-((M + μ.natAbs : ℕ) : ℤ)) := by
  constructor
  · intro v hv
    refine ⟨h * v, hlo ?_, ?_⟩
    · have := mul_mem_ballLS hh hv
      exact ballLS_mono (by have := le_abs_self μ; have := neg_abs_le μ; push_cast; omega) this
    · show h⁻¹ * (h * v) = v
      rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  · rintro _ ⟨u, hu, rfl⟩
    have := mul_mem_ballLS hhi (hhi' hu)
    exact ballLS_mono (by have := le_abs_self μ; have := neg_abs_le μ; push_cast; omega) this

theorem IsU0.inv_coeff {u : LS} (hu : IsU0 u) : u⁻¹.coeff 0 = (u.coeff 0)⁻¹ := by
  have h := IsU0.coeff_mul hu.1 hu.inv.1
  rw [mul_inv_cancel₀ hu.ne_zero] at h
  exact eq_inv_of_mul_eq_one_right (h.symm.trans (by simp))

theorem mem_ballLS_succ {n : ℤ} {x : LS} (hx : x ∈ ballLS n) (h : x.coeff n = 0) :
    x ∈ ballLS (n + 1) := fun m hm => by
  rcases (show m < n ∨ m = n by omega) with h' | h'
  · exact hx m h'
  · rw [h']; exact h

theorem natCast_LS (n : ℕ) : (n : LS) = HahnSeries.C (n : ℂ) := by
  rw [← map_natCast (HahnSeries.C (Γ := ℤ) (R := ℂ))]

theorem lser_ι_isU0 {p : ℂ[X]} {g₀ : ℂ} (hp : p.eval g₀ ≠ 0) :
    IsU0 (lser (ι (p.comp (X + C g₀)))) := by
  refine ⟨lser_ι_mem _, ?_⟩
  rw [lser_ι_coeff, if_neg (lt_irrefl 0)]
  simp only [Int.natAbs_zero]; rw [coeff_comp_zero]; exact hp

theorem lser_natCast (n : ℕ) : lser (n : Kt) = HahnSeries.C (n : ℂ) := by
  rw [map_natCast, ← map_natCast (HahnSeries.C (Γ := ℤ) (R := ℂ))]

theorem lser_one' : lser (1 : Kt) = HahnSeries.C (1 : ℂ) := by rw [map_one, map_one]

/-- K5(2) at `g₀` as a statement on the gauge form `ω`. -/
theorem omega_at_g0 (T : Rt) (σ : ℂ[X]) {a : ℕ} (ha : 1 ≤ a) (g₀ : ℂ) (hσ : σ.eval g₀ ≠ 0)
    (hc : (lser ((coeffs (transR g₀ T)).coeff (a - 1))) ∈ ballLS (-1)) {μ : ℤ}
    (hμ : (lser ((coeffs (transR g₀ T)).coeff (a - 1))).coeff (-1) =
      a * μ * (lser (ι (σ.comp (X + C g₀)))).coeff 0) :
    lser (transK g₀ (omegaG T σ a)) - HahnSeries.single (-1) (-(μ : ℂ)) ∈ ballLS 0 := by
  set S := lser (ι (σ.comp (X + C g₀)))
  have hS := lser_ι_isU0 hσ
  set X1 := lser ((coeffs (transR g₀ T)).coeff (a - 1))
  set D := lser (ι ((derivative σ).comp (X + C g₀)))
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hS0 := hS.ne_zero
  have hform : lser (transK g₀ (omegaG T σ a)) =
      -(X1 * ((a : LS))⁻¹ * S⁻¹) + (((a : LS) - 1) / (2 * (a : LS))) * (D * S⁻¹) := by
    simp only [omegaG, X1, S, D, map_add, map_neg, map_div₀, map_mul, map_sub, map_natCast,
      map_one, map_ofNat, transK_ι, coeff_transR]
    ring
  have hK : ((a : LS))⁻¹ = HahnSeries.C ((a : ℂ)⁻¹) := by rw [natCast_LS, map_inv₀]
  have hKc : ((a : LS) - 1) / (2 * (a : LS)) = HahnSeries.C (((a : ℂ) - 1) / (2 * a)) := by
    rw [natCast_LS, ← map_one (HahnSeries.C (Γ := ℤ) (R := ℂ)),
      ← map_ofNat (HahnSeries.C (Γ := ℤ) (R := ℂ)) 2, ← map_sub, ← map_mul, ← map_div₀]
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
  have hB : HahnSeries.C (((a : ℂ) - 1) / (2 * a)) * (D * S⁻¹) ∈ ballLS 0 := by
    have h1 := mul_mem_ballLS (lser_ι_mem ((derivative σ).comp (X + C g₀))) hS.inv.1
    have := mul_mem_ballLS (C_mem_ballLS (((a : ℂ) - 1) / (2 * a))) h1
    rwa [add_zero, add_zero] at this
  have hsg : HahnSeries.single (-1) (μ : ℂ) - X1 * (HahnSeries.C ((a : ℂ)⁻¹) * S⁻¹) ∈ ballLS 0 := by
    have h1 : HahnSeries.single (-1) (μ : ℂ) - X1 * (HahnSeries.C ((a : ℂ)⁻¹) * S⁻¹) ∈ ballLS (-1) :=
      (ballLS (-1)).sub_mem (single_mem_ballLS le_rfl _) hA
    have := mem_ballLS_succ h1 (by
      rw [HahnSeries.coeff_sub, hAc, HahnSeries.coeff_single, if_pos rfl, sub_self])
    simpa using this
  rw [hform, hK, hKc]
  have e : -(X1 * HahnSeries.C ((a : ℂ)⁻¹) * S⁻¹) + HahnSeries.C (((a : ℂ) - 1) / (2 * a)) * (D * S⁻¹) -
      HahnSeries.single (-1) (-(μ : ℂ)) =
      (HahnSeries.single (-1) (μ : ℂ) - X1 * (HahnSeries.C ((a : ℂ)⁻¹) * S⁻¹)) +
        HahnSeries.C (((a : ℂ) - 1) / (2 * a)) * (D * S⁻¹) := by
    rw [show HahnSeries.single (-1) (-(μ : ℂ)) = -HahnSeries.single (-1) (μ : ℂ) by simp]
    ring
  rw [e]
  exact (ballLS 0).add_mem hsg hB

theorem act_mem_Wsp_Q (y : CElt) {Qt : Rt} (hQ : ιR Qt = y.Q) {g : Kt} (hg : g ∈ Wsp y.I) :
    act Qt g ∈ Wsp y.I := by
  unfold Wsp at *
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨L, hL, rfl⟩ := hf
    apply Submodule.subset_span
    refine ⟨Qt * L, ?_, ?_⟩
    · rw [map_mul, hQ]; exact y.Q_mem _ hL
    · rw [map_mul, Module.End.mul_apply]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf => rw [map_smul]; exact Submodule.smul_mem _ c hf

theorem form_P_translate (x : CElt) (g₀ : ℂ) {T : Rt} (hT : ιR T = x.P) :
    ιR (transR g₀ T) = (x.form (translate g₀) 1).P := by
  show _ = formAlg (translate g₀) 1 x.P
  rw [formAlg_apply, Units.val_one, one_mul, inv_one, Units.val_one, mul_one, ← hT,
    extAut_translate_ιR]

theorem form_Q_translate (x : CElt) (g₀ : ℂ) {V : Rt} (hV : ιR V = x.Q) :
    ιR (transR g₀ V) = (x.form (translate g₀) 1).Q := by
  show _ = formAlg (translate g₀) 1 x.Q
  rw [formAlg_apply, Units.val_one, one_mul, inv_one, Units.val_one, mul_one, ← hV,
    extAut_translate_ιR]

/-- **Lattice at `ξ = 0`** (statement of `DC1.H1B.lattice_at_zero`). -/
theorem lattice_at_zero_proof (y : CElt) (a b a' b' e : ℕ)
    (hy : y.IsTypeF a b a' b' e) (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1)
    (X : XSide y a b a' b') (h2 : 2 ≤ nRoots X.σ) (he : nRoots X.σ ≤ e)
    (G : ℂ[X]) (hG : LemGEq X.σ G a) (hz : dKt (zfun G X.σ a) ≠ 0) (T' V' : Rt)
    (hT' : zPull (zfun G X.σ a) hz T' = gaugeR (omegaG X.T X.σ a) X.T)
    (hV' : zPull (zfun G X.σ a) hz V' = gaugeR (omegaG X.T X.σ a) X.V)
    (hx : dKt (ι Polynomial.X ^ ell X.σ a) ≠ 0) :
    ∃ (L : Submodule ℂ HalfInt.LS) (M : ℕ), ballLS M ≤ L ∧ L ≤ ballLS (-(M : ℤ)) ∧
      (∀ u ∈ L, actL (zPull (ι Polynomial.X ^ ell X.σ a) hx T') u ∈ L) ∧
      (∀ u ∈ L, actL (zPull (ι Polynomial.X ^ ell X.σ a) hx V') u ∈ L) := by
  obtain ⟨-, -, -, -, -, -, -, ha0, hab, -, -, -, -, -, -, -⟩ := hy
  have hb : b = a * (e + 1) := H1Poly.b_eq_of_H1 hab hH
  have hσdeg : X.σ.natDegree = a * (e + 1) := X.degσ.trans hb
  have ha1 : 1 ≤ a := ha0
  replace ha0 : a ≠ 0 := ha0.ne'
  -- 1. the point `g₀`
  obtain ⟨g₀, hg, hσg⟩ := exists_g0 ha0 hσdeg hG h2 he
  have hσ0 : X.σ.eval g₀ ≠ 0 := hσg
  -- 2. K1 at `g₀`
  set y₀ := X.z.form (translate g₀) 1
  have hy₀ : y₀.Realised := realised_translate g₀ X.real
  obtain ⟨B, hB⟩ := Aprime.Wsp_bdd y₀ hy₀
  obtain ⟨K, hK⟩ := Aprime.Wsp_large y₀ hy₀
  set Pg := transR g₀ X.T
  set Qg := transR g₀ X.V
  obtain ⟨L₁, M₁, hlo₁, hhi₁, stP, stQ⟩ := lattice_of_W (Wsp y₀.I) hB hK Pg Qg
    (fun g hg => Aprime.act_mem_Wsp y₀ (form_P_translate X.z g₀ X.hT) hg)
    (fun g hg => act_mem_Wsp_Q y₀ (form_Q_translate X.z g₀ X.hV) hg)
  -- 3. K5(2) at `g₀`
  have hordP : (coeffs Pg).natDegree = a := by
    show ordR Pg = a; rw [ordR_transR]; exact X.ordT
  have hleadP : (coeffs Pg).coeff a = ι (X.σ.comp (Polynomial.X + C g₀)) := by
    rw [coeff_transR, X.lcT, transK_ι]
  obtain ⟨hLB, μ, hμ⟩ := K5_res Pg ha1 hordP (by rw [hleadP]; exact lser_ι_isU0 hσ0) L₁ M₁ hlo₁
    hhi₁ stP
  have hc : lser ((coeffs Pg).coeff (a - 1)) ∈ ballLS (-1) := fun k hk =>
    hLB (a - 1) k (by push_cast [Nat.cast_sub ha1]; omega)
  have hω := omega_at_g0 X.T X.σ ha1 g₀ hσ0 hc (by rw [hμ, hleadP])
  -- 4. the gauge `h = u^{-μ} E`
  obtain ⟨E, hE0, hE1, hEd⟩ := exists_exp hω
  have hEU : IsU0 E := ⟨hE0, by rw [hE1]; exact one_ne_zero⟩
  set h : LS := HahnSeries.single (-μ) 1 * E
  have hs0 : (HahnSeries.single (-μ) (1 : ℂ) : LS) ≠ 0 := by simp
  have h0 : h ≠ 0 := mul_ne_zero hs0 hEU.ne_zero
  have hd : dLS h = lser (transK g₀ (omegaG X.T X.σ a)) * h := by
    simp only [h]
    rw [dLS_mul, hEd, dLS_single]
    set ω₀ := lser (transK g₀ (omegaG X.T X.σ a))
    have : ω₀ = HahnSeries.single (-1) (-(μ : ℂ)) +
        (ω₀ - HahnSeries.single (-1) (-(μ : ℂ))) := by abel
    conv_rhs => rw [this]
    generalize ω₀ - HahnSeries.single (-1) (-(μ : ℂ)) = q
    rw [add_mul, ← mul_assoc (HahnSeries.single (-1) (-(μ : ℂ))), HahnSeries.single_mul_single,
      show (-1 : ℤ) + -μ = -μ - 1 by ring, mul_one, Int.cast_neg]
    rw [mul_one]
    ring
  have hh : h ∈ ballLS (-μ) := by
    have := mul_mem_ballLS (single_mem_ballLS (le_refl (-μ)) 1) hE0; rwa [add_zero] at this
  have hhi : h⁻¹ ∈ ballLS μ := by
    simp only [h]
    rw [mul_inv, single_inv, neg_neg]
    have := mul_mem_ballLS (single_mem_ballLS (le_refl μ) 1) hEU.inv.1; rwa [add_zero] at this
  obtain ⟨hlo₂, hhi₂⟩ := lattice_mul h0 hh hhi L₁ M₁ hlo₁ hhi₁
  set L₂ := L₁.map (mulLS h⁻¹)
  have st₂ : ∀ P : Rt, (∀ u ∈ L₁, actL (transR g₀ P) u ∈ L₁) →
      ∀ u ∈ L₂, actL (transR g₀ (gaugeR (omegaG X.T X.σ a) P)) u ∈ L₂ := by
    rintro P hP _ ⟨u, hu, rfl⟩
    show actL _ (h⁻¹ * u) ∈ L₂
    rw [actL_gauge g₀ _ h0 hd]
    exact ⟨_, hP u hu, rfl⟩
  -- 5. the coordinate `ξ̃` and the pull-back
  obtain ⟨η, hη1, hηc, hηl⟩ := exists_eta ha0 hG hg hσg
  have hη0 : η ≠ 0 := fun e => hηc (by rw [e]; rfl)
  obtain ⟨lo, hi, st⟩ := lattice_pullback g₀ hz hx hη1 hη0 hηl hηc L₂ (M₁ + μ.natAbs) hlo₂ hhi₂
  refine ⟨_, _, lo, hi, st T' ?_, st V' ?_⟩
  · rw [hT']; exact st₂ X.T stP
  · rw [hV']; exact st₂ X.V stQ

end DC1.H1B
