import DC1.H1C.InfA

/-!
# Descent of a stable space from `ℂ((s))` to `ℂ((z))`, `z = s^e`

* `embE` : `G(z) ↦ G(s^e)` (`HahnSeries.embDomain`), a ring hom `LS → LS`.
* `embE_actL` : `embE (D G) = (z^* D)(embE G)` for `D ∈ ℂ(z)[∂_z]`, `z^*` the pull-back along `s^e`.
* `lattice_of_dense` : a subspace bounded below with elements of all large orders, stable under
  `P, Q`, gives a stable lattice (`U ⊔ ℂ[[u]]u^N`).
* `descend_lattice` : a subspace of `ℂ((s))` with exponents `≡ r (mod e)`, bounded below, with all
  large positions `≡ r`, stable under `z^* D₁, z^* D₂`, gives a lattice of `ℂ((z))` stable under
  `gaugeR ((r/e)/z) D_i`.
-/

noncomputable section

namespace DC1.H1C

open DC1 DC1.HalfInt DC1.H1Band DC1.H1B AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity
  OreLocalization Polynomial
open scoped nonZeroDivisors

local notation "ι" => algebraMap ℂ[X] Kt

set_option synthInstance.maxHeartbeats 400000

/-! ## `transR 0`, `transK 0` -/

theorem transK_zero (f : Kt) : transK 0 f = f := by
  have key : ((transK 0 : Kt ≃+* Kt) : Kt →+* Kt) = RingHom.id Kt := by
    apply IsLocalization.ringHom_ext ℂ[X]⁰
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply]
    show transK 0 (ι p) = ι p
    rw [transK_ι, map_zero, add_zero, comp_X]
  exact congrArg (fun F : Kt →+* Kt => F f) key

theorem transR_zero (L : Rt) : transR 0 L = L := by
  have := congrArg (fun F : Rt →+* Rt => F L) (Rt_hom_ext (f := transR 0) (g := RingHom.id Rt)
    (fun c => by rw [transR_ncR, transK_zero]; rfl) (by rw [transR_dR]; rfl))
  exact this

/-! ## `G(z) ↦ G(s^e)` -/

section E

variable (e : ℕ) (he : 0 < e)

/-- `n ↦ e n`. -/
def mulE : ℤ →+ ℤ := AddMonoidHom.mulLeft (e : ℤ)

include he in
theorem mulE_injective : Function.Injective (mulE e) := fun a b h => by
  simp only [mulE, AddMonoidHom.coe_mulLeft] at h
  exact mul_left_cancel₀ (by exact_mod_cast he.ne') h

include he in
theorem mulE_le (g g' : ℤ) : mulE e g ≤ mulE e g' ↔ g ≤ g' := by
  simp only [mulE, AddMonoidHom.coe_mulLeft]
  exact mul_le_mul_iff_of_pos_left (by exact_mod_cast he)

/-- `G(z) ↦ G(s^e)`. -/
def embE : LS →+* LS := HahnSeries.embDomainRingHom (mulE e) (mulE_injective e he) (mulE_le e he)

theorem embE_coeff_mul (G : LS) (k : ℤ) : (embE e he G).coeff ((e : ℤ) * k) = G.coeff k := by
  show (HahnSeries.embDomain _ G).coeff (mulE e k) = G.coeff k
  exact HahnSeries.embDomain_coeff

theorem embE_coeff_not (G : LS) {m : ℤ} (hm : ¬ (e : ℤ) ∣ m) : (embE e he G).coeff m = 0 := by
  show (HahnSeries.embDomain _ G).coeff m = 0
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨k, hk⟩
  exact hm ⟨k, by rw [← hk]; rfl⟩

theorem embE_single (n : ℤ) (c : ℂ) :
    embE e he (HahnSeries.single n c) = HahnSeries.single ((e : ℤ) * n) c := by
  show HahnSeries.embDomain _ _ = _
  rw [HahnSeries.embDomain_single]; rfl

theorem embE_C (c : ℂ) : embE e he (HahnSeries.C c) = HahnSeries.C c :=
  HahnSeries.embDomainRingHom_C

theorem embE_smul (c : ℂ) (G : LS) : embE e he (c • G) = c • embE e he G := by
  rw [ls_smul_eq, map_mul, embE_C, ← ls_smul_eq]

/-- `embE` as a linear map. -/
def embEL : LS →ₗ[ℂ] LS where
  toFun := embE e he
  map_add' := map_add _
  map_smul' := embE_smul e he

include he in
theorem dKt_X_pow_ne : dKt (ι X ^ e) ≠ 0 := by
  rw [← map_pow, dKt_poly, derivative_X_pow]
  exact Found.algebraMap_ne_zero
    (mul_ne_zero (C_ne_zero.2 (by exact_mod_cast he.ne')) (pow_ne_zero _ X_ne_zero))

theorem embE_lser (f : Kt) :
    embE e he (lser f) = lser (compK (ι X ^ e) (dKt_X_pow_ne e he) f) := by
  have key : (embE e he).comp lser = lser.comp
      ((compK (ι X ^ e) (dKt_X_pow_ne e he) : Kt →ₐ[ℂ] Kt) : Kt →+* Kt) := by
    apply IsLocalization.ringHom_ext ℂ[X]⁰
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      show embE e he (lser (algebraMap ℂ Kt c)) = lser (compK (ι X ^ e) (dKt_X_pow_ne e he) (algebraMap ℂ Kt c))
      rw [AlgHom.commutes, lser_algebraMap_C, embE_C]
    · simp only [RingHom.comp_apply]
      show embE e he (lser (ι X)) = lser (compK (ι X ^ e) (dKt_X_pow_ne e he) (ι X))
      rw [compK_X, lser_X, embE_single, map_pow, lser_X, HahnSeries.single_pow, one_pow]
      simp
  exact congrArg (fun F : Kt →+* LS => F f) key

include he in
theorem lser_dKt_X_pow : lser (dKt (ι X ^ e)) = HahnSeries.single ((e : ℤ) - 1) (e : ℂ) := by
  rw [lser_dKt, map_pow, lser_X, HahnSeries.single_pow, one_pow, dLS_single, mul_one]
  congr 1
  · simp
  · simp

theorem dLS_embE (G : LS) :
    dLS (embE e he G) = lser (dKt (ι X ^ e)) * embE e he (dLS G) := by
  rw [lser_dKt_X_pow e he]
  ext m
  rw [dLS_coeff, HahnSeries.coeff_single_mul]
  by_cases hm : (e : ℤ) ∣ m + 1
  · obtain ⟨k, hk⟩ := hm
    rw [hk, embE_coeff_mul, show m - ((e : ℤ) - 1) = e * (k - 1) by linarith, embE_coeff_mul,
      dLS_coeff, show k - 1 + 1 = k by ring]
    have : ((m : ℂ) + 1) = (e : ℂ) * k := by exact_mod_cast hk
    rw [this]; push_cast; ring
  · rw [embE_coeff_not e he G hm, embE_coeff_not e he _ (by
      intro h; apply hm; obtain ⟨k, hk⟩ := h; exact ⟨k + 1, by linarith⟩), mul_zero, mul_zero]

/-- `embE (D G) = (z^* D)(embE G)`. -/
theorem embE_actL (D : Rt) (G : LS) :
    embE e he (actL D G) = actL (zPull (ι X ^ e) (dKt_X_pow_ne e he) D) (embE e he G) := by
  set hx := dKt_X_pow_ne e he
  let S : Rt → Prop := fun D => ∀ G, embE e he (actL D G) = actL (zPull (ι X ^ e) hx D) (embE e he G)
  have hadd : ∀ P Q, S P → S Q → S (P + Q) := by
    intro P Q hP hQ G
    simp only [map_add, actL_add, LinearMap.add_apply, hP G, hQ G]
  have hmul : ∀ P Q, S P → S Q → S (P * Q) := by
    intro P Q hP hQ G
    simp only [map_mul, actL_mul, LinearMap.comp_apply]
    rw [hP, hQ]
  have hc : ∀ c, S (ncR c) := by
    intro c G
    rw [zPull_ncR, actL_ncR, actL_ncR, map_mul, embE_lser]
  have hd : S dR := by
    intro G
    rw [zPull_dR, actL_mul, LinearMap.comp_apply, actL_dR, actL_dR, actL_ncR, dLS_embE, map_inv₀,
      ← mul_assoc, inv_mul_cancel₀ ((_root_.map_ne_zero lser).2 hx), one_mul]
  have hmono : ∀ (n : ℕ) (c : Kt), S (ncR c * dR ^ n) := by
    intro n c
    refine hmul _ _ (hc c) ?_
    induction n with
    | zero => rw [pow_zero, ← map_one ncR]; exact hc 1
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hd
  exact Found.Rt_induction hadd hmono D G

theorem embE_mem_ballLS_iff (N : ℤ) (G : LS) :
    embE e he G ∈ ballLS ((e : ℤ) * N) ↔ G ∈ ballLS N := by
  constructor
  · intro h k hk
    rw [← embE_coeff_mul e he]
    exact h _ (by nlinarith)
  · intro h m hm
    by_cases hd : (e : ℤ) ∣ m
    · obtain ⟨k, rfl⟩ := hd
      rw [embE_coeff_mul]
      exact h k (by
        by_contra hk; push_neg at hk
        have : (e : ℤ) * N ≤ e * k := mul_le_mul_of_nonneg_left hk (by positivity)
        omega)
    · exact embE_coeff_not e he G hd

/-- Series with exponents in `eℤ` come from `ℂ((z))`. -/
theorem exists_embE {F : LS} (hF : ∀ m, F.coeff m ≠ 0 → (e : ℤ) ∣ m) : ∃ G, embE e he G = F := by
  classical
  have he1 : (1 : ℤ) ≤ e := by exact_mod_cast he
  refine ⟨HahnSeries.ofSuppBddBelow (fun k => F.coeff ((e : ℤ) * k)) ?_, ?_⟩
  · refine ⟨min F.order 0, fun k hk => ?_⟩
    have hk' : F.coeff ((e : ℤ) * k) ≠ 0 := hk
    have h1 : F.order ≤ (e : ℤ) * k := HahnSeries.order_le_of_coeff_ne_zero hk'
    by_cases h0 : 0 ≤ k
    · exact le_trans (min_le_right _ _) h0
    · have : (e : ℤ) * k ≤ k := by nlinarith
      exact le_trans (min_le_left _ _) (le_trans h1 this)
  · ext m
    by_cases hd : (e : ℤ) ∣ m
    · obtain ⟨k, rfl⟩ := hd
      rw [embE_coeff_mul]; rfl
    · rw [embE_coeff_not e he _ hd]
      by_contra h
      exact hd (hF m (Ne.symm h))

end E

/-! ## Lattices from dense subspaces -/

/-- Density: elements of every order `≥ K` give `ballLS K' ≤ U ⊔ ballLS N`. -/
theorem ball_le_sup_of_dense {U : Submodule ℂ LS} {K : ℤ}
    (hU : ∀ k ≥ K, ∃ u ∈ U, u ≠ 0 ∧ u.order = k) (N : ℤ) :
    ∀ (d : ℕ) (K' : ℤ), K ≤ K' → N - K' ≤ d → ballLS K' ≤ U ⊔ ballLS N := by
  intro d
  induction d with
  | zero =>
    intro K' _ hK' v hv
    exact Submodule.mem_sup_right (ballLS_mono (by omega) hv)
  | succ d ih =>
    intro K' hK hK' v hv
    obtain ⟨g, hgU, hg0, hgo⟩ := hU K' hK
    have hc : g.coeff K' ≠ 0 := hgo ▸ coeff_order_ne hg0
    set c := v.coeff K' / g.coeff K'
    have hr : v - c • g ∈ ballLS (K' + 1) := by
      intro m hm
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
      rcases (show m < K' ∨ m = K' by omega) with h | h
      · rw [hv m h, (mem_ballLS_iff hg0).2 hgo.ge m h, mul_zero, sub_zero]
      · subst h; simp only [c]; field_simp; ring
    have := ih (K' + 1) (by omega) (by omega) hr
    have e : v = c • g + (v - c • g) := by abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (U.smul_mem c hgU)) this

theorem lattice_of_dense (U : Submodule ℂ LS) {B K : ℤ} (hB : U ≤ ballLS B)
    (hK : ∀ k ≥ K, ∃ u ∈ U, u ≠ 0 ∧ u.order = k) (P Q : Rt)
    (hP : ∀ u ∈ U, actL P u ∈ U) (hQ : ∀ u ∈ U, actL Q u ∈ U) :
    ∃ (L : Submodule ℂ LS) (M : ℕ), ballLS M ≤ L ∧ L ≤ ballLS (-(M : ℤ)) ∧
      (∀ u ∈ L, actL P u ∈ L) ∧ (∀ u ∈ L, actL Q u ∈ L) := by
  obtain ⟨s₁, hs₁⟩ := Indicial.exists_lowerBd P
  obtain ⟨s₂, hs₂⟩ := Indicial.exists_lowerBd Q
  set N : ℤ := max (max K (K - s₁)) (K - s₂)
  have hN1 : K ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN2 : K - s₁ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN3 : K - s₂ ≤ N := le_max_right _ _
  set L := U ⊔ ballLS N
  have dens : ∀ K' ≥ K, ballLS K' ≤ L := fun K' hK' =>
    ball_le_sup_of_dense hK N (N - K').toNat K' hK' (by omega)
  have stab : ∀ (R : Rt) (s : ℤ), Indicial.LowerBd R s → K ≤ N + s →
      (∀ u ∈ U, actL R u ∈ U) → ∀ u ∈ L, actL R u ∈ L := by
    intro R s hs hNs hR u hu
    obtain ⟨y, hy, r, hr, rfl⟩ := Submodule.mem_sup.1 hu
    rw [map_add]
    exact L.add_mem (Submodule.mem_sup_left (hR y hy)) (dens _ hNs (actL_ball hs hr))
  refine ⟨L, N.natAbs + B.natAbs, ?_, ?_, stab P s₁ hs₁ (by linarith [hN2]) hP, stab Q s₂ hs₂ (by linarith [hN3]) hQ⟩
  · exact le_trans (fun v hv => ballLS_mono (by omega) hv) le_sup_right
  · refine sup_le ?_ (fun v hv => ballLS_mono (by omega) hv)
    intro u hu
    exact ballLS_mono (by omega) (hB hu)

end DC1.H1C
