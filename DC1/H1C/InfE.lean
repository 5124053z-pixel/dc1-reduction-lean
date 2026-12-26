import DC1.H1C.InfD
import DC1.ThmX.Nodes
import DC1.ThmX.Steps

/-!
# Sub-node 3: a stable lattice at `z = 0` (`x = ∞`)

With `x = c + 1/s` (so `z = s^e`) and `t = 1/x = s/(1 + cs)`:

1. `Û = U_1(β₀)` for `ιInf T` (`t`-coordinate), `β₀` a root of the indicial polynomial; its class
   set `I` (`classSet_U1_inf`) is nonempty; pick `r ∈ I`.
2. `ψ` (`t = wS(s)`) carries `Û` to a space stable under `gaugeR g₁ (xS^* T)`,
   `g₁ = β₀/s + O(1)`.
3. Multiplication by `h⁻¹`, `h = s^r E`, turns `g₁` into `G = eβ/s + ν`, `ν = xS'·μ₀(xS) = γ/s + O(1)`,
   `β = (β₀ + r - γ)/e`; then `gaugeR G (xS^* T) = (s^e)^*(gaugeR (φ₁ + β/z) T_z)` (`target_eq`).
4. `π_0` (rotation average, commutes with `(s^e)^*`-operators) keeps the exponents `≡ 0 (mod e)`.
5. The result is `G(s^e)`-shaped (`embE`), giving a stable subspace of `ℂ((z))`, bounded below, with
   elements of every large order; `lattice_of_dense` gives the lattice.
-/

noncomputable section

namespace DC1.H1C

open DC1 DC1.HalfInt DC1.H1Band DC1.H1B AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity
  OreLocalization Polynomial
open scoped nonZeroDivisors

local notation "ι" => algebraMap ℂ[X] Kt

set_option synthInstance.maxHeartbeats 400000

/-! ## The operator identity -/

theorem compK_xS_zK (c : ℂ) (e : ℕ) : compK (xS c) (dKt_xS_ne c) (zK c e) = ι X ^ e := by
  have h1 : compK (xS c) (dKt_xS_ne c) (uK c) = (ι X)⁻¹ := by
    rw [uK, compK_algebraMap, map_sub, aeval_X, aeval_C, xS]
    ring
  rw [zK, map_inv₀, map_pow, h1, inv_pow, inv_inv]

theorem dKt_betaT_pow (e : ℕ) (he : 0 < e) (β : ℂ) :
    dKt (ι X ^ e) * compK (ι X ^ e) (dKt_X_pow_ne e he) (betaT β) = betaT ((e : ℂ) * β) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hX := X_ne_zeroK
  rw [Derivation.leibniz_pow, dKt_X, betaT, betaT, map_mul (compK _ _), AlgHom.commutes, map_inv₀,
    compK_X, map_mul, map_natCast, Nat.add_sub_cancel, smul_eq_mul, mul_one, nsmul_eq_mul, pow_succ]
  push_cast
  field_simp

theorem target_eq (c : ℂ) (e : ℕ) (he : 0 < e) (μ φ₁ m : Kt)
    (hφ₁ : μ + dKt (zK c e) * compK (zK c e) (dKt_zK_ne_zero c he) φ₁ = m)
    (P Pz : Rt) (hP : zPull (zK c e) (dKt_zK_ne_zero c he) Pz = gaugeR μ P) (β : ℂ) :
    zPull (ι X ^ e) (dKt_X_pow_ne e he) (gaugeR (φ₁ + betaT β) Pz) =
      gaugeR (betaT ((e : ℂ) * β) + dKt (xS c) * compK (xS c) (dKt_xS_ne c) m)
        (zPull (xS c) (dKt_xS_ne c) P) := by
  have hXe := compK_xS_zK c e
  have hZ : zPull (ι X ^ e) (dKt_X_pow_ne e he) Pz = zPull (xS c) (dKt_xS_ne c) (gaugeR μ P) := by
    rw [← hP, zPull_comp]; exact zPull_congr hXe.symm _ _ _
  rw [zPull_gaugeR, hZ, zPull_gaugeR, gaugeR_gaugeR]
  refine congrArg (fun m => gaugeR m (zPull (xS c) (dKt_xS_ne c) P)) ?_
  have hcomp : ∀ f, compK (ι X ^ e) (dKt_X_pow_ne e he) f =
      compK (xS c) (dKt_xS_ne c) (compK (zK c e) (dKt_zK_ne_zero c he) f) := fun f => by
    rw [compK_comp]; exact compK_congr hXe.symm _ _ f
  have hd : dKt (ι X ^ e) = compK (xS c) (dKt_xS_ne c) (dKt (zK c e)) * dKt (xS c) := by
    rw [← hXe, dKt_compK]
  have hm := congrArg (compK (xS c) (dKt_xS_ne c)) hφ₁
  rw [map_add, map_mul] at hm
  rw [map_add (compK (ι X ^ e) (dKt_X_pow_ne e he)), mul_add, dKt_betaT_pow e he, hcomp φ₁, ← hm, hd]
  ring

/-! ## Projections -/

theorem hasOrd_piR {e : ℕ} {r : ℤ} {u : LS} {n : ℤ} (hu : HasOrd u n) (hn : n % (e : ℤ) = r % e) :
    HasOrd (piR e r u) n :=
  hasOrd_of_coeff (piR_mem_ballLS e r hu.1) (by rw [piR_coeff, if_pos hn]; exact hu.coeff_ne)

theorem piR_zero_dvd (e : ℕ) (u : LS) (m : ℤ) (hm : (piR e 0 u).coeff m ≠ 0) : (e : ℤ) ∣ m := by
  rw [piR_coeff] at hm
  split_ifs at hm with h
  · exact Int.dvd_of_emod_eq_zero (by rw [h]; simp)
  · exact absurd rfl hm

theorem hasOrd_embE {e : ℕ} (he : 0 < e) {G : LS} {k : ℤ} (h : HasOrd (embE e he G) ((e : ℤ) * k)) :
    HasOrd G k := by
  refine ⟨(embE_mem_ballLS_iff e he k G).1 h.1, fun h' => h.2 ?_⟩
  have := (embE_mem_ballLS_iff e he (k + 1) G).2 h'
  exact ballLS_mono (by nlinarith) this

/-! ## The main construction -/

/-- `ψ_{wS}` as a linear map. -/
def psiS (c : ℂ) : LS →ₗ[ℂ] LS where
  toFun := psi (lser (wS c)) (lser_wS_mem c) (lser_wS_ne c)
  map_add' := map_add _
  map_smul' := psi_smul (lser_wS_mem c) (lser_wS_ne c)

/-- Multiplication as a linear map. -/
def mulL (h : LS) : LS →ₗ[ℂ] LS where
  toFun v := h * v
  map_add' u v := mul_add h u v
  map_smul' a u := by simp only [RingHom.id_apply, ls_smul_eq]; ring

set_option maxHeartbeats 1000000 in
theorem renorm_inf_core (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (X : XSide y a b a' b') (c : ℂ) (μ : Kt) (he : 0 < e) (Tz Vz : Rt)
    (hT : zPull (zK c e) (dKt_zK_ne_zero c he) Tz = gaugeR μ X.T)
    (hV : zPull (zK c e) (dKt_zK_ne_zero c he) Vz = gaugeR μ X.V) (φ₁ : Kt)
    (hφ₁ : μ + dKt (zK c e) * compK (zK c e) (dKt_zK_ne_zero c he) φ₁ = muZero X) :
    ∃ β : ℂ, ∃ (L : Submodule ℂ LS) (M : ℕ), ballLS M ≤ L ∧ L ≤ ballLS (-(M : ℤ)) ∧
      (∀ u ∈ L, actL (gaugeR (φ₁ + betaT β) Tz) u ∈ L) ∧
      (∀ u ∈ L, actL (gaugeR (φ₁ + betaT β) Vz) u ∈ L) := by
  obtain ⟨-, -, -, -, -, -, -, ha, hab, -, -, -, -, -, -, -⟩ := id hy
  -- 1. `β₀`, `Û`, `r`
  set w := b - a with hwdef
  have hwz : (w : ℤ) = (b : ℤ) - a := by rw [hwdef]; push_cast [hab.le]; ring
  set M := ThmX.ιInf X.T
  have hlow : HasLowestShift M (-(w : ℤ)) := Sec5B.xside_low X hab
  have hdeg : (shiftPoly M (-(w : ℤ))).natDegree = a := by
    have h2 := (ThmX.hasLowestShift_ιInf X.lowT.1).2
    rw [← hwz] at h2
    rw [h2, natDegree_comp, natDegree_neg, natDegree_X, mul_one]
    have := X.lowT.2
    rw [← hwz] at this
    exact this
  have hf : shiftPoly M (-(w : ℤ)) ≠ 0 := hlow.1
  obtain ⟨β₀, hβ₀⟩ := Complex.exists_root (f := shiftPoly M (-(w : ℤ))) (by
    rw [degree_eq_natDegree hf, hdeg]; exact_mod_cast ha)
  have hU : U1 β₀ M ≠ ⊥ := by
    obtain ⟨u, hu0, hu⟩ := Indicial.exists_ker_of_root β₀ M _ hlow hβ₀
    intro hbot
    have hk : Indicial.toLS u ∈ kerT β₀ M := (Indicial.mem_kerT_iff β₀ M u).2 hu
    have := kerT_le_U1 β₀ M hk
    rw [hbot, Submodule.mem_bot] at this
    exact hu0 (congrArg Indicial.ofLS this)
  obtain ⟨I, ⟨hIe, N, hN⟩, hIne⟩ := ThmX.classSet_U1_inf hy X β₀
  obtain ⟨r, hrI⟩ := hIne hU
  have hre : r < e := Finset.mem_range.1 (hIe hrI)
  have hpos : ∀ k : ℤ, 0 ≤ k → N ≤ k → ∃ u ∈ U1 β₀ M, HasOrd u ((e : ℤ) * k + r) := by
    intro k hk0 hkN
    have hmod : ((e : ℤ) * k + r) % e = r := by
      rw [Int.add_comm, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have : (e : ℤ) * k + r ∈ positions (U1 β₀ M) := by
      have he1 : (1 : ℤ) ≤ e := by exact_mod_cast he
      refine (hN _ (by nlinarith)).2 ?_
      rw [hmod]; simpa using hrI
    obtain ⟨u, hu, hu0, hn⟩ := this
    exact ⟨u, hu, hn ▸ hasOrd_order hu0⟩
  obtain ⟨N₀, hN₀⟩ := ThmX.lowerBd_U1_inf hy X β₀
  have hbd : ∀ u ∈ U1 β₀ M, u ∈ ballLS N₀ := by
    intro u hu
    by_cases hu0 : u = 0
    · rw [hu0]; exact zero_mem_ballLS _
    · exact (mem_ballLS_iff hu0).2 (hN₀ _ ⟨u, hu, hu0, rfl⟩)
  -- stability of `Û`
  have hstT : ∀ u ∈ U1 β₀ M, actL (gaugeR (betaT β₀) M) u ∈ U1 β₀ M := fun u hu => by
    rw [← actR_eq_actL]; exact ThmX.actT_mem_U1 hu
  have hstV : ∀ u ∈ U1 β₀ M, actL (gaugeR (betaT β₀) (ThmX.ιInf X.V)) u ∈ U1 β₀ M :=
    fun u hu => by rw [← actR_eq_actL]; exact Sec5B.U1_Q (Sec5B.xside_comm X) hu
  -- 2–3. the gauges
  set ν := dKt (xS c) * compK (xS c) (dKt_xS_ne c) (muZero X) with hν
  set g₁ := dKt (wS c) * compK (wS c) (dKt_wS_ne c) (betaT β₀) with hg₁
  set γ := (lser ν).coeff (-1)
  set β : ℂ := (β₀ + r - γ) / e with hβ
  have heC : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have heβ : (e : ℂ) * β = β₀ + r - γ := by rw [hβ]; field_simp
  set G := betaT ((e : ℂ) * β) + ν with hG
  have hnb : lser ν ∈ ballLS (-1) := nu_bound X ha c
  have hν0 : lser ν - HahnSeries.single (-1) γ ∈ ballLS 0 := by
    intro m hm
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_single]
    rcases (show m < -1 ∨ m = -1 by omega) with h | h
    · rw [hnb m h, if_neg (by omega), sub_zero]
    · subst h; rw [if_pos rfl, sub_self]
  have hgauge : lser (G - g₁) - HahnSeries.single (-1) ((r : ℤ) : ℂ) ∈ ballLS 0 := by
    have e1 : lser (G - g₁) - HahnSeries.single (-1) ((r : ℤ) : ℂ) =
        (lser ν - HahnSeries.single (-1) γ) - (lser g₁ - HahnSeries.single (-1) β₀) := by
      rw [hG, map_sub, map_add, lser_betaT']
      ext n
      simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_single]
      split_ifs with hn
      · rw [heβ]; push_cast; ring
      · ring
    rw [e1]
    exact Submodule.sub_mem _ hν0 (g1_bound c β₀)
  obtain ⟨h, hh0, hhr, hhi, hact⟩ := gauge_space (G - g₁) r hgauge
  -- the target operators
  have htarget : ∀ (P Pz : Rt), zPull (zK c e) (dKt_zK_ne_zero c he) Pz = gaugeR μ P →
      gaugeR (G - g₁) (zPull (wS c) (dKt_wS_ne c) (gaugeR (betaT β₀) (ThmX.ιInf P))) =
        zPull (ι Polynomial.X ^ e) (dKt_X_pow_ne e he) (gaugeR (φ₁ + betaT β) Pz) := by
    intro P Pz hP
    rw [target_eq c e he μ φ₁ (muZero X) hφ₁ P Pz hP β, zPull_gaugeR, ← zPull_xS_eq,
      gaugeR_gaugeR]
    refine congrArg (fun m => gaugeR m (zPull (xS c) (dKt_xS_ne c) P)) ?_
    rw [hG, hg₁, hν]; ring
  -- 4. the composite map
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ e := ⟨_, Complex.isPrimitiveRoot_exp e he.ne'⟩
  set Φ : LS →ₗ[ℂ] LS := (piR e 0).comp ((mulL h⁻¹).comp (psiS c)) with hΦd
  have hrot : ∀ D : Rt, ∀ k : ℕ, ∀ hk : ζ ^ k ≠ 0,
      rotR (ζ ^ k) hk (zPull (ι Polynomial.X ^ e) (dKt_X_pow_ne e he) D) =
        zPull (ι Polynomial.X ^ e) (dKt_X_pow_ne e he) D := fun D k hk =>
    rotR_zPull_pow _ _ hk (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) D
  have hΦ : ∀ (P Pz : Rt), zPull (zK c e) (dKt_zK_ne_zero c he) Pz = gaugeR μ P → ∀ u,
      Φ (actL (gaugeR (betaT β₀) (ThmX.ιInf P)) u) =
        actL (zPull (ι Polynomial.X ^ e) (dKt_X_pow_ne e he) (gaugeR (φ₁ + betaT β) Pz)) (Φ u) := by
    intro P Pz hP u
    rw [hΦd]
    show piR e 0 (h⁻¹ * psi (lser (wS c)) (lser_wS_mem c) (lser_wS_ne c) (actL _ u)) =
      actL _ (piR e 0 (h⁻¹ * psi (lser (wS c)) (lser_wS_mem c) (lser_wS_ne c) u))
    rw [intertwine_gen (dKt_wS_ne c) (lser_wS_mem c) (lser_wS_ne c), ← hact, htarget P Pz hP, piR_actL he hζ 0 _ (hrot _)]
  set W₃ := (U1 β₀ M).map Φ
  have hW₃ : ∀ (P Pz : Rt), zPull (zK c e) (dKt_zK_ne_zero c he) Pz = gaugeR μ P →
      (∀ u ∈ U1 β₀ M, actL (gaugeR (betaT β₀) (ThmX.ιInf P)) u ∈ U1 β₀ M) →
      ∀ v ∈ W₃, actL (zPull (ι Polynomial.X ^ e) (dKt_X_pow_ne e he) (gaugeR (φ₁ + betaT β) Pz)) v ∈ W₃ := by
    rintro P Pz hP hst _ ⟨u, hu, rfl⟩
    rw [← hΦ P Pz hP]
    exact Submodule.mem_map_of_mem (hst u hu)
  have hΦord : ∀ u : LS, ∀ k : ℤ, HasOrd u ((e : ℤ) * k + r) → HasOrd (Φ u) ((e : ℤ) * k) := by
    intro u k hu
    have h1 := hasOrd_psi (lser_wS_mem c) (lser_wS_ne c) (lser_wS_coeff c) hu
    have h2 := hasOrd_mul hhi h1
    rw [show -(r : ℤ) + ((e : ℤ) * k + r) = (e : ℤ) * k by ring] at h2
    rw [hΦd]
    exact hasOrd_piR h2 (by simp)
  have hΦbd : ∀ u ∈ U1 β₀ M, Φ u ∈ ballLS (N₀ - r) := by
    intro u hu
    have h1 := (psi_mem_ballLS_iff (lser_wS_mem c) (lser_wS_ne c) (lser_wS_coeff c) N₀ u).2
      (hbd u hu)
    have h2 := mul_mem_ballLS hhi.1 h1
    rw [hΦd]
    exact piR_mem_ballLS e 0 (ballLS_mono (by omega) h2)
  -- 5. descent and lattice
  set U := W₃.comap (embEL e he)
  have hUmem : ∀ G, G ∈ U ↔ embE e he G ∈ W₃ := fun G => Iff.rfl
  have hUst : ∀ (P Pz : Rt), zPull (zK c e) (dKt_zK_ne_zero c he) Pz = gaugeR μ P →
      (∀ u ∈ U1 β₀ M, actL (gaugeR (betaT β₀) (ThmX.ιInf P)) u ∈ U1 β₀ M) →
      ∀ G ∈ U, actL (gaugeR (φ₁ + betaT β) Pz) G ∈ U := by
    intro P Pz hP hst G hG
    rw [hUmem, embE_actL]
    exact hW₃ P Pz hP hst _ hG
  set B : ℤ := min (N₀ - r) 0
  have hUB : U ≤ ballLS B := by
    intro G hG
    obtain ⟨u, hu, hFu⟩ := hG
    have h1 : embE e he G ∈ ballLS (N₀ - r) := by
      have : embE e he G = Φ u := hFu.symm
      rw [this]; exact hΦbd u hu
    refine (embE_mem_ballLS_iff e he B G).1 (ballLS_mono ?_ h1)
    simp only [B]
    have he1 : (1 : ℤ) ≤ e := by exact_mod_cast he
    rcases le_total (N₀ - r) 0 with h0 | h0
    · rw [min_eq_left h0]; nlinarith
    · rw [min_eq_right h0, mul_zero]; exact h0
  have hUdense : ∀ k ≥ max N 0, ∃ G ∈ U, G ≠ 0 ∧ G.order = k := by
    intro k hk
    obtain ⟨u, hu, hord⟩ := hpos k (le_trans (le_max_right _ _) hk) (le_trans (le_max_left _ _) hk)
    have hF := hΦord u k hord
    obtain ⟨G, hG⟩ := exists_embE e he (F := Φ u) (fun m hm => by
      rw [hΦd] at hm
      exact piR_zero_dvd e _ m hm)
    have hGU : G ∈ U := by rw [hUmem, hG]; exact Submodule.mem_map_of_mem hu
    have hGo : HasOrd G k := hasOrd_embE he (by rw [hG]; exact hF)
    exact ⟨G, hGU, hGo.ne_zero, HasOrd.order_eq hGo⟩
  obtain ⟨L, M', h1, h2, h3, h4⟩ := lattice_of_dense U hUB hUdense _ _
    (hUst X.T Tz hT hstT) (hUst X.V Vz hV hstV)
  exact ⟨β, L, M', h1, h2, h3, h4⟩

end DC1.H1C
