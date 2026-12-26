import DC1.Indicial.Star
import DC1.Indicial.HalfIntBridge
import DC1.Sec5B.Calib

/-!
# Calibration of `c₀` (Proposition `C:prop:calib`, `ι(W₀) = 0`)

At `β = 0`, `W = span {t-expansions of W₀ = Wsp x.I}` is `B`-stable, has a lower bound, and
`dim W/W_{≥N} = N` for large `N` (`IndexZero`). With all classes this forces
`c₀ = -(e-1)/(2e)` in `star_core`.
-/

noncomputable section

namespace DC1.Indicial

open DC1 DC1.HalfInt Polynomial DC1.Sec5B

attribute [-instance] Indicial.instModuleK

variable {x : CElt} {Pt Qt : Rt} {w e : ℕ}

theorem act_lser (L : Rt) (f : Kt) :
    act (scalN 0) L (ofLS (HalfInt.lser f)) = ofLS (HalfInt.lser (DC1.act L f)) := by
  have h1 := actM_Cl 0 L (ofLS (HalfInt.lser f))
  rw [toLS_ofLS, actM_Cl_lser] at h1
  have h2 := congrFun h1 0
  simp only [Cl, LinearMap.coe_single, Pi.single_eq_same] at h2
  rw [h2, ofLS_toLS]

theorem cf_ofLS_lser (f : Kt) (n : ℤ) : cf (ofLS (HalfInt.lser f)) n = coeff0 f n := rfl

theorem act_mem_Wsp_Q' (y : CElt) {Qt : Rt} (hQ : ιR Qt = y.Q) {g : Kt} (hg : g ∈ Wsp y.I) :
    DC1.act Qt g ∈ Wsp y.I := by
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

/-- `W₀` inside `T_0`. -/
def Wcal (x : CElt) : Submodule ℂ (TV ℂ) :=
  Submodule.span ℂ ((fun f => ofLS (HalfInt.lser f)) '' (Wsp x.I : Set Kt))

theorem Wcal_stable (x : CElt) {Z : Rt} (hZ : ∀ g ∈ Wsp x.I, DC1.act Z g ∈ Wsp x.I) :
    ∀ u ∈ Wcal x, act (scalN 0) Z u ∈ Wcal x := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, hf, rfl⟩ := hu
    rw [act_lser]; exact Submodule.subset_span ⟨_, hZ f hf, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu

theorem Wcal_bdd {x : CElt} {B : ℤ} (hB : ∀ g ∈ Wsp x.I, Aprime.Van B g) :
    ∀ u ∈ Wcal x, Ge B u := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, hf, rfl⟩ := hu
    intro n hn; rw [cf_ofLS_lser]; exact hB f hf n hn
  | zero => exact ge_zero B
  | add u v _ _ hu hv => exact ge_add hu hv
  | smul c u _ hu => exact ge_smul c hu

/-- The restriction `(ℤ → ℂ) → (Ico B K → ℂ)`. -/
def resI (B K : ℤ) : (ℤ → ℂ) →ₗ[ℂ] (Finset.Ico B K → ℂ) where
  toFun g k := g k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_Wcal {x : CElt} {B : ℤ} (hB : ∀ g ∈ Wsp x.I, Aprime.Van B g) (K : ℤ)
    (hBK : B ≤ K) :
    Module.finrank ℂ (truncS (Wcal x) B K) =
      Module.finrank ℂ (Submodule.span ℂ (trunc0 K '' (Wsp x.I : Set Kt))) := by
  set S := Submodule.span ℂ (trunc0 K '' (Wsp x.I : Set Kt))
  have hSv : ∀ g ∈ S, ∀ n, (n < B ∨ K ≤ n) → g n = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨f, hf, rfl⟩ := hg
      intro n hn
      simp only [trunc0]
      split_ifs with h
      · exact hB f hf n (by omega)
      · rfl
    | zero => intro n _; rfl
    | add g g' _ _ h1 h2 => intro n hn; simp [h1 n hn, h2 n hn]
    | smul c g _ h1 => intro n hn; simp [h1 n hn]
  have hinf : Wcal x ⊓ geS B = Wcal x :=
    inf_eq_left.2 fun u hu => Wcal_bdd hB u hu
  have hmap : truncS (Wcal x) B K = S.map (resI B K) := by
    rw [truncS, hinf, Wcal, Submodule.map_span, Submodule.map_span, ← Set.image_comp,
      ← Set.image_comp]
    congr 1
    refine Set.image_congr fun f hf => ?_
    funext k
    simp only [Function.comp_apply, resI, LinearMap.coe_mk, AddHom.coe_mk, win, trunc0,
      cf_ofLS_lser, if_pos (Finset.mem_Ico.1 k.2).2]
  rw [hmap]
  have hinj : Function.Injective ((resI B K).domRestrict S) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    apply Subtype.ext
    funext n
    by_cases hn : n < B ∨ K ≤ n
    · exact hSv g g.2 n hn
    · have := congrFun hg ⟨n, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
      simpa [resI] using this
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj]

open Classical in
/-- `PosT` holds at every large position of `Wcal`. -/
theorem posT_Wcal (h : At0 x Pt Qt w e) :
    ∃ B N₁ : ℤ, (∀ u ∈ Wcal x, Ge B u) ∧ (∀ n ≥ N₁, PosT (Wcal x) n) ∧
      ∀ K ≥ N₁, Module.finrank ℂ (Uq (Wcal x) K) = K := by
  obtain ⟨B, hB⟩ := Aprime.Wsp_bdd x h.real
  obtain ⟨N₀, hN₀⟩ := h.index
  have hdim : ∀ K ≥ max B N₀, Module.finrank ℂ (Uq (Wcal x) K) = K ∧
      ((((Finset.Ico B K).filter (PosT (Wcal x))).card : ℕ) : ℤ) = K := by
    intro K hK
    have h1 := finrank_Uq_pos (Wcal x) B (Wcal_bdd hB) K (by omega)
    have h2 := finrank_win (Wcal x) B K (by omega)
    have h3 := finrank_Wcal hB K (by omega)
    have h4 := hN₀ K (by omega)
    rw [h3] at h2
    rw [h1]
    refine ⟨by omega, by omega⟩
  refine ⟨B, max B N₀, Wcal_bdd hB, fun n hn => ?_, fun K hK => (hdim K hK).1⟩
  by_contra hp
  have ha := (hdim n hn).2
  have hb := (hdim (n + 1) (by omega)).2
  have hI : Finset.Ico B (n + 1) = insert n (Finset.Ico B n) := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hI, Finset.filter_insert, if_neg hp] at hb
  omega

theorem finrank_toK (W : Submodule ℂ (TV ℂ)) (N : ℤ) :
    Module.finrank ℂ (toK W ⧸ (geK (𝕜 := ℂ) N).comap (toK W).subtype) =
      Module.finrank ℂ (Uq W N) := rfl

theorem sum_range_cast (e : ℕ) : (2 : ℂ) * ∑ i ∈ Finset.range e, (i : ℂ) = e * (e - 1) := by
  induction e with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- `star_core` with the calibrated constant `c₀ = -(e-1)/(2e)`. -/
theorem star_formula (h : At0 x Pt Qt w e) (β : ℂ) (W : Submodule ℂ (TV ℂ))
    (hWP : ∀ u ∈ W, act (scalN β) Pt u ∈ W) (hWQ : ∀ u ∈ W, act (scalN β) Qt u ∈ W)
    (i₀ : ℤ) (hi₀ : ∀ u ∈ W, Ge i₀ u) (I : Finset ℕ) (hI : I ⊆ Finset.range e) (N₁ : ℤ)
    (hpos : ∀ n ≥ N₁, PosT W n ↔ (n % (e : ℤ)).toNat ∈ I) :
    ∃ N₂ : ℤ, ∀ N ≥ N₂, (e : ℤ) ∣ N →
      (Module.finrank ℂ (Uq W N) : ℂ) = ∑ i ∈ I, ((β + N + i) / e - ((e : ℂ) - 1) / (2 * e)) := by
  have he : 0 < e := h.epos
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  obtain ⟨c₀, hc⟩ := star_core h
  have hc₀ : c₀ = -((e : ℂ) - 1) / (2 * e) := by
    obtain ⟨B, N₁', hB, hP, hK⟩ := posT_Wcal h
    obtain ⟨N₂, hN₂⟩ := hc 0 (Wcal x)
      (Wcal_stable x fun g hg => Aprime.act_mem_Wsp x h.hP hg)
      (Wcal_stable x fun g hg => act_mem_Wsp_Q' x h.hQ hg) B hB (Finset.range e) subset_rfl N₁'
      (fun n hn => ⟨fun _ => Finset.mem_range.2 (by
          have := Int.emod_lt_of_pos n (by exact_mod_cast he : (0 : ℤ) < e)
          have := Int.emod_nonneg n (by exact_mod_cast he.ne' : (e : ℤ) ≠ 0)
          omega), fun _ => hP n hn⟩)
    set N : ℤ := e * (|N₂| + |N₁'|) with hN
    have hNs : |N₂| + |N₁'| ≤ N := by
      have : (1 : ℤ) ≤ e := by exact_mod_cast he
      have := abs_nonneg N₂; have := abs_nonneg N₁'
      rw [hN]; nlinarith
    have hN2 := le_abs_self N₂
    have hN1 := le_abs_self N₁'
    have hA1 := abs_nonneg N₂
    have hA2 := abs_nonneg N₁'
    have h1 := hN₂ N (by omega) ⟨_, hN⟩
    rw [finrank_toK] at h1
    have hK' : ((Module.finrank ℂ (Uq (Wcal x) N) : ℕ) : ℂ) = (N : ℂ) := by
      have := hK N (by omega)
      exact_mod_cast this
    rw [hK'] at h1
    set S := ∑ i ∈ Finset.range e, (i : ℂ)
    have h2 : ∑ i ∈ Finset.range e, ((0 + (N : ℂ) + i) / e + c₀) = e * (N / e + c₀) + S / e := by
      have : ∀ i : ℕ, (0 + (N : ℂ) + i) / e + c₀ = (N / e + c₀) + (i : ℂ) / e := fun i => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        S, Finset.sum_div]
      ring
    have hs := sum_range_cast e
    have h3 : (e : ℂ) * c₀ + S / e = 0 := by
      have := h1
      rw [h2, mul_add, mul_div_cancel₀ _ he'] at this
      linear_combination -this
    field_simp at h3
    have h4 : (e : ℂ) * (2 * e * c₀ + (e - 1)) = 0 := by linear_combination 2 * h3 - hs
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact absurd h5 he'
    rw [eq_div_iff (mul_ne_zero two_ne_zero he')]
    linear_combination h5
  obtain ⟨N₂, hN₂⟩ := hc β W hWP hWQ i₀ hi₀ I hI N₁ hpos
  refine ⟨N₂, fun N hN hNe => ?_⟩
  rw [← finrank_toK, hN₂ N hN hNe, hc₀]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end DC1.Indicial
