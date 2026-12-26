import DC1.Indicial.TraceC
import DC1.Indicial.Lagrange
import DC1.Sec5B.Ct
import DC1.Indicial.E1

/-!
# Proposition `prop:star`: `kβ + Σ_{i∈I} i - k(e-1)/2 ∈ eℤ`

`star_core`: for every `B`-stable `W ⊂ T_β` with a common lower bound and class set `I`,
`dim W/W_{≥N} = Σ_{i∈I} ((β+N+i)/e + c₀)` for `N ≡ 0 (e)` large, with one constant `c₀`
(`trace_formula_C` + `bdryF_eq`; the approximate eigenvectors come from `exists_approx`).
-/

noncomputable section

namespace DC1.Indicial

open DC1 Polynomial DC1.Sec5B

attribute [-instance] Indicial.instModuleK

set_option synthInstance.maxHeartbeats 400000

/-! ## Generalities -/

theorem stable_Bt {β : ℂ} {Pt Qt : Rt} {W : Submodule ℂ (TV ℂ)}
    (hP : ∀ u ∈ W, act (scalN β) Pt u ∈ W) (hQ : ∀ u ∈ W, act (scalN β) Qt u ∈ W)
    {z : Rt} (hz : z ∈ Bt Pt Qt) : ∀ u ∈ W, act (scalN β) z u ∈ W := by
  induction hz using Subring.closure_induction with
  | mem z hz =>
    rcases hz with hz | ⟨c, rfl⟩
    · rcases hz with rfl | hz
      · exact hP
      · rw [Set.mem_singleton_iff] at hz; subst hz; exact hQ
    · intro u hu; rw [act_cst]; exact W.smul_mem c hu
  | zero => intro u _; rw [map_zero]; exact W.zero_mem
  | one => intro u hu; rw [map_one]; exact hu
  | add z z' _ _ h1 h2 =>
    intro u hu; rw [map_add, LinearMap.add_apply]; exact W.add_mem (h1 u hu) (h2 u hu)
  | neg z _ h1 => intro u hu; rw [map_neg, LinearMap.neg_apply]; exact W.neg_mem (h1 u hu)
  | mul z z' _ _ h1 h2 =>
    intro u hu; rw [map_mul, Module.End.mul_apply]; exact h1 _ (h2 u hu)

theorem ιR_mem_E (x : CElt) {Pt Qt : Rt} (hP : ιR Pt = x.P) (hQ : ιR Qt = x.Q) {z : Rt}
    (hz : z ∈ Bt Pt Qt) : ιR z ∈ x.E := by
  induction hz using Subring.closure_induction with
  | mem z hz =>
    rcases hz with hz | ⟨c, rfl⟩
    · rcases hz with rfl | hz
      · rw [hP]; exact Subfield.subset_closure (Algebra.subset_adjoin (Set.mem_insert _ _))
      · rw [Set.mem_singleton_iff] at hz; subst hz; rw [hQ]
        exact Subfield.subset_closure (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl))
    · rw [ιR_cst]; exact Subfield.subset_closure (Subalgebra.algebraMap_mem _ c)
  | zero => rw [map_zero]; exact x.E.zero_mem
  | one => rw [map_one]; exact x.E.one_mem
  | add z z' _ _ h1 h2 => rw [map_add]; exact x.E.add_mem h1 h2
  | neg z _ h1 => rw [map_neg]; exact x.E.neg_mem h1
  | mul z z' _ _ h1 h2 => rw [map_mul]; exact x.E.mul_mem h1 h2

theorem ι0_mem_Et0 (x : CElt) {Pt Qt : Rt} (hP : ιR Pt = x.P) (hQ : ιR Qt = x.Q) {z : Rt}
    (hz : z ∈ Bt Pt Qt) : ι0 z ∈ Et0 x :=
  ⟨ιR z, ιR_mem_E x hP hQ hz, ι0D_ιR z⟩

theorem act_loc {β : ℂ} {L : Rt} {s₀ : ℤ} (hL : LowerBd L s₀) {M : ℤ} (u v : TV ℂ)
    (hu : Ge M u) (hv : Ge M v) (p : ℤ) (h : ∀ n, n + s₀ ≤ p → cf u n = cf v n) :
    cf (act (scalN β) L u) p = cf (act (scalN β) L v) p := by
  rw [cf_act _ L u M s₀ hu hL, cf_act _ L v M s₀ hv hL]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [h n (by have := (Finset.mem_Icc.1 hn).2; omega)]

theorem act_lead {β : ℂ} {L : Rt} {s₀ : ℤ} (hL : LowerBd L s₀) {m : ℤ} (u : TV ℂ)
    (hu : Ge m u) :
    cf (act (scalN β) L u) (m + s₀) = (shiftPoly L s₀).eval (β + m) * cf u m := by
  rw [cf_act _ L u m s₀ hu hL, show m + s₀ - s₀ = m by ring, Finset.Icc_self,
    Finset.sum_singleton, show m + s₀ - m = s₀ by ring, aeval_scalN]
  congr 1
  rw [aeval_def, eval₂_comp, shX]
  simp [eval₂_eq_eval_map]

theorem lowerBd_of_low {L : Rt} {s : ℤ} (h : H1Skew.Low (ι0 L) s) : LowerBd L s := by
  have hs : ∀ k < s, shiftPoly L k = 0 := fun k hk => by
    by_contra hne
    have := h k hk
    rw [cf_ι0] at this
    exact comp_negX_ne_zero hne
      (by rwa [map_eq_zero_iff _ (IsFractionRing.injective ℂ[X] Kt)] at this)
  intro j k hk
  have := coeff0_eq_zero_of_shiftPoly L (k - j) (hs _ (by omega)) j
  rwa [sub_add_cancel] at this

open Classical in
theorem count_shift {W : Submodule ℂ (TV ℂ)} {e : ℕ} {h₀ : ℤ} (hdvd : (e : ℤ) ∣ h₀)
    {I : Finset ℕ} {N₁ : ℤ} (hpos : ∀ n ≥ N₁, PosT W n ↔ (n % (e : ℤ)).toNat ∈ I) {M K : ℤ}
    (hM : N₁ ≤ M) (hMh : N₁ ≤ M + h₀) :
    ((Finset.Ico M K).filter (PosT W)).card =
      ((Finset.Ico (M + h₀) (K + h₀)).filter (PosT W)).card := by
  have hcl : ∀ n : ℤ, (n + h₀) % (e : ℤ) = n % (e : ℤ) := fun n =>
    Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (by simpa using hdvd))
  refine Finset.card_nbij' (fun n => n + h₀) (fun n => n - h₀) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico] at hn ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [hpos _ (by omega), hcl]; exact (hpos n (by omega)).1 hn.2
  · intro n hn
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ico] at hn ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [hpos _ (by omega), ← hcl (n - h₀), sub_add_cancel]; exact (hpos n (by omega)).1 hn.2
  · intro n _; simp
  · intro n _; simp

/-! ## The core -/

variable {x : CElt} {Pt Qt : Rt} {w e : ℕ}

/-- `W ⊂ T_β` as a submodule for the `𝕜`-structure of `TV ℂ` (the same module). -/
def toK (W : Submodule ℂ (TV ℂ)) : @Submodule ℂ (TV ℂ) _ _ (instModuleK (𝕜 := ℂ)) := W

theorem star_core (h : HalfInt.At0 x Pt Qt w e) : ∃ c₀ : ℂ, ∀ (β : ℂ) (W : Submodule ℂ (TV ℂ)),
    (∀ u ∈ W, act (scalN β) Pt u ∈ W) → (∀ u ∈ W, act (scalN β) Qt u ∈ W) →
    ∀ i₀ : ℤ, (∀ u ∈ W, Ge i₀ u) →
    ∀ I : Finset ℕ, I ⊆ Finset.range e → ∀ N₁ : ℤ,
    (∀ n ≥ N₁, PosT W n ↔ (n % (e : ℤ)).toNat ∈ I) →
    ∃ N₂ : ℤ, ∀ N ≥ N₂, (e : ℤ) ∣ N →
      (Module.finrank ℂ (toK W ⧸ (geK (𝕜 := ℂ) N).comap (toK W).subtype) : ℂ) =
        ∑ i ∈ I, ((β + N + i) / e + c₀) := by
  classical
  have he : 0 < e := h.epos
  have hE : (0 : ℤ) < e := by exact_mod_cast he
  have hPQ := comm_of_ιR x h.hP h.hQ
  obtain ⟨a, ha, b, hb, hb0, -, hϑ, heig, hC, hsh⟩ := exists_Ct h
  have hPs := hsh _ (ι0_mem_Et0 x h.hP h.hQ (P_mem_Bt Pt Qt))
  have hQs := hsh _ (ι0_mem_Et0 x h.hP h.hQ (Q_mem_Bt Pt Qt))
  set C := Ct a b with hCdef
  -- the bound `A`
  set A : ℕ := (|H1Skew.ord (ι0 Pt)| + |H1Skew.ord (ι0 Qt)|).toNat with hAdef
  have hA : (A : ℤ) = |H1Skew.ord (ι0 Pt)| + |H1Skew.ord (ι0 Qt)| :=
    Int.toNat_of_nonneg (by positivity)
  have hAe : (A : ℤ) ≤ ((A * e : ℕ) : ℤ) := by
    push_cast; have : (1 : ℤ) ≤ e := by exact_mod_cast he
    have : (0 : ℤ) ≤ A := by positivity
    nlinarith
  have hlP : H1Skew.Low (ι0 Pt) (-((A * e : ℕ) : ℤ)) := (H1Skew.low_ord _).mono (by
    have := neg_abs_le (H1Skew.ord (ι0 Pt)); have := abs_nonneg (H1Skew.ord (ι0 Qt)); omega)
  have hlQ : H1Skew.Low (ι0 Qt) (-((A * e : ℕ) : ℤ)) := (H1Skew.low_ord _).mono (by
    have := neg_abs_le (H1Skew.ord (ι0 Qt)); have := abs_nonneg (H1Skew.ord (ι0 Pt)); omega)
  -- facts on `C`
  have hlC := low_of_low_sub_one hC
  have hC0 : C ≠ 0 := fun h0 => by
    have := cf_zero_of_low_sub_one hC; rw [h0, H1Skew.cf_zero] at this; exact zero_ne_one this
  have hlCi : H1Skew.Low C⁻¹ 0 := by
    have hD : H1Skew.Low (C - 1) 1 := hC
    have h1 := H1Skew.one_add_mul_geom hD
    rw [add_sub_cancel] at h1
    rw [inv_eq_of_mul_eq_one_right h1]; exact H1Skew.low_geom _
  have hlP' : H1Skew.Low (C⁻¹ * ι0 Pt * C) (-((A * e : ℕ) : ℤ)) := by
    simpa using (hlCi.mul hlP).mul hlC
  have hlQ' : H1Skew.Low (C⁻¹ * ι0 Qt * C) (-((A * e : ℕ) : ℤ)) := by
    simpa using (hlCi.mul hlQ).mul hlC
  have hcomm' : C⁻¹ * ι0 Pt * C * (C⁻¹ * ι0 Qt * C) - C⁻¹ * ι0 Qt * C * (C⁻¹ * ι0 Pt * C) = 1 := by
    have h1 : ι0 Pt * ι0 Qt - ι0 Qt * ι0 Pt = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, hPQ, map_one]
    have e1 : ∀ X Y : H1Skew.SX, C⁻¹ * X * C * (C⁻¹ * Y * C) = C⁻¹ * (X * Y) * C := by
      intro X Y; simp only [mul_assoc, mul_inv_cancel_left₀ hC0]
    rw [e1, e1, ← sub_mul, ← mul_sub, h1, mul_one, inv_mul_cancel₀ hC0]
  obtain ⟨c₀, hc₀⟩ := bdryF_eq he hPs hQs hlP' hlQ' hcomm'
  refine ⟨c₀, ?_⟩
  intro β W hWP hWQ i₀ hi₀ I hI N₁ hpos
  obtain ⟨M₀, -, hregC, -, hconj⟩ := exists_regS_conj (evReg_complex β) hb0 hϑ heig hC
  have hregP := hconj Pt _ (by omega) hlP (M₀ + ((A * e : ℕ) : ℤ)) (by omega)
  have hregQ := hconj Qt _ (by omega) hlQ (M₀ + ((A * e : ℕ) : ℤ)) (by omega)
  -- the pair `a, b`
  have hιb : ι0 b ≠ 0 := ι0_ne_zero hb0
  set h₀ := H1Skew.ord (ι0 b) with hh₀
  have hbl : HasLowestShift b h₀ := by rw [hh₀, ord_ι0 hb0]; exact Found.lowShift_spec hb0
  have hLb : LowerBd b h₀ := HasLowestShift.lowerBd hbl
  have hlϑ : H1Skew.Low (varth a b) 0 := fun i hi => by
    have := hϑ i (by omega)
    rwa [H1Skew.cf_sub, H1Skew.θX, H1Skew.cf_mono, if_neg (by omega), sub_zero] at this
  have hLa : LowerBd a h₀ := by
    apply lowerBd_of_low
    have : ι0 a = ι0 b * varth a b := by
      simp only [varth]; rw [mul_inv_cancel_left₀ hιb]
    rw [this]; simpa using (H1Skew.low_ord (ι0 b)).mul hlϑ
  have hdvd : (e : ℤ) ∣ h₀ := Et0_dvd h _ (ι0_mem_Et0 x h.hP h.hQ hb) hιb
  obtain ⟨Mg, hMg⟩ := exists_nonroot hbl.1 β
  set Mb : ℤ := max (M₀ + ((A * e : ℕ) : ℤ)) (max N₁ (max i₀ Mg))
  set N₀ : ℤ := Mb + |h₀|
  have hMb1 : M₀ + ((A * e : ℕ) : ℤ) ≤ Mb := le_max_left _ _
  have hMb2 : N₁ ≤ Mb := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMb4 : Mg ≤ Mb :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hh1 := neg_abs_le h₀
  have hh2 := le_abs_self h₀
  have hK0 : (0 : ℤ) ≤ ((A * e : ℕ) : ℤ) := by positivity
  refine ⟨N₀ + 2 * ((A * e : ℕ) : ℤ), fun N hN hNe => ?_⟩
  have := finite_quot_geK (𝕜 := ℂ) (toK W) hi₀ N₀
  have hin : ∀ n ≥ N₀, (n % (e : ℤ)).toNat ∈ I → ∀ K : ℤ,
      ∃ g ∈ toK W, Ge n g ∧ Ge K (g - cvec β C n) := by
    intro n hn hcl K
    have hpn : PosT W n := (hpos n (by omega)).2 hcl
    obtain ⟨g, hgW, -, hgc⟩ := exists_approx (Xo := act (scalN β) a) (Yo := act (scalN β) b)
      (h := h₀) (M := N₀) (K := max K (n + 1)) (by omega)
      (fun u hu => ge_act (scalN β) hLa hu) (fun u hu => ge_act (scalN β) hLb hu)
      (fun u v hu hv p hp => act_loc hLa u v hu hv p hp)
      (fun u v hu hv p hp => act_loc hLb u v hu hv p hp)
      (fun m => (shiftPoly b h₀).eval (β + m)) (fun m u _ hu => act_lead hLb u hu)
      (fun m hm => hMg m (by omega)) W (stable_Bt hWP hWQ ha) (stable_Bt hWP hWQ hb)
      (count_shift hdvd hpos (by omega) (by omega))
      (cvec β C) (cvec_ge β hC) (cf_cvec_self β hC) (fun m => -(β + m))
      (fun m hm => cvec_eigen β hb0 hC (hregC.mono (by have := (Finset.mem_Ico.1 hm).1; omega))
        heig (le_refl m))
      (fun m1 _ m2 _ h12 => by simpa using h12)
      n (Finset.mem_Ico.2 ⟨hn, by omega⟩) hpn
    refine ⟨g, hgW, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hgc p (by omega)]; exact cvec_ge β hC n p hp
    · rw [cf_sub, hgc p (by omega), sub_self]
  have hout : ∀ n ≥ N₀, (n % (e : ℤ)).toNat ∉ I → ∀ y ∈ toK W, Ge n y → cf y n = 0 := by
    intro n hn hcl y hy hyn
    by_contra hne
    exact hcl ((hpos n (by omega)).1 ⟨y, hy, hyn, hne⟩)
  have htr := trace_formula_C (β' := β) hPQ hC he A hPs hQs hlP hlQ (hregC.mono (by omega))
    hregP hregQ (toK W) (fun y hy => hWP y hy) (fun y hy => hWQ y hy) I hI N₀ (by omega)
    hin hout N hNe (by omega)
  refine htr.trans ?_
  rw [hc₀]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  rw [evK_poly]
  simp only [ptK, map_sub, map_mul, aeval_C, aeval_X, algebraMap_eq, RingHom.id_apply]
  push_cast
  field_simp
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

end DC1.Indicial
