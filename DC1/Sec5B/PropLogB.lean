import DC1.Sec5B.Step5
import DC1.Sec5B.Ct
import DC1.Sec5B.Spec2
import DC1.Indicial.TraceC

/-!
# Proposition `prop:log`, case (B): `β = 1/2`, `e = 2`, `I₁ = {c}`

`U_2(1/2) = 0`. Over `R = ℂ[ε]/ε²`, `W = S_{β+ε}` (bounded `B`-orbits). With `C` (Lemma `lem:C`)
and Steps 2–4: `J_n = R` (`n ≡ c`) or `0` (`n ≢ c`) for large `n` (if `U_2 ≠ 0`), `π₀ W = U_1`,
`W/W_{≥N₀}` is free, and the `C`-basis trace formula gives `rank = Σ (β+ε+N+c)/2 + const`,
whose `ε`-part `1/2 ≠ 0` is absurd.
-/

noncomputable section

namespace DC1.Sec5B

open DC1 DC1.HalfInt Polynomial Indicial TrivSqZeroExt DualNumber

set_option synthInstance.maxHeartbeats 400000

local notation "R" => DualNumber ℂ

variable {x : CElt} {Pt Qt : Rt} {w : ℕ}

theorem ιR_mem_Bsub {L : Rt} (hP : ιR Pt = x.P) (hQ : ιR Qt = x.Q) (hL : L ∈ Bt Pt Qt) :
    ιR L ∈ Bsub x.P x.Q := by
  induction hL using Subring.closure_induction with
  | mem z hz =>
    rcases hz with (rfl | rfl) | ⟨c, rfl⟩
    · rw [hP]; exact Algebra.subset_adjoin (Set.mem_insert _ _)
    · rw [hQ]; exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
    · show ιR (cR c) ∈ Bsub x.P x.Q
      rw [ιR_cR]; exact Subalgebra.algebraMap_mem _ c
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [map_one]; exact one_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | neg y _ hy =>
    rw [map_neg, ← neg_one_smul ℂ (ιR y)]; exact Subalgebra.smul_mem _ hy (-1 : ℂ)
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz

theorem ι0_mem_Et0 (hP : ιR Pt = x.P) (hQ : ιR Qt = x.Q) {L : Rt} (hL : L ∈ Bt Pt Qt) :
    ι0 L ∈ Et0 x :=
  ⟨ιR L, Subfield.subset_closure (ιR_mem_Bsub hP hQ hL), ι0D_ιR L⟩

/-- **Proposition `prop:log`, case (B).** -/
theorem U2_half_eq_bot' (h : At0 x Pt Qt w 2) (I₁ : Finset ℕ)
    (h₁ : IsClassSet (U1 (1 / 2) Pt) 2 I₁) (hc : I₁.card = 1) : U2 (1 / 2) Pt = ⊥ := by
  classical
  by_contra hU2
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hc
  obtain ⟨N₁, hN₁⟩ := h₁.2
  set β : ℂ := 1 / 2
  set β' : R := bE β
  have hPQ := comm_of_ιR x h.hP h.hQ
  have hwz : (0 : ℤ) < w := by exact_mod_cast h.wpos
  -- the window and the lattices
  obtain ⟨i, Mw, -, hwin⟩ := exists_window h.low.1 β
  have hinjR : ∀ m < i, Function.Injective (lowC (scalN β') Pt (-(w : ℤ)) m) := by
    intro m hm v v' hvv
    simp only [lowC, aeval_scalN] at hvv
    have hu : IsUnit (aeval β' ((shiftPoly Pt (-(w : ℤ))).comp (shX m))) := by
      apply isUnit_aeval_bE
      rw [eval_comp]
      simp only [shX, eval_add, eval_X, eval_C]
      intro h0
      have := (hwin m h0).1
      omega
    exact hu.mul_left_cancel hvv
  set W := Sb β' Pt Qt i with hW
  set U := Sb β Pt Qt i with hU
  have hstab : ∀ z ∈ Bt Pt Qt, ∀ y ∈ W, Indicial.act (scalN β') z y ∈ W :=
    fun z hz y hy => Sb_stable β' Pt Qt i hz hy
  have hclosed : ∀ v, (∀ K : ℤ, ∃ s ∈ W, Ge K (v - s)) → v ∈ W := fun v hv => Sb_closed β' Pt Qt i hv
  -- `ϑ`, `C`
  obtain ⟨a, ha, b, hb, hb0, -, hϑ, heig, hC, hshift⟩ := exists_Ct h
  set C := Ct a b
  obtain ⟨M₀, hrϑ, hrC, hrCi, hconj⟩ := exists_regS_conj (evReg_dual β') hb0 hϑ heig hC
  -- the lowest shift `h₀` of `a` and `b`
  have hbh := Found.lowShift_spec hb0
  set h₀ := lowShift b
  have hcfθ : H1Skew.cf H1Skew.θX 0 ≠ 0 := by
    rw [H1Skew.θX, H1Skew.cf_mono, if_pos rfl]
    exact (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] Kt)).2 X_ne_zero
  have hv0 : H1Skew.cf (varth a b) 0 = H1Skew.cf H1Skew.θX 0 := by
    have := hϑ 0 (by norm_num); rwa [H1Skew.cf_sub, sub_eq_zero] at this
  have hvne : varth a b ≠ 0 := fun h0 => hcfθ (by rw [← hv0, h0, H1Skew.cf_zero])
  have hord : H1Skew.ord (varth a b) = 0 := H1Skew.ord_of_low (low_varth hϑ) (hv0 ▸ hcfθ)
  have ha0 : a ≠ 0 := by
    rintro rfl; apply hvne; simp [varth]
  have hah : HasLowestShift a h₀ := by
    have h1 : ι0 b * varth a b = ι0 a := by
      rw [varth, ← mul_assoc, mul_inv_cancel₀ (ι0_ne_zero hb0), one_mul]
    have h2 := H1Skew.ord_mul (ι0_ne_zero hb0) hvne
    rw [h1, hord, add_zero, ord_ι0 ha0, ord_ι0 hb0] at h2
    rw [show h₀ = lowShift a from h2.symm]; exact Found.lowShift_spec ha0
  have h2h₀ : (2 : ℤ) ∣ h₀ := by
    have := Et0_dvd h (ι0 b) (ι0_mem_Et0 h.hP h.hQ hb) (ι0_ne_zero hb0)
    rwa [ord_ι0 hb0] at this
  obtain ⟨k₀, hk₀⟩ := h2h₀
  -- Step 2
  have hvg := vg_subring x h.hP h.hQ h.vg (Bt Pt Qt) (P_mem_Bt Pt Qt) (Q_mem_Bt Pt Qt)
    (fun r => cst_mem_Bt Pt Qt r)
  obtain ⟨NJ, hNJ⟩ := J_periodic_R h.wpos h.low hvg β' (hunit_bE β) hstab
  obtain ⟨Bu, hBu⟩ := hunit_bE β _ hbh.1
  -- the bound `A`
  set A : ℕ := w + (H1Skew.ord (ι0 Qt)).natAbs
  have hlP : H1Skew.Low (ι0 Pt) (-((A * 2 : ℕ) : ℤ)) := by
    have := H1Skew.low_ord (ι0 Pt)
    rw [ord_ι0 (Pt_ne_zero h), lowShift_of_has h.low] at this
    exact this.mono (by push_cast; omega)
  have hlQ : H1Skew.Low (ι0 Qt) (-((A * 2 : ℕ) : ℤ)) :=
    (H1Skew.low_ord (ι0 Qt)).mono (by push_cast; omega)
  -- the threshold
  set M : ℤ := max (max (max M₀ NJ) (max (NJ - h₀) Bu)) (max N₁ (M₀ + ((A * 2 : ℕ) : ℤ)))
  have hM₀ : M₀ ≤ M := by omega
  have hMJ : NJ ≤ M := by omega
  have hMJ' : NJ - h₀ ≤ M := by omega
  have hMu : Bu ≤ M := by omega
  have hM₁ : N₁ ≤ M := by omega
  have hMA : M₀ + ((A * 2 : ℕ) : ℤ) ≤ M := by omega
  have hJ : ∀ n ≥ M, Jn W (n + h₀) = Jn W n := fun n hn => by
    have := hNJ n (by omega) k₀ (by push_cast; omega)
    rwa [show n + ((2 : ℕ) : ℤ) * k₀ = n + h₀ by push_cast; omega] at this
  have hu : ∀ n ≥ M, IsUnit (aeval β' ((shiftPoly b h₀).comp (shX n))) :=
    fun n hn => hBu n (by omega)
  have hregϑ : RegS β' M (varth a b) := hrϑ.mono hM₀
  have hregC : RegS β' M C := hrC.mono hM₀
  have hJmem : ∀ n ≥ M, ∀ r ∈ Jn W n, r • cvec β' C n ∈ W := fun n hn r hr =>
    cvec_mem_of_J β' hstab hclosed ha hb hb0 hϑ heig hC hah hbh hJ hu hregϑ hregC hn hr
  -- positions
  set good : ℤ → Prop := fun n => (n % 2).toNat = c
  have hposU : ∀ r ∈ U, ∀ m ≥ M, Ge m r → Indicial.cf r m ≠ 0 → good m := by
    intro r hr m hm hge hcf
    have := (hN₁ m (by omega)).1 (mem_positions_of (toLS_mem_U1 hr) hge hcf)
    simpa [good] using this
  have hεgood : ∀ n ≥ M, (ε : R) ∈ Jn W n → good n := by
    intro n hn hε
    have h1 := hJmem n hn _ hε
    rw [eps_smul_eq] at h1
    have h2 := (embE_mem_iff β Pt Qt i).1 h1
    refine hposU _ h2 n hn (ge_prE (cvec_ge β' hC n)) ?_
    rw [cf_mapT, cf_cvec_self β' hC, prE_one]; exact one_ne_zero
  have hJbot : ∀ n ≥ M, ¬ good n → Jn W n = ⊥ := by
    intro n hn hg
    ext r
    rw [Submodule.mem_bot]
    constructor
    · intro hr
      rcases (dual_mem_iff _ r).1 hr with h0 | ⟨-, hε⟩ | h1
      · exact h0
      · exact absurd (hεgood n hn hε) hg
      · exact absurd (hεgood n hn (by simpa using (Jn W n).mul_mem_left (ε : R) h1)) hg
    · rintro rfl; exact (Jn W n).zero_mem
  -- `π₀ W`
  let V : Submodule ℂ (TV ℂ) := (W.restrictScalars ℂ).map (mapT prE)
  have hVU : V ≤ U := by rintro _ ⟨y, hy, rfl⟩; exact prE_mem β Pt Qt i hy
  have hVstab : ∀ z ∈ Bt Pt Qt, ∀ v ∈ V, actK β z v ∈ V := by
    rintro z hz _ ⟨y, hy, rfl⟩
    exact ⟨_, hstab z hz y hy, (act_prE β z y).symm⟩
  -- a unit in some `J_m`
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU2
  obtain ⟨y, hyb, hyπ⟩ := LogLat.lift_U2 hv
  have hyW : y ∈ W := LogLat.mem_Sb_of_bdd β' hPQ h.low hwz hinjR hyb
  have hunitEx : ∃ m ≥ M, (1 : R) ∈ Jn W m := by
    by_contra hno
    push_neg at hno
    have hno' : ∀ m ≥ M, ∀ r ∈ Jn W m, fst r = 0 := by
      intro m hm r hr
      by_contra hf
      have hunit : IsUnit r := (isUnit_iff_isUnit_fst).2 (isUnit_iff_ne_zero.2 hf)
      exact hno m hm ((Ideal.eq_top_of_isUnit_mem _ hr hunit) ▸ Submodule.mem_top)
    have hπ : ∀ y ∈ W, Ge M y → mapT prE y = 0 := fun y hy hge =>
      pi0_zero_of_noUnit β' hstab hclosed ha hb hb0 hϑ heig hC hah hbh hJ hu hregϑ hregC hno' hy hge
    let win : W.restrictScalars ℂ →ₗ[ℂ] (Finset.Ico i M → R) :=
      { toFun := fun y n => Indicial.cf (y : TV R) n
        map_add' := fun y y' => by funext n; simp
        map_smul' := fun c y => by funext n; simp }
    let g : W.restrictScalars ℂ →ₗ[ℂ] TV ℂ := (mapT prE).comp (W.restrictScalars ℂ).subtype
    have hker : LinearMap.ker win ≤ LinearMap.ker g := by
      intro y hy
      show mapT prE (y : TV R) = 0
      apply hπ _ y.2
      intro n hn
      by_cases h1 : n < i
      · exact Sb_ge β' Pt Qt i y.2 n h1
      · exact congrFun hy ⟨n, Finset.mem_Ico.mpr ⟨by omega, hn⟩⟩
    haveI : Module.Finite ℂ (W.restrictScalars ℂ ⧸ LinearMap.ker win) :=
      Module.Finite.equiv (win.quotKerEquivRange).symm
    let g' := (LinearMap.ker win).liftQ g hker
    have hrange : LinearMap.range g' = V := by
      rw [Submodule.range_liftQ]
      show LinearMap.range ((mapT prE).comp (W.restrictScalars ℂ).subtype) = _
      rw [LinearMap.range_comp, Submodule.range_subtype]; rfl
    haveI : FiniteDimensional ℂ V := by
      rw [← hrange]; exact LinearMap.finiteDimensional_range g'
    have hV0 := eq_bot_of_finite Pt Qt β V (hVstab Pt (P_mem_Bt Pt Qt)) (hVstab Qt (Q_mem_Bt Pt Qt))
      hPQ
    have : mapT prE y ∈ V := ⟨y, hyW, rfl⟩
    rw [hV0, hyπ] at this
    exact hv0 ((congrArg Indicial.toLS ((Submodule.mem_bot ℂ).mp this)).trans rfl)
  obtain ⟨m₀, hm₀, h1m₀⟩ := hunitEx
  have hgm₀ : good m₀ := hεgood m₀ hm₀ (by simpa using (Jn W m₀).mul_mem_left (ε : R) h1m₀)
  have hin : ∀ n ≥ M, good n → cvec β' C n ∈ W := by
    intro n hn hg
    have e1 : n % 2 = m₀ % 2 := by
      have := Int.toNat_of_nonneg (Int.emod_nonneg n (by norm_num : (2 : ℤ) ≠ 0))
      have := Int.toNat_of_nonneg (Int.emod_nonneg m₀ (by norm_num : (2 : ℤ) ≠ 0))
      simp only [good] at hg hgm₀
      omega
    have hJeq := hNJ m₀ (by omega) ((n - m₀) / 2) (by push_cast; omega)
    rw [show m₀ + ((2 : ℕ) : ℤ) * ((n - m₀) / 2) = n by push_cast; omega] at hJeq
    have := hJmem n hn 1 (hJeq ▸ h1m₀)
    rwa [one_smul] at this
  -- filling and `U ≤ π₀ W`
  have hfill : ∀ v ∈ U, ∀ n₀ ≥ M, Ge n₀ v → ∃ y ∈ W, Ge n₀ y ∧ mapT prE y = v :=
    fun v hv n₀ hn₀ hge => fill hclosed β' hC good (fun m hm hg => hin m (by omega) hg) U
      (fun m hm hg => prE_mem β Pt Qt i (hin m (by omega) hg))
      (fun r hr m hm hge hcf => hposU r hr m (by omega) hge hcf) hv hge
  have hUV : U ≤ V := le_of_lattice' β Pt Qt i V U hVU (hVstab Pt (P_mem_Bt Pt Qt))
    (hVstab Qt (Q_mem_Bt Pt Qt)) (fun y hy => Sb_stable β Pt Qt i (P_mem_Bt Pt Qt) hy)
    (fun y hy => Sb_stable β Pt Qt i (Q_mem_Bt Pt Qt) hy) hPQ M (fun y hy => Sb_ge β Pt Qt i hy)
    (fun v hv hge => by
      obtain ⟨y, hy, -, hyv⟩ := hfill v hv M le_rfl hge
      exact ⟨y, hy, hyv⟩)
  -- freeness of `W / W_{≥M}`
  set p := (geK M).comap W.subtype with hp
  let f : W →ₗ[R] (Finset.Ico i M → R) :=
    { toFun := fun y n => Indicial.cf (y : TV R) n
      map_add' := fun y y' => by funext n; simp
      map_smul' := fun r y => by funext n; simp [cf_smulK] }
  have hkerf : LinearMap.ker f = p := by
    ext y
    simp only [LinearMap.mem_ker, hp, Submodule.mem_comap, Submodule.coe_subtype, mem_geK]
    constructor
    · intro hy n hn
      by_cases h1 : n < i
      · exact Sb_ge β' Pt Qt i y.2 n h1
      · exact congrFun hy ⟨n, Finset.mem_Ico.mpr ⟨by omega, hn⟩⟩
    · intro hy; funext n; exact hy n (Finset.mem_Ico.1 n.2).2
  have hfinj : Function.Injective (p.liftQ f hkerf.ge) := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hkerf, Submodule.mkQ_map_self]
  let gC : (W ⧸ p) →ₗ[ℂ] (Finset.Ico i M → R) :=
    { toFun := p.liftQ f hkerf.ge
      map_add' := map_add _
      map_smul' := fun r q => by
        rw [RingHom.id_apply, ← algebraMap_smul R r q, map_smul, algebraMap_smul] }
  haveI hfinC : Module.Finite ℂ (W ⧸ p) := Module.Finite.of_injective gC hfinj
  haveI : Module.Free R (W ⧸ p) := by
    apply free_of_ker_eps
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H z =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
      have hz : Ge M (mapT prE (z : TV R)) := by
        have : Ge M ((ε : R) • (z : TV R)) := hq
        rw [eps_smul_eq] at this
        exact ge_embE_iff.1 this
      obtain ⟨y₁, hy₁W, hy₁ge, hy₁π⟩ := hfill _ (prE_mem β Pt Qt i z.2) M le_rfl hz
      set d := (z : TV R) - y₁
      have hdW : d ∈ W := W.sub_mem z.2 hy₁W
      have hdπ : mapT prE d = 0 := by simp [d, hy₁π]
      have hdE := eq_embE_of_prE d hdπ
      have hsU : mapT sndE d ∈ U := (embE_mem_iff β Pt Qt i).1 (hdE ▸ hdW)
      obtain ⟨y', hy'W, hy'⟩ := hUV hsU
      refine ⟨Submodule.Quotient.mk ⟨y', hy'W⟩, ?_⟩
      rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq]
      show (((ε : R) • y' - (z : TV R)) : TV R) ∈ geK M
      have : (ε : R) • y' = d := by
        rw [eps_smul_eq, show mapT prE y' = mapT sndE d from hy', ← hdE]
      rw [this, mem_geK]
      have : d - (z : TV R) = -y₁ := by simp [d]
      rw [this]
      intro n hn; rw [cf_neg, hy₁ge n hn, neg_zero]
  haveI : Module.Finite R (W ⧸ p) := Module.Finite.of_restrictScalars_finite ℂ R (W ⧸ p)
  -- the trace formula
  have hPs := hshift (ι0 Pt) (ι0_mem_Et0 h.hP h.hQ (P_mem_Bt Pt Qt))
  have hQs := hshift (ι0 Qt) (ι0_mem_Et0 h.hP h.hQ (Q_mem_Bt Pt Qt))
  have hregP := hconj Pt _ (by omega) hlP (M₀ + ((A * 2 : ℕ) : ℤ)) (by omega)
  have hregQ := hconj Qt _ (by omega) hlQ (M₀ + ((A * 2 : ℕ) : ℤ)) (by omega)
  set N : ℤ := 2 * (max M 0 + ((A * 2 : ℕ) : ℤ) + 1)
  have htr := trace_formula_C (β' := β') hPQ hC (by norm_num : 0 < 2) A hPs hQs hlP hlQ hrC hregP
    hregQ W (fun y hy => hstab Pt (P_mem_Bt Pt Qt) y hy) (fun y hy => hstab Qt (Q_mem_Bt Pt Qt) y hy)
    {c} h₁.1 M hMA (fun n hn hn' K => ⟨cvec β' C n, hin n hn (by simpa [good] using hn'),
      cvec_ge β' hC n, by rw [sub_self]; exact ge_zero K⟩)
    (fun n hn hn' y hy hge => by
      have : Indicial.cf y n ∈ Jn W n := ⟨y, hy, hge, rfl⟩
      rw [hJbot n hn (by simpa [good] using hn')] at this
      exact (Submodule.mem_bot R).1 this)
    N ⟨max M 0 + ((A * 2 : ℕ) : ℤ) + 1, by simp only [N]; push_cast; ring⟩ (by omega)
  -- the boundary polynomial
  have hC0 : C ≠ 0 := fun h0 => by
    have := cf_zero_of_low_sub_one hC; rw [h0, H1Skew.cf_zero] at this; exact zero_ne_one this
  have hlC : H1Skew.Low C 0 := low_of_low_sub_one hC
  have hlCi : H1Skew.Low C⁻¹ 0 := (hrC.inv hlC (fun n _ => by
    rw [cf_zero_of_low_sub_one hC, evK_one]; exact isUnit_one)).2
  have hlP' : H1Skew.Low (C⁻¹ * ι0 Pt * C) (-((A * 2 : ℕ) : ℤ)) := by
    simpa using (hlCi.mul hlP).mul hlC
  have hlQ' : H1Skew.Low (C⁻¹ * ι0 Qt * C) (-((A * 2 : ℕ) : ℤ)) := by
    simpa using (hlCi.mul hlQ).mul hlC
  have hcomm : C⁻¹ * ι0 Pt * C * (C⁻¹ * ι0 Qt * C) - C⁻¹ * ι0 Qt * C * (C⁻¹ * ι0 Pt * C) = 1 := by
    have e1 : ∀ X Y : H1Skew.SX, C⁻¹ * X * C * (C⁻¹ * Y * C) = C⁻¹ * (X * Y) * C := fun X Y => by
      simp only [mul_assoc]; rw [mul_inv_cancel_left₀ hC0]
    rw [e1, e1, ← sub_mul, ← mul_sub, ← map_mul, ← map_mul, ← map_sub, hPQ, map_one, mul_one,
      inv_mul_cancel₀ hC0]
  obtain ⟨c', hc'⟩ := bdryF_eq (by norm_num : 0 < 2) hPs hQs hlP' hlQ' hcomm
  rw [Finset.sum_singleton, hc', evK_poly] at htr
  have h2 := congrArg TrivSqZeroExt.snd htr
  simp [ptK, β', bE, TrivSqZeroExt.snd_natCast, algebraMap_eq_inl] at h2

end DC1.Sec5B
