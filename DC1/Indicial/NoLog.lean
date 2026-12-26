import DC1.Indicial.Roots
import DC1.Indicial.DualR

/-!
# `e = 1`: `U₂(β) = 0` (Proposition `prop:log` for `r = 1`, `e = 1`)

`R = ℂ[ε]/ε²`, `T_{β,2} = TV R` with `θ = β + ε` at position `0`. If `x ∈ T_{β,2}` solves `P x = 0`
then its reduction `π₀ x` is `0` (`β` a root of `f`).

Proof (paper, Steps 1–8 with `C = 1`): `W = S(β+ε)`; `ker(π₀|_W) = ε U₁`; if `π₀ W ≠ 0` then `W` has
unit positions arbitrarily high, so `T^{≥K} ⊂ W`; then `π₀ W = U₁`, `W/T^{≥N}` is free, and the
trace formula over `R` gives `rank · 1 = β + ε + N + c`, whose `ε`-part is `1 ≠ 0`.
-/

noncomputable section

namespace DC1.Indicial

open DC1 Polynomial DualNumber TrivSqZeroExt

local notation "R" => DualNumber ℂ

instance : Module.Finite ℂ R := inferInstanceAs (Module.Finite ℂ (ℂ × ℂ))

/-- `c ↦ c ε`. -/
def embE : ℂ →ₗ[ℂ] R where
  toFun c := c • (ε : R)
  map_add' a b := add_smul a b _
  map_smul' a b := by simp [smul_smul]

/-- `ε ↦ 0`. -/
def prE : R →ₗ[ℂ] ℂ where
  toFun r := fst r
  map_add' a b := fst_add a b
  map_smul' a b := fst_smul a b

/-- `c ↦ c` (constants). -/
def inlE : ℂ →ₗ[ℂ] R where
  toFun c := algebraMap ℂ R c
  map_add' a b := map_add _ a b
  map_smul' a b := by rw [smul_eq_mul, map_mul, RingHom.id_apply]; exact (Algebra.smul_def a _).symm

/-- `ε`-part. -/
def sndE : R →ₗ[ℂ] ℂ where
  toFun r := snd r
  map_add' a b := snd_add a b
  map_smul' a b := snd_smul a b

/-- `θ = β + ε`. -/
def bE (β : ℂ) : R := algebraMap ℂ R β + ε

theorem embE_intertwine (β : ℂ) (c : ℂ) : embE (scalN β c) = scalN (bE β) (embE c) := by
  simp only [embE, scalN, bE, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulLeft_apply]
  ext <;> simp [algebraMap_eq_inl]

theorem prE_intertwine (β : ℂ) (r : R) : prE (scalN (bE β) r) = scalN β (prE r) := by
  simp [prE, scalN, bE, algebraMap_eq_inl]

theorem act_embE (β : ℂ) (L : Rt) (u : TV ℂ) :
    act (scalN (bE β)) L (mapT embE u) = mapT embE (act (scalN β) L u) :=
  act_mapT (fun c => embE_intertwine β c) L u

theorem act_prE (β : ℂ) (L : Rt) (x : TV R) :
    act (scalN β) L (mapT prE x) = mapT prE (act (scalN (bE β)) L x) :=
  act_mapT (fun r => prE_intertwine β r) L x

theorem embE_injective : Function.Injective embE := fun a b h => by
  have := congrArg snd h
  simpa [embE] using this

theorem ge_embE_iff {n : ℤ} {u : TV ℂ} : Ge n (mapT embE u) ↔ Ge n u := by
  constructor
  · intro h m hm; exact embE_injective (by rw [← cf_mapT, h m hm, map_zero])
  · intro h m hm; rw [cf_mapT, h m hm, map_zero]

theorem ge_prE {n : ℤ} {x : TV R} (h : Ge n x) : Ge n (mapT prE x) := fun m hm => by
  rw [cf_mapT, h m hm, map_zero]

theorem eps_smul_eq (x : TV R) : (ε : R) • x = mapT embE (mapT prE x) := by
  apply TV.ext; intro n
  rw [cf_smulK, cf_mapT, cf_mapT]
  apply TrivSqZeroExt.ext <;> simp [embE, prE]

theorem eq_embE_of_prE (x : TV R) (hx : mapT prE x = 0) :
    x = mapT embE (mapT sndE x) := by
  apply TV.ext; intro n
  have h0 : fst (cf x n) = 0 := by
    have := congrArg (fun y => cf y n) hx; simpa [prE] using this
  revert h0
  rw [cf_mapT, cf_mapT]
  intro h0
  apply TrivSqZeroExt.ext <;> simp [embE, sndE, h0]

variable (β : ℂ) (P Q : Rt) (i : ℤ)

theorem embE_mem_iff {u : TV ℂ} : mapT embE u ∈ Sb (bE β) P Q i ↔ u ∈ Sb β P Q i := by
  constructor
  · intro h z hz; have := h z hz; rwa [act_embE, ge_embE_iff] at this
  · intro h z hz; rw [act_embE, ge_embE_iff]; exact h z hz

theorem prE_mem {x : TV R} (hx : x ∈ Sb (bE β) P Q i) : mapT prE x ∈ Sb β P Q i := by
  intro z hz; rw [act_prE]; exact ge_prE (hx z hz)

theorem fst_aeval_bE (g : ℂ[X]) : fst (aeval (bE β) g) = g.eval β := by
  have := Polynomial.aeval_algHom_apply (TrivSqZeroExt.fstHom ℂ ℂ ℂ) (bE β) g
  rw [← coe_aeval_eq_eval]
  simp only [TrivSqZeroExt.fstHom_apply] at this
  rw [← this]; simp [bE, algebraMap_eq_inl]

theorem isUnit_aeval_bE (g : ℂ[X]) (h : g.eval β ≠ 0) : IsUnit (aeval (bE β) g) := by
  rw [isUnit_iff_isUnit_fst, fst_aeval_bE]; exact isUnit_iff_ne_zero.mpr h

/-- `S ⊂ T` both `B`-stable, `T ⊂ T^{≥i}`, `T^{≥K} ⊂ S`: then `S = T` (`T/S` is a
finite-dimensional module with `[P, Q] = 1`). -/
theorem le_of_lattice (S T : Submodule ℂ (TV ℂ)) (hST : S ≤ T)
    (hPS : ∀ x ∈ S, actK β P x ∈ S) (hQS : ∀ x ∈ S, actK β Q x ∈ S)
    (hPT : ∀ x ∈ T, actK β P x ∈ T) (hQT : ∀ x ∈ T, actK β Q x ∈ T) (hPQ : P * Q - Q * P = 1)
    (K : ℤ) (hlo : ∀ x ∈ T, Ge i x) (hK : ∀ v, Ge K v → v ∈ S) : T ≤ S := by
  let Sc := S.comap T.subtype
  let win : T →ₗ[ℂ] (Finset.Ico i K → ℂ) :=
    { toFun := fun x n => cf (x : TV ℂ) n
      map_add' := fun x y => by funext n; simp
      map_smul' := fun c x => by funext n; simp [cf_smulK] }
  have hker : LinearMap.ker win ≤ Sc := by
    intro x hx
    apply hK
    intro n hn
    by_cases h1 : n < i
    · exact hlo _ x.2 n h1
    · exact congrFun hx ⟨n, Finset.mem_Ico.mpr ⟨by omega, hn⟩⟩
  haveI : Module.Finite ℂ (T ⧸ LinearMap.ker win) :=
    Module.Finite.equiv (win.quotKerEquivRange).symm
  haveI : Module.Finite ℂ (T ⧸ Sc) :=
    Module.Finite.of_surjective (Submodule.factor hker) (Submodule.factor_surjective hker)
  let pr : Module.End ℂ T := (actK β P).restrict hPT
  let qr : Module.End ℂ T := (actK β Q).restrict hQT
  have hpS : Sc ≤ Sc.comap pr := fun x hx => hPS _ hx
  have hqS : Sc ≤ Sc.comap qr := fun x hx => hQS _ hx
  let pb := Sc.mapQ Sc pr hpS
  let qb := Sc.mapQ Sc qr hqS
  have hb : pb * qb - qb * pb = 1 := by
    apply Submodule.linearMap_qext
    ext u
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.one_apply, pb, qb, Submodule.mapQ_apply]
    rw [← Submodule.Quotient.mk_sub]
    congr 1
    apply Subtype.ext
    have := congrFun (congrArg DFunLike.coe (congrArg (actK β) hPQ)) (u : TV ℂ)
    simpa [pr, qr, actK_sub, actK_mul, actK_one] using this
  have h0 := finrank_eq_zero_of_comm pb qb hb
  rw [Module.finrank_zero_iff] at h0
  intro x hx
  have : (⟨x, hx⟩ : T) ∈ Sc := by
    rw [← Submodule.Quotient.mk_eq_zero]; exact Subsingleton.elim _ _
  exact this

variable {P Q}

/-- Proposition `prop:log` (`r = 1`, `e = 1`): solutions in `T_{β,2}` reduce to `0` (`β` a root of
`f`, value group `ℤ`). -/
theorem no_log (hPQ : P * Q - Q * P = 1) (w : ℕ) (hw : 0 < w)
    (hlow : HasLowestShift P (-(w : ℤ))) (hvg : AddSubgroup.closure (shiftSet P Q) = ⊤)
    (hβ : (shiftPoly P (-(w : ℤ))).eval β = 0) (x : TV R)
    (hx : act (scalN (bE β)) P x = 0) : mapT prE x = 0 := by
  classical
  obtain ⟨i, K, hlo, hK, -, hwin⟩ := lattice_at_root hPQ w hw hlow hvg β hβ
  obtain ⟨b, hQb⟩ := exists_lowerBd_nat Q
  have hPa : LowerBd P (-(w : ℤ)) := HasLowestShift.lowerBd hlow
  set U₁ := Sb β P Q i with hU₁
  set W := Sb (bE β) P Q i with hW
  have hstabW : ∀ z ∈ Bt P Q, ∀ y ∈ W, act (scalN (bE β)) z y ∈ W :=
    fun z hz y hy => Sb_stable (bE β) P Q i hz hy
  have hstabU : ∀ z ∈ Bt P Q, ∀ y ∈ U₁, act (scalN β) z y ∈ U₁ :=
    fun z hz y hy => Sb_stable β P Q i hz hy
  have hinjR : ∀ m < i, Function.Injective (lowC (scalN (bE β)) P (-(w : ℤ)) m) := by
    intro m hm v v' hvv
    simp only [lowC, aeval_scalN] at hvv
    have hu : IsUnit (aeval (bE β) ((shiftPoly P (-(w : ℤ))).comp (shX m))) := by
      apply isUnit_aeval_bE
      rw [eval_comp]; simpa [shX] using hwin m hm
    exact hu.mul_left_cancel hvv
  have hxW : x ∈ W := genKer_le_Sb (bE β) P Q i hPQ hlow (by omega) hinjR ⟨1, by simpa using hx⟩
  by_contra hne
  -- the reduction `V = π₀ W`
  let V : Submodule ℂ (TV ℂ) := (W.restrictScalars ℂ).map (mapT prE)
  have hVU : V ≤ U₁ := by rintro _ ⟨y, hy, rfl⟩; exact prE_mem β P Q i hy
  have hVstab : ∀ z ∈ Bt P Q, ∀ v ∈ V, actK β z v ∈ V := by
    rintro z hz _ ⟨y, hy, rfl⟩
    exact ⟨_, hstabW z hz y hy, (act_prE β z y).symm⟩
  -- unit positions of `W` are unbounded
  have hunbR : ∀ M : ℤ, ∃ n ≥ M, UnitPos W n := by
    by_contra hc
    push_neg at hc
    obtain ⟨M₀, hM₀⟩ := hc
    set M := max M₀ K
    have hπ : ∀ y ∈ W, Ge M y → mapT prE y = 0 := by
      intro y hy hge
      by_contra h0
      obtain ⟨n, hn, hcn⟩ := exists_low _ h0
      have hnM : M ≤ n := by
        by_contra h; exact hcn (ge_prE hge n (by omega))
      let z := mapT embE (trc n (mapT sndE y))
      have hz : z ∈ W := (embE_mem_iff β P Q i).mpr (hK _ (fun m hm => by
        rw [cf_trc, cf_mapT, hge m (by omega)]; simp))
      refine hM₀ n (le_trans (le_max_left _ _) hnM) ⟨y - z, W.sub_mem hy hz, fun m hm => ?_, ?_⟩
      · have h1 : fst (cf y m) = 0 := by
          have := hn m hm; simpa [prE] using this
        rw [cf_sub, cf_mapT, cf_trc, if_pos hm, cf_mapT]
        apply TrivSqZeroExt.ext <;> simp [embE, sndE, h1]
      · rw [cf_sub, cf_mapT, cf_trc, if_neg (lt_irrefl n), map_zero, sub_zero,
          isUnit_iff_isUnit_fst]
        exact isUnit_iff_ne_zero.mpr (by simpa [prE] using hcn)
    let win : W.restrictScalars ℂ →ₗ[ℂ] (Finset.Ico i M → R) :=
      { toFun := fun y n => cf (y : TV R) n
        map_add' := fun y y' => by funext n; simp
        map_smul' := fun c y => by funext n; simp }
    let g : W.restrictScalars ℂ →ₗ[ℂ] TV ℂ := (mapT prE).comp (W.restrictScalars ℂ).subtype
    have hker : LinearMap.ker win ≤ LinearMap.ker g := by
      intro y hy
      show mapT prE (y : TV R) = 0
      apply hπ _ y.2
      intro n hn
      by_cases h1 : n < i
      · exact Sb_ge (bE β) P Q i y.2 n h1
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
    have hV0 := eq_bot_of_finite P Q β V (hVstab P (P_mem_Bt P Q)) (hVstab Q (Q_mem_Bt P Q)) hPQ
    have : mapT prE x ∈ V := ⟨x, hxW, rfl⟩
    rw [hV0] at this
    exact hne ((Submodule.mem_bot ℂ).mp this)
  have hunitR : ∀ g : ℂ[X], g ≠ 0 → ∃ B : ℤ, ∀ n ≥ B, IsUnit (aeval (bE β) (g.comp (shX n))) := by
    intro g hg
    obtain ⟨_, Mg, -, hwg⟩ := exists_window hg β
    refine ⟨Mg, fun n hn => isUnit_aeval_bE β _ ?_⟩
    rw [eval_comp]; simp only [shX, eval_add, eval_X, eval_C]
    intro h; have := (hwg n h).2; omega
  obtain ⟨K', hK'⟩ := lattice_of_unbounded (bE β) P Q W hstabW
    (fun v hv => Sb_closed (bE β) P Q i hv) hvg hunitR w hw hlow hunbR
  -- `π₀ W = U₁`
  have hUV : U₁ ≤ V := le_of_lattice β P Q i V U₁ hVU (hVstab P (P_mem_Bt P Q))
    (hVstab Q (Q_mem_Bt P Q)) (fun y hy => hstabU P (P_mem_Bt P Q) y hy)
    (fun y hy => hstabU Q (Q_mem_Bt P Q) y hy) hPQ K' (fun y hy => Sb_ge β P Q i hy)
    (fun v hv => ⟨mapT inlE v, hK' _ (fun m hm => by rw [cf_mapT, hv m hm, map_zero]), by
      apply TV.ext; intro n; rfl⟩)
  -- freeness of `Y = W / T^{≥N}`
  set N := K'
  have hN : ∀ v, Ge N v → v ∈ W := hK'
  haveI hfinC : Module.Finite ℂ (Yc W N) := by
    let f : Yc W N →ₗ[ℂ] (Finset.Ico i N → R) :=
      { toFun := fun y n => cf (y : TV R) n
        map_add' := fun y y' => by funext n; simp
        map_smul' := fun c y => by funext n; simp }
    refine Module.Finite.of_injective f fun y y' hyy => ?_
    apply Subtype.ext
    apply TV.ext
    intro n
    by_cases h1 : n < i
    · rw [Sb_ge (bE β) P Q i y.2.1 n h1, Sb_ge (bE β) P Q i y'.2.1 n h1]
    by_cases h2 : N ≤ n
    · rw [y.2.2 n h2, y'.2.2 n h2]
    exact congrFun hyy ⟨n, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  haveI : Module.Free R (Yc W N) := by
    apply free_of_ker_eps
    intro y hy
    have hy' : (ε : R) • (y : TV R) = 0 := congrArg Subtype.val hy
    rw [eps_smul_eq] at hy'
    have hp : mapT prE (y : TV R) = 0 := by
      apply TV.ext; intro n
      apply embE_injective
      have := congrArg (fun z => cf z n) hy'
      simpa using this
    have hyE := eq_embE_of_prE _ hp
    have hsU : mapT sndE (y : TV R) ∈ U₁ := (embE_mem_iff β P Q i).mp (hyE ▸ y.2.1)
    obtain ⟨x', hx'W, hx'⟩ := hUV hsU
    refine ⟨⟨trc N x', trc_mem W N hN hx'W⟩, ?_⟩
    apply Subtype.ext
    show (y : TV R) = (ε : R) • trc N x'
    rw [← map_smul, eps_smul_eq, show (mapT embE) ((mapT prE) x') = mapT embE (mapT sndE (y : TV R))
      from congrArg (mapT embE) hx', ← hyE, trc_Yc W N y.2]
  haveI : Module.Finite R (Yc W N) := Module.Finite.of_restrictScalars_finite ℂ R (Yc W N)
  obtain ⟨c, hc⟩ := bdF_eq_X_add_C P Q U₁ i (fun y hy => Sb_ge β P Q i hy) β hPQ w b hPa hQb
    (fun y hy => hstabU P (P_mem_Bt P Q) y hy) (fun y hy => hstabU Q (Q_mem_Bt P Q) y hy) K hK
  have h := trace_formula_poly (bE β) P Q W N hN (fun y hy => hstabW P (P_mem_Bt P Q) y hy)
    (fun y hy => hstabW Q (Q_mem_Bt P Q) y hy) hPQ w b hPa hQb
  rw [hc] at h
  have h2 := congrArg snd h
  simp [TrivSqZeroExt.snd_natCast, bE, algebraMap_eq_inl] at h2

end DC1.Indicial
