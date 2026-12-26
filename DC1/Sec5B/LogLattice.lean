import DC1.Sec5B.U2
import DC1.Indicial.NoLog

/-!
# Proposition `prop:log` when `U_2(β)` has all classes (the lattice case, `C = 1`)

If every large position occurs in `U_2(β)`, we reach a contradiction. This is the case
`I₂ = ℤ/e` of Proposition `prop:log`, for any `e`. As in `DC1/Indicial/NoLog.lean`
(`e = 1`), work with `R = ℂ[ε]/ε²`, `W = S(β+ε) ⊂ T_{β,2}` and `U₁ = S(β) ⊂ T_β`
(bounded `B`-orbits).

* `U_2(β) ⊂ π₀ W`: `v log t + v₀ ↦ v + ε v₀` intertwines `t^β ℂ((t))[log t]` (degree `≤ 1`) with
  `T_{β,2}`, and a bounded `P`-orbit is a bounded `B`-orbit (`[P, Q] = 1`, lowest shift of `P`).
* So `π₀ W ⊂ U₁` has every large position. `U₁` is closed, hence `T^{≥K} ⊂ U₁`.
* `W` has unit positions in every class mod `w`. Otherwise, a finite-codimension argument on
  `π₀ (W ∩ T^{≥M})` gives a contradiction. Moving down by `P` then gives all large unit
  positions, so `T_R^{≥B} ⊂ W`. No value-group hypothesis is needed for this.
* The tail of `no_log` (freeness of `W / T^{≥N}`, trace formula over `R`, `ε`-coefficient
  `1 ≠ 0`) then gives the contradiction.
-/

noncomputable section

namespace DC1.Indicial.LogLat

open DC1 Polynomial DualNumber TrivSqZeroExt

local notation "R" => DualNumber ℂ

set_option synthInstance.maxHeartbeats 400000

/-! ## Bounded `P`-orbits are bounded `B`-orbits -/

section bdd

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (N : Module.End ℂ V) (P : Rt)

/-- `u` has a bounded `P`-orbit. -/
def BddV (u : TV V) : Prop := ∃ M : ℤ, ∀ k : ℕ, Ge M ((act N P ^ k) u)

/-- The operators preserving bounded `P`-orbits. -/
def StabV : Subring Rt where
  carrier := {z | ∀ u, BddV N P u → BddV N P (act N z u)}
  one_mem' u hu := by rw [map_one]; exact hu
  mul_mem' {a b} ha hb u hu := by rw [map_mul, Module.End.mul_apply]; exact ha _ (hb u hu)
  zero_mem' u _ := ⟨0, fun k => by rw [map_zero, LinearMap.zero_apply, map_zero]; exact ge_zero 0⟩
  add_mem' {a b} ha hb u hu := by
    obtain ⟨M, hM⟩ := ha u hu
    obtain ⟨M', hM'⟩ := hb u hu
    refine ⟨min M M', fun k => ?_⟩
    rw [map_add, LinearMap.add_apply, map_add]
    exact ge_add (ge_mono (min_le_left _ _) (hM k)) (ge_mono (min_le_right _ _) (hM' k))
  neg_mem' {a} ha u hu := by
    obtain ⟨M, hM⟩ := ha u hu
    refine ⟨M, fun k => ?_⟩
    rw [map_neg, LinearMap.neg_apply, map_neg]
    have := ge_smul (-1 : ℂ) (hM k)
    rwa [neg_one_smul] at this

theorem P_mem_StabV : P ∈ StabV N P := by
  rintro u ⟨M, hM⟩
  refine ⟨M, fun k => ?_⟩
  have := hM (k + 1)
  rwa [pow_succ, Module.End.mul_apply] at this

theorem Q_mem_StabV {Q : Rt} (hPQ : P * Q - Q * P = 1) : Q ∈ StabV N P := by
  rintro u ⟨M, hM⟩
  obtain ⟨s₀, hs₀⟩ := exists_lowerBd Q
  set p := act N P
  set q := act N Q
  refine ⟨min M (M + s₀), fun k => ?_⟩
  rcases k with _ | k
  · rw [pow_zero, Module.End.one_apply]
    have := ge_act N hs₀ (hM 0)
    rw [pow_zero, Module.End.one_apply] at this
    exact ge_mono (min_le_right _ _) this
  · have hpq : p * q - q * p = 1 := by
      have := congrArg (act N) hPQ
      rwa [map_sub, map_mul, map_mul, map_one] at this
    have hc := comm_pow p q hpq k
    have h2 : ∀ x : TV V, ((k : Module.End ℂ (TV V)) + 1) x = ((k : ℂ) + 1) • x := by
      intro x
      rw [LinearMap.add_apply, Module.End.natCast_apply, Module.End.one_apply,
        add_smul (k : ℂ) 1 x, one_smul, Nat.cast_smul_eq_nsmul]
    have : (p ^ (k + 1)) (q u) = q ((p ^ (k + 1)) u) + ((k : ℂ) + 1) • (p ^ k) u := by
      have := congrArg (fun F : Module.End ℂ (TV V) => F u) hc
      simp only [Module.End.mul_apply, LinearMap.sub_apply] at this
      rw [this, h2]; abel
    rw [this]
    exact ge_add (ge_mono (min_le_right _ _) (ge_act N hs₀ (hM (k + 1))))
      (ge_smul _ (ge_mono (min_le_left _ _) (hM k)))

theorem cst_mem_StabV (c : ℂ) : cst c ∈ StabV N P := by
  rintro u ⟨M, hM⟩
  refine ⟨M, fun k => ?_⟩
  rw [act_cst, map_smul]
  exact ge_smul c (hM k)

theorem Bt_le_StabV {Q : Rt} (hPQ : P * Q - Q * P = 1) : Bt P Q ≤ StabV N P := by
  refine (Subring.closure_le).2 ?_
  rintro z ((rfl | rfl) | ⟨c, rfl⟩)
  · exact P_mem_StabV N z
  · exact Q_mem_StabV N P hPQ
  · exact cst_mem_StabV N P c

/-- A bounded `P`-orbit lies above the positions where the lowest coefficient is injective. -/
theorem ge_of_bdd {w : ℤ} (hlow : HasLowestShift P (-w)) (hw : 0 < w) {i : ℤ}
    (hinj : ∀ m < i, Function.Injective (lowC N P (-w) m)) {u : TV V} (hu : BddV N P u) :
    Ge i u := by
  by_contra h
  have hne : u ≠ 0 := by rintro rfl; exact h (ge_zero i)
  obtain ⟨n, hn, hcn⟩ := exists_low u hne
  have hni : n < i := by
    by_contra h'
    exact h (ge_mono (not_lt.1 h') hn)
  obtain ⟨M, hM⟩ := hu
  set k : ℕ := (n - M + 1).toNat
  have hk1 : (n - M + 1) ≤ (k : ℤ) := by simp [k]
  have hk2 : (k : ℤ) ≤ (k : ℤ) * w := by nlinarith
  have hd := descend N hlow hinj hni hn hcn hw.le k
  exact hd.2 (hM k _ (by omega))

end bdd

section scalarS

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℂ 𝕜]

theorem mem_Sb_of_bdd (β' : 𝕜) {P Q : Rt} (hPQ : P * Q - Q * P = 1) {w : ℤ}
    (hlow : HasLowestShift P (-w)) (hw : 0 < w) {i : ℤ}
    (hinj : ∀ m < i, Function.Injective (lowC (scalN β') P (-w) m)) {u : TV 𝕜}
    (hu : BddV (scalN β') P u) : u ∈ Sb β' P Q i := fun z hz =>
  ge_of_bdd (scalN β') P hlow hw hinj (Bt_le_StabV (scalN β') P hPQ hz u hu)

end scalarS

/-! ## `v log t + v₀ ↦ v + ε v₀` -/

/-- `a + b ε ↦ a L + b`. -/
def psiR : R →ₗ[ℂ] ℂ[X] := (monomial 1) ∘ₗ prE + (monomial 0) ∘ₗ sndE

theorem psiR_apply (r : R) : psiR r = monomial 1 (fst r) + monomial 0 (snd r) := rfl

theorem psiR_intertwine (β : ℂ) (r : R) : psiR (scalN (bE β) r) = logN β (psiR r) := by
  rw [psiR_apply, psiR_apply]
  simp only [scalN, bE, logN, LinearMap.mulLeft_apply, fst_mul, DualNumber.snd_mul, fst_add,
    algebraMap_eq_inl, fst_inl, snd_inl, fst_eps, snd_eps, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.one_apply, map_add, derivative_monomial]
  ext j
  rcases j with _ | _ | j <;> simp [coeff_monomial] <;> ring

theorem psiR_injective : Function.Injective psiR := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro r hr
  rw [psiR_apply] at hr
  have h1 := congrArg (fun p : ℂ[X] => p.coeff 1) hr
  have h0 := congrArg (fun p : ℂ[X] => p.coeff 0) hr
  simp [coeff_monomial] at h1 h0
  exact TrivSqZeroExt.ext h1 h0

theorem ge_psiR_iff {M : ℤ} {x : TV R} : Ge M (mapT psiR x) ↔ Ge M x := by
  constructor
  · intro h m hm; exact psiR_injective (by rw [← cf_mapT, h m hm, map_zero])
  · intro h m hm; rw [cf_mapT, h m hm, map_zero]

theorem act_psiR (β : ℂ) (L : Rt) (x : TV R) :
    act (logN β) L (mapT psiR x) = mapT psiR (act (scalN (bE β)) L x) :=
  act_mapT (fun r => psiR_intertwine β r) L x

theorem act_pow_psiR (β : ℂ) (L : Rt) (k : ℕ) (x : TV R) :
    (act (logN β) L ^ k) (mapT psiR x) = mapT psiR ((act (scalN (bE β)) L ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih, act_psiR]; rfl

/-- `v + ε v₀`. -/
def yv (v v₀ : HalfInt.LS) : TV R := mapT inlE (ofLS v) + mapT embE (ofLS v₀)

theorem psiR_yv (v v₀ : HalfInt.LS) : mapT psiR (yv v v₀) = Sec5B.lu v v₀ := by
  apply TV.ext; intro n
  simp [yv, Sec5B.lu, psiR_apply, inlE, embE, prE, sndE, algebraMap_eq_inl, Polynomial.smul_eq_C_mul]

theorem prE_yv (v v₀ : HalfInt.LS) : mapT prE (yv v v₀) = ofLS v := by
  apply TV.ext; intro n
  simp [yv, inlE, embE, prE, algebraMap_eq_inl]

/-- `U_2(β) ⊂ π₀ (bounded orbits in T_{β,2})`. -/
theorem lift_U2 {β : ℂ} {P : Rt} {v : HalfInt.LS} (hv : v ∈ HalfInt.U2 β P) :
    ∃ y : TV R, BddV (scalN (bE β)) P y ∧ mapT prE y = ofLS v := by
  obtain ⟨v₀, hg⟩ := hv
  rw [← Sec5B.psiL_lu, Sec5B.bddOrbit_psiL_iff] at hg
  refine ⟨yv v v₀, ?_, prE_yv v v₀⟩
  obtain ⟨M, hM⟩ := hg
  refine ⟨M, fun k => ?_⟩
  have := hM k
  rw [← psiR_yv, act_pow_psiR, ge_psiR_iff] at this
  exact this

/-! ## The contradiction -/

variable {P Q : Rt}

theorem no_full (hPQ : P * Q - Q * P = 1) (w : ℕ) (hw : 0 < w)
    (hlow : HasLowestShift P (-(w : ℤ))) (β : ℂ) (N₂ : ℤ)
    (hpos : ∀ n ≥ N₂, n ∈ HalfInt.positions (HalfInt.U2 β P)) : False := by
  classical
  have hwz : (0 : ℤ) < w := by exact_mod_cast hw
  obtain ⟨i, Mw, hiMw, hwin⟩ := exists_window hlow.1 β
  have hinjR : ∀ m < i, Function.Injective (lowC (scalN (bE β)) P (-(w : ℤ)) m) := by
    intro m hm v v' hvv
    simp only [lowC, aeval_scalN] at hvv
    have hu : IsUnit (aeval (bE β) ((shiftPoly P (-(w : ℤ))).comp (shX m))) := by
      apply isUnit_aeval_bE
      rw [eval_comp]
      simp only [shX, eval_add, eval_X, eval_C]
      intro h0
      have := (hwin m h0).1
      omega
    exact hu.mul_left_cancel hvv
  obtain ⟨b, hQb⟩ := exists_lowerBd_nat Q
  have hPa : LowerBd P (-(w : ℤ)) := HasLowestShift.lowerBd hlow
  set U₁ := Sb β P Q i with hU₁
  set W := Sb (bE β) P Q i with hW
  have hstabW : ∀ z ∈ Bt P Q, ∀ y ∈ W, act (scalN (bE β)) z y ∈ W :=
    fun z hz y hy => Sb_stable (bE β) P Q i hz hy
  have hstabU : ∀ z ∈ Bt P Q, ∀ y ∈ U₁, act (scalN β) z y ∈ U₁ :=
    fun z hz y hy => Sb_stable β P Q i hz hy
  -- positions of `π₀ W`
  have hposW : ∀ n ≥ N₂, ∃ y ∈ W, Ge n (mapT prE y) ∧ cf (mapT prE y) n ≠ 0 := by
    intro n hn
    obtain ⟨v, hv, hv0, hord⟩ := hpos n hn
    obtain ⟨y, hyb, hyπ⟩ := lift_U2 hv
    refine ⟨y, mem_Sb_of_bdd (bE β) hPQ hlow hwz hinjR hyb, ?_, ?_⟩
    · rw [hyπ]; intro m hm
      show v.coeff m = 0
      exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hord]; exact hm)
    · rw [hyπ]
      show v.coeff n ≠ 0
      rw [← hord]; exact fun h => hv0 (HahnSeries.coeff_order_eq_zero.1 h)
  -- `T^{≥N₂} ⊂ U₁`
  have hK : ∀ v, Ge N₂ v → v ∈ U₁ := by
    refine ge_le_of_unitPos U₁ (fun v hv => Sb_closed β P Q i hv) N₂ (fun n hn => ?_)
    obtain ⟨y, hy, hge, hc⟩ := hposW n hn
    exact ⟨mapT prE y, prE_mem β P Q i hy, hge, isUnit_iff_ne_zero.mpr hc⟩
  have hunitR : ∀ g : ℂ[X], g ≠ 0 → ∃ B : ℤ, ∀ n ≥ B, IsUnit (aeval (bE β) (g.comp (shX n))) := by
    intro g hg
    obtain ⟨_, Mg, -, hwg⟩ := exists_window hg β
    refine ⟨Mg, fun n hn => isUnit_aeval_bE β _ ?_⟩
    rw [eval_comp]; simp only [shX, eval_add, eval_X, eval_C]
    intro h; have := (hwg n h).2; omega
  -- a lowest position of `π₀ y`, `y ∈ W ∩ T^{≥M}`, is a unit position of `W`
  have hπ : ∀ M ≥ N₂, ∀ y ∈ W, Ge M y → ∀ n, Ge n (mapT prE y) → cf (mapT prE y) n ≠ 0 →
      UnitPos W n := by
    intro M hM y hy hge n hn hcn
    have hnM : M ≤ n := by
      by_contra h; exact hcn (ge_prE hge n (by omega))
    let z := mapT embE (trc n (mapT sndE y))
    have hz : z ∈ W := (embE_mem_iff β P Q i).mpr (hK _ (fun m hm => by
      rw [cf_trc, cf_mapT, hge m (by omega)]; simp))
    refine ⟨y - z, W.sub_mem hy hz, fun m hm => ?_, ?_⟩
    · have h1 : fst (cf y m) = 0 := by
        have := hn m hm; simpa [prE] using this
      rw [cf_sub, cf_mapT, cf_trc, if_pos hm, cf_mapT]
      apply TrivSqZeroExt.ext <;> simp [embE, sndE, h1]
    · rw [cf_sub, cf_mapT, cf_trc, if_neg (lt_irrefl n), map_zero, sub_zero,
        isUnit_iff_isUnit_fst]
      exact isUnit_iff_ne_zero.mpr (by simpa [prE] using hcn)
  -- unit positions in every class mod `w`
  have hres : ∀ c M₀ : ℤ, ∃ n ≥ M₀, (w : ℤ) ∣ n - c ∧ UnitPos W n := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨c, M₀, hM₀⟩ := hcon
    set M := max M₀ N₂
    set D := Module.finrank ℂ (Finset.Ico i M → R)
    set T : ℕ := (M - c).toNat
    let nn : Fin (D + 1) → ℤ := fun j => c + w * (T + j)
    have hnn : ∀ j, M ≤ nn j := by
      intro j
      have h1 : (M - c) ≤ (T : ℤ) := by simp [T]
      have h2 : ((T : ℤ) + j) ≤ (w : ℤ) * (T + j) := by nlinarith
      simp only [nn]; omega
    have hnn_mono : ∀ j j' : Fin (D + 1), j < j' → nn j < nn j' := by
      intro j j' hjj
      have : (j : ℤ) < j' := by exact_mod_cast hjj
      simp only [nn]; nlinarith
    have hy : ∀ j, ∃ y ∈ W, Ge (nn j) (mapT prE y) ∧ cf (mapT prE y) (nn j) ≠ 0 :=
      fun j => hposW _ (le_trans (le_max_right _ _) (hnn j))
    choose y hyW hyge hycf using hy
    let f : Fin (D + 1) → (Finset.Ico i M → R) := fun j m => cf (y j) m
    have hnli : ¬ LinearIndependent ℂ f := by
      intro hli
      have h1 := hli.fintype_card_le_finrank
      rw [Fintype.card_fin] at h1
      have h2 : D + 1 ≤ D := h1
      omega
    obtain ⟨g, hg, j₀', hj₀'⟩ := Fintype.not_linearIndependent_iff.mp hnli
    set S := Finset.univ.filter (fun j => g j ≠ 0)
    have hS : S.Nonempty := ⟨j₀', by simp [S, hj₀']⟩
    set j₀ := S.min' hS
    have hj₀ : g j₀ ≠ 0 := by
      have := S.min'_mem hS; simpa [S] using this
    have hmin : ∀ j, g j ≠ 0 → j₀ ≤ j := fun j hj => S.min'_le j (by simp [S, hj])
    set Y : TV R := ∑ j, g j • y j
    have hYW : Y ∈ W := (W.restrictScalars ℂ).sum_mem fun j _ =>
      (W.restrictScalars ℂ).smul_mem (g j) (hyW j)
    have hYge : Ge M Y := by
      intro m hm
      by_cases hmi : m < i
      · exact Sb_ge (bE β) P Q i hYW m hmi
      · have := congrFun hg ⟨m, Finset.mem_Ico.mpr ⟨by omega, hm⟩⟩
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, f] at this
        simp only [Y, cf_sum, cf_smul]
        exact this
    have hπY : mapT prE Y = ∑ j, g j • mapT prE (y j) := by
      simp only [Y, map_sum, map_smul]
    have hterm : ∀ j, ∀ m < nn j₀, g j • cf (mapT prE (y j)) m = 0 := by
      intro j m hm
      by_cases hgj : g j = 0
      · rw [hgj, zero_smul]
      · have hle : nn j₀ ≤ nn j := by
          rcases eq_or_lt_of_le (hmin j hgj) with h | h
          · rw [h]
          · exact (hnn_mono _ _ h).le
        rw [hyge j m (by omega), smul_zero]
    have hge0 : Ge (nn j₀) (mapT prE Y) := by
      intro m hm
      rw [hπY, cf_sum]
      simp only [cf_smul]
      exact Finset.sum_eq_zero fun j _ => hterm j m hm
    have hcf0 : cf (mapT prE Y) (nn j₀) ≠ 0 := by
      rw [hπY, cf_sum]
      simp only [cf_smul]
      rw [Finset.sum_eq_single j₀]
      · exact smul_ne_zero hj₀ (hycf j₀)
      · intro j _ hj
        by_cases hgj : g j = 0
        · rw [hgj, zero_smul]
        · have hlt : j₀ < j := lt_of_le_of_ne (hmin j hgj) (Ne.symm hj)
          rw [hyge j _ (hnn_mono _ _ hlt), smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hU := hπ M (le_max_right _ _) Y hYW hYge _ hge0 hcf0
    refine hM₀ (nn j₀) (le_trans (le_max_left _ _) (hnn j₀)) ⟨T + j₀, by simp [nn]⟩ hU
  -- all large unit positions
  obtain ⟨B, hB⟩ := hunitR _ hlow.1
  have hmove : ∀ n ≥ B, UnitPos W n → UnitPos W (n - w) := by
    intro n hn hA
    have := unitPos_move (bE β) P Q W hstabW (P_mem_Bt P Q) hlow (hB n hn) hA
    rwa [show n + -(w : ℤ) = n - w by ring] at this
  have hall : ∀ m ≥ B, UnitPos W m := by
    intro m hm
    obtain ⟨n, hn, ⟨d, hd⟩, hA⟩ := hres m m
    have hd0 : 0 ≤ d := by
      by_contra h; push_neg at h; nlinarith
    have hk : ∀ k : ℕ, UnitPos W (m + w * k) → UnitPos W m := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hA'
        apply ih
        have := hmove _ (by push_cast; nlinarith) hA'
        rwa [show m + (w : ℤ) * ((k + 1 : ℕ) : ℤ) - w = m + w * k by push_cast; ring] at this
    apply hk d.toNat
    rwa [Int.toNat_of_nonneg hd0, show m + (w : ℤ) * d = n by omega]
  have hK' : ∀ v, Ge B v → v ∈ W := ge_le_of_unitPos W (fun v hv => Sb_closed (bE β) P Q i hv) B hall
  -- `π₀ W = U₁`
  let V : Submodule ℂ (TV ℂ) := (W.restrictScalars ℂ).map (mapT prE)
  have hVU : V ≤ U₁ := by rintro _ ⟨y, hy, rfl⟩; exact prE_mem β P Q i hy
  have hVstab : ∀ z ∈ Bt P Q, ∀ v ∈ V, actK β z v ∈ V := by
    rintro z hz _ ⟨y, hy, rfl⟩
    exact ⟨_, hstabW z hz y hy, (act_prE β z y).symm⟩
  have hUV : U₁ ≤ V := le_of_lattice β P Q i V U₁ hVU (hVstab P (P_mem_Bt P Q))
    (hVstab Q (Q_mem_Bt P Q)) (fun y hy => hstabU P (P_mem_Bt P Q) y hy)
    (fun y hy => hstabU Q (Q_mem_Bt P Q) y hy) hPQ B (fun y hy => Sb_ge β P Q i hy)
    (fun v hv => ⟨mapT inlE v, hK' _ (fun m hm => by rw [cf_mapT, hv m hm, map_zero]), by
      apply TV.ext; intro n; rfl⟩)
  -- freeness of `Y = W / T^{≥N}`
  set N := B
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
    (fun y hy => hstabU P (P_mem_Bt P Q) y hy) (fun y hy => hstabU Q (Q_mem_Bt P Q) y hy) N₂ hK
  have h := trace_formula_poly (bE β) P Q W N hN (fun y hy => hstabW P (P_mem_Bt P Q) y hy)
    (fun y hy => hstabW Q (Q_mem_Bt P Q) y hy) hPQ w b hPa hQb
  rw [hc] at h
  have h2 := congrArg snd h
  simp [TrivSqZeroExt.snd_natCast, bE, algebraMap_eq_inl] at h2

end DC1.Indicial.LogLat
