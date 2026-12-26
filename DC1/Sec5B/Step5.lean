import DC1.Sec5B.Step4
import DC1.Sec5B.LogLattice

/-!
# Step 5 of `prop:log` over `R = ℂ[ε]/ε²`: filling, `π₀`

* `fill`: if the positions `m ≥ n₀` of a `ℂ`-space `V` are "good", `C t^{β'+m} ∈ W` at good `m`
  and `π₀ (C t^{β'+m}) ∈ V`, then every `v ∈ V ∩ T^{≥n₀}` is `π₀ y` with `y ∈ W ∩ T^{≥n₀}`
  (an infinite sum of `C`-vectors; closedness of `W`).
* `pi0_ge_of_noUnit`: if no `J_m` (`m ≥ M`) has a unit, `π₀ (W ∩ T^{≥M}) = 0` (peeling).
-/

noncomputable section

namespace DC1.Sec5B

open DC1 Polynomial Indicial TrivSqZeroExt

set_option synthInstance.maxHeartbeats 400000

local notation "R" => DualNumber ℂ

theorem prE_inl_mul (a : ℂ) (r : R) : prE (inl a * r) = a * prE r := by
  simp [prE]

theorem prE_mul (c r : R) : prE (c * r) = fst c * prE r := by
  simp [prE]

theorem mapT_prE_smul (c : R) (x : TV R) : mapT prE (c • x) = fst c • mapT prE x := by
  apply TV.ext; intro n
  rw [cf_mapT, cf_smulK, prE_mul, cf_smul, cf_mapT, smul_eq_mul]

theorem prE_one : prE (1 : R) = 1 := by simp [prE]

/-- **Filling.** -/
theorem fill {W : Submodule R (TV R)} (hclosed : ∀ v, (∀ K : ℤ, ∃ s ∈ W, Ge K (v - s)) → v ∈ W)
    (β' : R) {C : H1Skew.SX} (hC : H1Skew.Low (C - 1) 1) {n₀ : ℤ} (good : ℤ → Prop)
    (hz : ∀ m ≥ n₀, good m → cvec β' C m ∈ W) (V : Submodule ℂ (TV ℂ))
    (hπ : ∀ m ≥ n₀, good m → mapT prE (cvec β' C m) ∈ V)
    (hV : ∀ r ∈ V, ∀ m ≥ n₀, Ge m r → Indicial.cf r m ≠ 0 → good m) {v : TV ℂ} (hv : v ∈ V)
    (hvge : Ge n₀ v) : ∃ y ∈ W, Ge n₀ y ∧ mapT prE y = v := by
  classical
  let step : ℕ → TV R → TV R := fun k s =>
    s + (inl (Indicial.cf (v - mapT prE s) (n₀ + k)) : R) • cvec β' C (n₀ + k)
  let s : ℕ → TV R := fun k => Nat.rec 0 step k
  have hs0 : s 0 = 0 := rfl
  have hsS : ∀ k, s (k + 1) = step k (s k) := fun k => rfl
  have hinv : ∀ k : ℕ, s k ∈ W ∧ Ge n₀ (s k) ∧ mapT prE (s k) ∈ V ∧
      Ge (n₀ + k) (v - mapT prE (s k)) := by
    intro k
    induction k with
    | zero =>
      rw [hs0, map_zero, sub_zero]
      exact ⟨W.zero_mem, ge_zero _, V.zero_mem, by simpa using hvge⟩
    | succ k ih =>
      obtain ⟨hW, hge, hV', hres⟩ := ih
      set a := Indicial.cf (v - mapT prE (s k)) (n₀ + k)
      have hgood : a ≠ 0 → good (n₀ + k) := fun ha =>
        hV _ (V.sub_mem hv hV') _ (by omega) hres ha
      have hπs : mapT prE (s (k + 1)) = mapT prE (s k) + a • mapT prE (cvec β' C (n₀ + k)) := by
        rw [hsS]; simp only [step]; rw [map_add, mapT_prE_smul]; rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hsS]; simp only [step]
        by_cases ha : a = 0
        · rw [show Indicial.cf (v - mapT prE (s k)) (n₀ + k) = a from rfl, ha]
          convert W.add_mem hW W.zero_mem using 2
          rw [TrivSqZeroExt.inl_zero]; exact zero_smul R (cvec β' C (n₀ + k))
        · exact W.add_mem hW (W.smul_mem _ (hz _ (by omega) (hgood ha)))
      · rw [hsS]; simp only [step]
        exact ge_add hge (ge_smulK _ (ge_mono (by omega) (cvec_ge β' hC _)))
      · rw [hπs]
        by_cases ha : a = 0
        · rw [ha]
          convert V.add_mem hV' V.zero_mem using 2
          exact zero_smul _ _
        · exact V.add_mem hV' (V.smul_mem _ (hπ _ (by omega) (hgood ha)))
      · rw [hπs]
        intro m hm
        have hc := cvec_ge β' hC (n₀ + k)
        rw [cf_sub, cf_add, cf_smul, cf_mapT prE (cvec β' C (n₀ + k))]
        rcases lt_or_eq_of_le (show m ≤ n₀ + k by push_cast at hm; omega) with h1 | h1
        · have := hres m h1
          rw [cf_sub] at this
          rw [hc m h1, map_zero, smul_zero, add_zero]; exact this
        · rw [h1, cf_cvec_self β' hC, prE_one, smul_eq_mul, mul_one]
          simp only [a, cf_sub]; ring
  obtain ⟨y, hyge, hy⟩ := exists_limit s (fun k => (hinv k).2.1) (fun k => by
    rw [hsS]; simp only [step, add_sub_cancel_left]
    exact ge_smulK _ (cvec_ge β' hC _))
  refine ⟨y, hclosed y fun K => ⟨s (K - n₀).toNat, (hinv _).1, ge_mono ?_ (hy _)⟩, hyge, ?_⟩
  · omega
  · apply TV.ext; intro m
    have h1 := hy (m - n₀ + 1).toNat m (by omega)
    have h2 := (hinv (m - n₀ + 1).toNat).2.2.2 m (by omega)
    rw [cf_sub] at h1 h2
    rw [cf_mapT, sub_eq_zero.1 h1, ← cf_mapT, sub_eq_zero.1 h2]

/-! ## No units ⇒ `π₀ (W ∩ T^{≥M}) = 0` -/

section nounit

variable {W : Submodule R (TV R)} (β' : R) {P Q : Rt}
  (hstab : ∀ z ∈ Bt P Q, ∀ x ∈ W, Indicial.act (scalN β') z x ∈ W)
  (hclosed : ∀ v, (∀ K : ℤ, ∃ s ∈ W, Ge K (v - s)) → v ∈ W)
  {a b : Rt} (ha : a ∈ Bt P Q) (hb : b ∈ Bt P Q) (hb0 : b ≠ 0) {C : H1Skew.SX}
  (hϑ : H1Skew.Low (varth a b - H1Skew.θX) 1) (heig : varth a b * C = C * H1Skew.θX)
  (hC : H1Skew.Low (C - 1) 1)
  {h₀ : ℤ} (hah : HasLowestShift a h₀) (hbh : HasLowestShift b h₀) {M : ℤ}
  (hJ : ∀ n ≥ M, Jn W (n + h₀) = Jn W n)
  (hu : ∀ n ≥ M, IsUnit (aeval β' ((shiftPoly b h₀).comp (shX n))))
  (hregϑ : RegS β' M (varth a b)) (hregC : RegS β' M C)

include hstab hclosed ha hb hb0 hϑ heig hC hah hbh hJ hu hregϑ hregC in
theorem pi0_zero_of_noUnit (hno : ∀ m ≥ M, ∀ c ∈ Jn W m, fst c = 0) {x : TV R} (hxW : x ∈ W)
    (hx : Ge M x) : mapT prE x = 0 := by
  apply eq_zero_of_ge_all
  intro K
  obtain ⟨c, hcJ, -, hge⟩ := peel β' hstab hclosed ha hb hb0 hϑ heig hC hah hbh hJ hu hregϑ hregC
    le_rfl hxW hx (K - M).toNat
  have h1 := ge_prE hge
  rw [map_sub, map_sum] at h1
  have h2 : ∑ j ∈ Finset.range (K - M).toNat, mapT prE (c j • cvec β' C (M + (j : ℕ))) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [mapT_prE_smul, hno _ (by omega) _ (hcJ j)]; exact zero_smul ℂ _
  rw [h2, sub_zero] at h1
  exact ge_mono (by omega) h1

end nounit

/-! ## Comparison of lattices -/

/-- `T ≤ S` for `B`-stable `S ≤ T ⊂ T^{≥i}` with `T ∩ T^{≥K} ⊂ S`. -/
theorem le_of_lattice' (β : ℂ) (P Q : Rt) (i : ℤ) (S T : Submodule ℂ (TV ℂ)) (hST : S ≤ T)
    (hPS : ∀ x ∈ S, actK β P x ∈ S) (hQS : ∀ x ∈ S, actK β Q x ∈ S)
    (hPT : ∀ x ∈ T, actK β P x ∈ T) (hQT : ∀ x ∈ T, actK β Q x ∈ T) (hPQ : P * Q - Q * P = 1)
    (K : ℤ) (hlo : ∀ x ∈ T, Ge i x) (hK : ∀ v ∈ T, Ge K v → v ∈ S) : T ≤ S := by
  let Sc := S.comap T.subtype
  let win : T →ₗ[ℂ] (Finset.Ico i K → ℂ) :=
    { toFun := fun x n => Indicial.cf (x : TV ℂ) n
      map_add' := fun x y => by funext n; simp
      map_smul' := fun c x => by funext n; simp [cf_smulK] }
  have hker : LinearMap.ker win ≤ Sc := by
    intro x hx
    apply hK _ x.2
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

/-! ## `LS`-side -/

theorem toLS_mem_U1 {β : ℂ} {P Q : Rt} {i : ℤ} {u : TV ℂ} (hu : u ∈ Sb β P Q i) :
    Indicial.toLS u ∈ HalfInt.U1 β P := by
  rw [mem_U1_iff]
  refine ⟨i, fun k => ?_⟩
  rw [actR_pow_apply, actR_apply]
  exact hu _ ((Bt P Q).pow_mem (P_mem_Bt P Q) k)

theorem mem_positions_of {U : Submodule ℂ HalfInt.LS} {u : TV ℂ} (hu : Indicial.toLS u ∈ U) {m : ℤ}
    (hge : Ge m u) (hc : Indicial.cf u m ≠ 0) : m ∈ HalfInt.positions U := by
  have hne : Indicial.toLS u ≠ 0 := by
    intro h; apply hc; rw [← Indicial.ofLS_toLS u, h]; rfl
  refine ⟨_, hu, hne, le_antisymm ?_ ?_⟩
  · exact HahnSeries.order_le_of_coeff_ne_zero hc
  · by_contra hlt
    push_neg at hlt
    exact (fun h => hne (HahnSeries.coeff_order_eq_zero.1 h)) (hge _ hlt)

end DC1.Sec5B
