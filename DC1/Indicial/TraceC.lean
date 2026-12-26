import DC1.Indicial.CBasis

/-!
# The trace formula in the `C`-basis (Proposition `prop:star`, first part; `prop:log` Step 7)

Generic in a commutative `ℂ`-algebra `𝕜`. `W ⊂ TV 𝕜` stable under `P, Q` with `[P, Q] = 1`;
above `N₀` its positions are the classes `I` mod `e` (`hin`: `C t^{β'+n}` is approximated in `W`; `hout`: no element
of `W ∩ T^{≥n}` has a term at `n`); `W / W_{≥N₀}` is free and finite. Then for `N ≡ 0 (e)` large

  `dim W / W_{≥N} = Σ_{i ∈ I} 𝔉(β' + N + i)`,

with `𝔉 = bdryF` evaluated at `-(β'+N+i)` (`ptK`).
-/

noncomputable section

namespace DC1.Indicial

open DC1 Polynomial

set_option linter.unusedSectionVars false

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℂ 𝕜] [Nontrivial 𝕜]

/-- `T^{≥N}`. -/
def geK (N : ℤ) : Submodule 𝕜 (TV 𝕜) where
  carrier := {u | Ge N u}
  zero_mem' := fun n _ => cf_zero n
  add_mem' {u v} hu hv := fun n hn => by rw [cf_add, hu n hn, hv n hn, add_zero]
  smul_mem' c u hu := fun n hn => by rw [cf_smulK, hu n hn, mul_zero]

theorem mem_geK {N : ℤ} {u : TV 𝕜} : u ∈ geK N ↔ Ge N u := Iff.rfl

theorem ge_actK (β' : 𝕜) {m s : ℤ} {L : Rt} {u : TV 𝕜} (hu : Ge m u) (hs : H1Skew.Low (ι0 L) s) :
    Ge (m + s) (actK β' L u) := by
  rw [← rhoK_ι0 β' L hu]; exact ge_rhoK β' m hs u

/-- `C⁻¹` reads the `C`-coordinates: `C⁻¹ · C t^{β'+i} = t^{β'+i}`. -/
theorem rhoK_inv_cvec (β' : 𝕜) {C : H1Skew.SX} (hC : H1Skew.Low (C - 1) 1) {M : ℤ}
    (hreg : RegS β' M C) (hregi : RegS β' M C⁻¹) {i : ℤ} (hi : M ≤ i) :
    rhoK β' M C⁻¹ (cvec β' C i) = sgl i 1 := by
  have hlC := low_of_low_sub_one hC
  have hC0 : C ≠ 0 := fun h => by
    have := cf_zero_of_low_sub_one hC; rw [h, H1Skew.cf_zero] at this; exact zero_ne_one this
  have hm := rhoK_mul β' hreg hlC (f := C⁻¹) (by rwa [add_zero]) (sgl i 1)
  rw [add_zero] at hm
  rw [cvec_eq_rhoK β' hC hi, ← hm, inv_mul_cancel₀ hC0]
  apply TV.ext; intro p
  rw [rhoK_sgl β' hi, cf_sgl, H1Skew.cf_one, mul_one]
  by_cases h : p = i
  · rw [if_pos (by omega), if_pos h, evK_one]
  · rw [if_neg (by omega), if_neg h, evK_zero]

/-- Peeling off the `C`-basis vectors. -/
theorem peel_cvec (W : Submodule 𝕜 (TV 𝕜)) (γ : ℤ → TV 𝕜)
    (Hi : ℤ → Prop) [DecidablePred Hi] {n : ℤ} (k : ℕ)
    (hin : ∀ m, n ≤ m → m < n + k → Hi m → γ m ∈ W ∧ Ge m (γ m) ∧ cf (γ m) m = 1)
    (hout : ∀ m, n ≤ m → ¬ Hi m → ∀ x ∈ W, Ge m x → cf x m = 0) {x : TV 𝕜} (hxW : x ∈ W)
    (hx : Ge n x) :
    ∃ μ : ℤ → 𝕜, x - ∑ b ∈ (Finset.Ico n (n + k)).filter Hi, μ b • γ b ∈ W ∧
      Ge (n + k) (x - ∑ b ∈ (Finset.Ico n (n + k)).filter Hi, μ b • γ b) := by
  induction k with
  | zero => exact ⟨0, by simpa using hxW, by simpa using hx⟩
  | succ k ih =>
    obtain ⟨μ, hW, hge⟩ := ih (fun m h1 h2 h3 => hin m h1 (by push_cast; omega) h3)
    set y := x - ∑ b ∈ (Finset.Ico n (n + k)).filter Hi, μ b • γ b
    have hγ := fun h => hin (n + k) (by omega) (by push_cast; omega) h
    have hI : Finset.Ico n (n + ((k + 1 : ℕ) : ℤ)) = insert (n + k) (Finset.Ico n (n + k)) := by
      ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    have hnot : n + (k : ℤ) ∉ Finset.Ico n (n + k) := by simp
    by_cases hH : Hi (n + k)
    · refine ⟨Function.update μ (n + k) (cf y (n + k)), ?_⟩
      have hs : ∑ b ∈ (Finset.Ico n (n + ((k + 1 : ℕ) : ℤ))).filter Hi,
          Function.update μ (n + k) (cf y (n + k)) b • γ b =
          ∑ b ∈ (Finset.Ico n (n + k)).filter Hi, μ b • γ b +
            cf y (n + k) • γ (n + k) := by
        rw [hI, Finset.filter_insert, if_pos hH, Finset.sum_insert (by simp [hnot]),
          Function.update_self, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.mem_filter, Finset.mem_Ico] at hb
        rw [Function.update_of_ne (by omega)]
      rw [hs, ← sub_sub]
      refine ⟨W.sub_mem hW (W.smul_mem _ (hγ hH).1), fun p hp => ?_⟩
      rw [cf_sub, cf_smulK]
      by_cases hp' : p < n + k
      · rw [hge p hp', (hγ hH).2.1 p hp', mul_zero, sub_zero]
      · have : p = n + k := by push_cast at hp; omega
        subst this; rw [(hγ hH).2.2, mul_one, sub_self]
    · refine ⟨μ, ?_, fun p hp => ?_⟩
      · rw [hI, Finset.filter_insert, if_neg hH]; exact hW
      · rw [hI, Finset.filter_insert, if_neg hH]
        by_cases hp' : p < n + k
        · exact hge p hp'
        · have : p = n + k := by push_cast at hp; omega
          subst this; exact hout _ (by omega) hH y hW hge

/-- Splitting a window into classes mod `e`. -/
theorem sum_classes {M : Type*} [AddCommMonoid M] {e : ℕ} (he : 0 < e) {I : Finset ℕ}
    (hI : I ⊆ Finset.range e) {N : ℤ} (hNe : (e : ℤ) ∣ N) (k₁ k₂ : ℤ) (f : ℤ → M) :
    ∑ u ∈ (Finset.Ico (N + k₁ * e) (N + k₂ * e)).filter (fun u => (u % (e : ℤ)).toNat ∈ I), f u =
      ∑ i ∈ I, ∑ a ∈ Finset.Ico k₁ k₂, f (N + i + a * e) := by
  obtain ⟨n₀, rfl⟩ := hNe
  have hE : (0 : ℤ) < e := by exact_mod_cast he
  have hcls : ∀ i ∈ I, ∀ a : ℤ, ((e : ℤ) * n₀ + i + a * e) % e = i := by
    intro i hi a
    have hie : (i : ℤ) < e := by have := Finset.mem_range.1 (hI hi); omega
    rw [show (e : ℤ) * n₀ + i + a * e = i + e * (n₀ + a) by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by positivity) hie]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun ia => (e : ℤ) * n₀ + ia.1 + ia.2 * e)
    (fun u => ((u % (e : ℤ)).toNat, u / e - n₀)) ?_ ?_ ?_ ?_ ?_
  · intro ia hia
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico] at hia
    obtain ⟨hi, ha1, ha2⟩ := hia
    have hie : (ia.1 : ℤ) < e := by have := Finset.mem_range.1 (hI hi); omega
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [hcls _ hi]; simpa using hi
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hu
    obtain ⟨⟨h1, h2⟩, hu⟩ := hu
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico]
    have hd := Int.emod_add_mul_ediv u e
    have hr0 := Int.emod_nonneg u hE.ne'
    have hr1 := Int.emod_lt_of_pos u hE
    refine ⟨hu, ?_, ?_⟩
    · by_contra h; push_neg at h; nlinarith
    · by_contra h; push_neg at h; nlinarith
  · intro ia hia
    simp only [Finset.mem_coe, Finset.mem_product] at hia
    have hie : (ia.1 : ℤ) < e := by have := Finset.mem_range.1 (hI hia.1); omega
    rw [hcls _ hia.1]
    refine Prod.ext (by simp) ?_
    simp only
    rw [show (e : ℤ) * n₀ + ia.1 + ia.2 * e = ia.1 + e * (n₀ + ia.2) by ring,
      Int.add_mul_ediv_left _ _ hE.ne', Int.ediv_eq_zero_of_lt (by positivity) hie]
    ring
  · intro u hu
    simp only
    have hd := Int.emod_add_mul_ediv u e
    have hr0 := Int.emod_nonneg u hE.ne'
    rw [Int.toNat_of_nonneg hr0]
    linear_combination hd
  · intro ia _; rfl

/-- `𝔉` evaluated at `-(β'+s)`, termwise. -/
theorem evK_bdryF {β' : 𝕜} {e A : ℕ} {P' Q' : H1Skew.SX} {R : ℤ} (hP : RegS β' R P')
    (hQ : RegS β' R Q') {s : ℤ} (hs : R + (A : ℤ) * e ≤ s) :
    evK (ptK β' s) (bdryF e A P' Q') = ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.range (A + 1),
      (evK (ptK β' (s + (b : ℤ) * e)) (H1Skew.cf P' (-(((a : ℤ) + b) * e))) *
          evK (ptK β' (s + -((a : ℤ) * e))) (H1Skew.cf Q' (((a : ℤ) + b) * e)) -
        evK (ptK β' (s + (b : ℤ) * e)) (H1Skew.cf Q' (-(((a : ℤ) + b) * e))) *
          evK (ptK β' (s + -((a : ℤ) * e))) (H1Skew.cf P' (((a : ℤ) + b) * e))) := by
  have he0 : (0 : ℤ) ≤ e := by positivity
  have h1 : ∀ b : ℕ, ∀ k, RegK (ptK β' (s + (b : ℤ) * e)) (H1Skew.cf P' k) ∧
      RegK (ptK β' (s + (b : ℤ) * e)) (H1Skew.cf Q' k) := fun b k =>
    ⟨hP k _ (by nlinarith), hQ k _ (by nlinarith)⟩
  have h2 : ∀ a ∈ Finset.Icc 1 A, ∀ k, RegK (ptK β' (s + -((a : ℤ) * e))) (H1Skew.cf P' k) ∧
      RegK (ptK β' (s + -((a : ℤ) * e))) (H1Skew.cf Q' k) := fun a ha k => by
    have : (a : ℤ) ≤ A := by have := (Finset.mem_Icc.1 ha).2; omega
    exact ⟨hP k _ (by nlinarith), hQ k _ (by nlinarith)⟩
  have hterm : ∀ a ∈ Finset.Icc 1 A, ∀ b : ℕ,
      RegK (ptK β' s) (H1Skew.τ ((b : ℤ) * e) (H1Skew.cf P' (-(((a : ℤ) + b) * e))) *
          H1Skew.τ (-((a : ℤ) * e)) (H1Skew.cf Q' (((a : ℤ) + b) * e)) -
        H1Skew.τ ((b : ℤ) * e) (H1Skew.cf Q' (-(((a : ℤ) + b) * e))) *
          H1Skew.τ (-((a : ℤ) * e)) (H1Skew.cf P' (((a : ℤ) + b) * e))) := fun a ha b =>
    ((regK_τ (h1 b _).1).mul (regK_τ (h2 a ha _).2)).sub
      ((regK_τ (h1 b _).2).mul (regK_τ (h2 a ha _).1))
  simp only [bdryF, Nat.cast_mul, Nat.cast_add]
  rw [evK_sum _ (fun a ha => RegK.sum _ (fun b _ => hterm a ha b))]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [evK_sum _ (fun b _ => hterm a ha b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [evK_sub ((regK_τ (h1 b _).1).mul (regK_τ (h2 a ha _).2))
      ((regK_τ (h1 b _).2).mul (regK_τ (h2 a ha _).1)),
    evK_mul (regK_τ (h1 b _).1) (regK_τ (h2 a ha _).2),
    evK_mul (regK_τ (h1 b _).2) (regK_τ (h2 a ha _).1),
    evK_τ (h1 b _).1, evK_τ (h2 a ha _).2, evK_τ (h1 b _).2, evK_τ (h2 a ha _).1]

theorem cf_fsum {α : Type*} (S : Finset α) (F : α → TV 𝕜) (p : ℤ) :
    cf (∑ j ∈ S, F j) p = ∑ j ∈ S, cf (F j) p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, cf_add, ih]

theorem ge_fsum {α : Type*} (S : Finset α) (F : α → TV 𝕜) {n : ℤ} (h : ∀ j ∈ S, Ge n (F j)) :
    Ge n (∑ j ∈ S, F j) := fun p hp => by
  rw [cf_fsum]; exact Finset.sum_eq_zero fun j hj => h j hj p hp

theorem geK_smul {n : ℤ} (c : 𝕜) {u : TV 𝕜} (h : Ge n u) : Ge n (c • u) := fun p hp => by
  rw [cf_smulK, h p hp, mul_zero]

theorem geK_mono {n m : ℤ} {u : TV 𝕜} (h : Ge n u) (hmn : m ≤ n) : Ge m u := fun p hp => h p (by omega)

theorem mk_fsum {M : Type*} [AddCommGroup M] [Module 𝕜 M] (p : Submodule 𝕜 M) {α : Type*}
    (S : Finset α) (f : α → M) :
    Submodule.Quotient.mk (p := p) (∑ a ∈ S, f a) = ∑ a ∈ S, Submodule.Quotient.mk (f a) :=
  map_sum p.mkQ f S

/-- The coefficient at `p`, as a linear form. -/
def cfL (p : ℤ) : TV 𝕜 →ₗ[𝕜] 𝕜 where
  toFun u := cf u p
  map_add' u v := cf_add u v p
  map_smul' c u := cf_smulK c u p

set_option maxHeartbeats 1000000 in
/-- **The trace formula in the `C`-basis.** -/
theorem trace_formula_C {β' : 𝕜} {Pt Qt : Rt} (hPQ : Pt * Qt - Qt * Pt = 1)
    {C : H1Skew.SX} (hC : H1Skew.Low (C - 1) 1) {e : ℕ} (he : 0 < e) (A : ℕ)
    (hPs : H1Skew.ShiftsIn (e : ℤ) (C⁻¹ * ι0 Pt * C))
    (hQs : H1Skew.ShiftsIn (e : ℤ) (C⁻¹ * ι0 Qt * C))
    (hlP : H1Skew.Low (ι0 Pt) (-((A * e : ℕ) : ℤ))) (hlQ : H1Skew.Low (ι0 Qt) (-((A * e : ℕ) : ℤ)))
    {M₀ : ℤ} (hregC : RegS β' M₀ C)
    (hregP : RegS β' (M₀ + ((A * e : ℕ) : ℤ)) (C⁻¹ * ι0 Pt * C))
    (hregQ : RegS β' (M₀ + ((A * e : ℕ) : ℤ)) (C⁻¹ * ι0 Qt * C))
    (W : Submodule 𝕜 (TV 𝕜)) (hWP : ∀ x ∈ W, actK β' Pt x ∈ W) (hWQ : ∀ x ∈ W, actK β' Qt x ∈ W)
    (I : Finset ℕ) (hI : I ⊆ Finset.range e) (N₀ : ℤ) (hN₀ : M₀ + ((A * e : ℕ) : ℤ) ≤ N₀)
    (hin : ∀ n ≥ N₀, (n % (e : ℤ)).toNat ∈ I → ∀ K : ℤ, ∃ g ∈ W, Ge n g ∧ Ge K (g - cvec β' C n))
    (hout : ∀ n ≥ N₀, (n % (e : ℤ)).toNat ∉ I → ∀ x ∈ W, Ge n x → cf x n = 0)
    [Module.Free 𝕜 (W ⧸ (geK N₀).comap W.subtype)]
    [Module.Finite 𝕜 (W ⧸ (geK N₀).comap W.subtype)]
    (N : ℤ) (hNe : (e : ℤ) ∣ N) (hN : N₀ + 2 * ((A * e : ℕ) : ℤ) ≤ N) :
    (Module.finrank 𝕜 (W ⧸ (geK N).comap W.subtype) : 𝕜) =
      ∑ i ∈ I, evK (ptK β' (N + i)) (bdryF e A (C⁻¹ * ι0 Pt * C) (C⁻¹ * ι0 Qt * C)) := by
  classical
  -- basic facts
  have hE : (0 : ℤ) < e := by exact_mod_cast he
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = ((A * e : ℕ) : ℤ) := ⟨_, rfl⟩
  have hKAe : K = (A : ℤ) * e := by rw [hK]; push_cast; ring
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  rw [← hK] at hlP hlQ hregP hregQ hN₀ hN
  have hlC := low_of_low_sub_one hC
  have hC0 : C ≠ 0 := fun h => by
    have := cf_zero_of_low_sub_one hC; rw [h, H1Skew.cf_zero] at this; exact zero_ne_one this
  have hregCi : RegS β' M₀ C⁻¹ := (hregC.inv hlC (fun n _ => by
    rw [cf_zero_of_low_sub_one hC, evK_one]; exact isUnit_one)).1
  have hlCi : H1Skew.Low C⁻¹ 0 := (hregC.inv hlC (fun n _ => by
    rw [cf_zero_of_low_sub_one hC, evK_one]; exact isUnit_one)).2
  set P' := C⁻¹ * ι0 Pt * C with hP'
  set Q' := C⁻¹ * ι0 Qt * C with hQ'
  have hlP' : H1Skew.Low P' (-K) := by simpa using (hlCi.mul hlP).mul hlC
  have hlQ' : H1Skew.Low Q' (-K) := by simpa using (hlCi.mul hlQ).mul hlC
  -- the operators on `W`
  set Pop : W →ₗ[𝕜] W := (actK β' Pt).restrict hWP
  set Qop : W →ₗ[𝕜] W := (actK β' Qt).restrict hWQ
  have hcomm : ∀ x, Pop (Qop x) - Qop (Pop x) = x := by
    intro x
    apply Subtype.ext
    have h := LinearMap.congr_fun (congrArg (actK β') hPQ) x.1
    rw [actK_sub, actK_mul, actK_mul, actK_one] at h
    simpa [Pop, Qop, LinearMap.restrict_apply] using h
  -- positions
  let Hi : ℤ → Prop := fun u => N₀ ≤ u ∧ (u % (e : ℤ)).toNat ∈ I
  have hcls : ∀ u v : ℤ, Hi v → N₀ ≤ u → ¬ Hi u → ¬ (e : ℤ) ∣ u - v := by
    intro u v hv hu hnu hd
    apply hnu
    refine ⟨hu, ?_⟩
    have : u % (e : ℤ) = v % (e : ℤ) := Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd hd)
    rw [this]; exact hv.2
  set c : ℤ := ((A : ℤ) + 1) * e with hc
  have hcK : K + e = c := by rw [hc, hKAe]; ring
  set T := (Finset.Ico N₀ N).filter Hi
  set B := (Finset.Ico N (N + c)).filter Hi
  set As := (Finset.Ico (N - K) N).filter Hi
  set F := (geK N).comap W.subtype
  set F₂ := (geK (N + c)).comap W.subtype
  set K₁ : ℤ := N + c + K
  let γ : ℤ → TV 𝕜 := fun u =>
    if h : Hi u then (hin u h.1 h.2 (max K₁ (u + 1))).choose else 0
  have hγW : ∀ u, γ u ∈ W := fun u => by
    by_cases h : Hi u
    · simp only [γ, dif_pos h]; exact (hin u h.1 h.2 _).choose_spec.1
    · simp only [γ, dif_neg h]; exact W.zero_mem
  have hγ : ∀ u, Hi u → Ge u (γ u) ∧ Ge (max K₁ (u + 1)) (γ u - cvec β' C u) := fun u h => by
    simp only [γ, dif_pos h]; exact (hin u h.1 h.2 _).choose_spec.2
  have hγK : ∀ u, Hi u → Ge K₁ (γ u - cvec β' C u) := fun u h =>
    geK_mono (hγ u h).2 (le_max_left _ _)
  have hγ1 : ∀ u, Hi u → cf (γ u) u = 1 := fun u h => by
    have := (hγ u h).2 u (lt_of_lt_of_le (lt_add_one u) (le_max_right _ _))
    rw [cf_sub, sub_eq_zero, cf_cvec_self β' hC] at this; exact this
  let g : ℤ → W := fun u => ⟨γ u, hγW u⟩
  have hgv : ∀ u, (g u : TV 𝕜) = γ u := fun u => rfl
  have hpeel : ∀ m, Hi m → γ m ∈ W ∧ Ge m (γ m) ∧ cf (γ m) m = 1 := fun m h =>
    ⟨hγW m, (hγ m h).1, hγ1 m h⟩
  -- a basis of `W / W_{≥N}`
  set Q0 := W ⧸ (geK N₀).comap W.subtype
  let ι := Module.Free.ChooseBasisIndex 𝕜 Q0
  let bas := Module.Free.chooseBasis 𝕜 Q0
  let glow : ι → W := fun i => (Submodule.Quotient.mk_surjective _ (bas i)).choose
  have hglow : ∀ i, Submodule.Quotient.mk (glow i) = bas i := fun i =>
    (Submodule.Quotient.mk_surjective _ (bas i)).choose_spec
  let v : ι ⊕ T → W ⧸ F := fun j => match j with
    | Sum.inl i => F.mkQ (glow i)
    | Sum.inr u => F.mkQ (g u)
  have hHT : ∀ u : T, Hi u := fun u => (Finset.mem_filter.1 u.2).2
  have hgeT : ∀ u : T, Ge N₀ (γ u) := fun u =>
    geK_mono (hγ u (hHT u)).1 (Finset.mem_Ico.1 (Finset.mem_filter.1 u.2).1).1
  have hli : LinearIndependent 𝕜 v := by
    rw [Fintype.linearIndependent_iff]
    intro μ hμ
    have hμ' : (∑ i, μ (Sum.inl i) • glow i + ∑ u : T, μ (Sum.inr u) • g u) ∈ F := by
      rw [← Submodule.Quotient.mk_eq_zero, ← hμ, Fintype.sum_sum_type, Submodule.Quotient.mk_add,
        mk_fsum, mk_fsum]
      simp only [Submodule.Quotient.mk_smul, v, Submodule.mkQ_apply]
    set x := ∑ i, μ (Sum.inl i) • glow i
    set y := ∑ u : T, μ (Sum.inr u) • g u
    have hy : (y : TV 𝕜) = ∑ u : T, μ (Sum.inr u) • γ u := by
      simp only [y, Submodule.coe_sum, Submodule.coe_smul, hgv]
    have hyge : Ge N₀ (y : TV 𝕜) := by
      rw [hy]; exact ge_fsum _ _ fun u _ => geK_smul _ (hgeT u)
    have hxy : Ge N ((x : TV 𝕜) + (y : TV 𝕜)) := hμ'
    have hx0 : x ∈ (geK N₀).comap W.subtype := by
      show Ge N₀ (x : TV 𝕜)
      have := fun p hp => (geK_mono hxy (by omega : N₀ ≤ N)) p hp
      intro p hp
      have h1 := this p hp
      rw [cf_add, hyge p hp, add_zero] at h1
      exact h1
    have hbas : ∑ i, μ (Sum.inl i) • bas i = 0 := by
      rw [← Submodule.Quotient.mk_eq_zero] at hx0
      rw [← hx0]
      simp only [x, mk_fsum, Submodule.Quotient.mk_smul, hglow]
    have hinl : ∀ i, μ (Sum.inl i) = 0 :=
      (Fintype.linearIndependent_iff.1 bas.linearIndependent) _ hbas
    have hx00 : x = 0 := by simp only [x, hinl, zero_smul, Finset.sum_const_zero]
    rw [hx00, Submodule.coe_zero, zero_add, hy] at hxy
    have hdiff : Ge N (∑ u : T, μ (Sum.inr u) • (γ u - cvec β' C u)) :=
      geK_mono (ge_fsum _ _ fun u _ => geK_smul _ (hγK u (hHT u))) (by omega)
    replace hxy : Ge N (∑ u : T, μ (Sum.inr u) • cvec β' C u) := by
      have := (geK N).sub_mem (show _ ∈ geK N from hxy) (show _ ∈ geK N from hdiff)
      rw [← Finset.sum_sub_distrib] at this
      simp only [smul_sub, sub_sub_cancel] at this
      exact this
    let cc : ℤ → 𝕜 := fun m => if h : m ∈ T then μ (Sum.inr ⟨m, h⟩) else 0
    have hsum : ∑ m ∈ Finset.Ico N₀ N, cc m • cvec β' C m = ∑ u : T, μ (Sum.inr u) • cvec β' C u := by
      rw [← Finset.sum_subset (Finset.filter_subset Hi (Finset.Ico N₀ N)) (fun m _ hm => by
        show (if h : m ∈ T then _ else _) • _ = _; rw [dif_neg (show m ∉ T from hm), zero_smul])]
      rw [← Finset.sum_coe_sort T]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [cc, dif_pos u.2]
    rw [← hsum] at hxy
    have hcc := coords_cvec_unique β' hC cc hxy
    rintro (i | u)
    · exact hinl i
    · have := hcc u (Finset.mem_filter.1 u.2).1
      simpa [cc, dif_pos u.2] using this
  have hsp : ⊤ ≤ Submodule.span 𝕜 (Set.range v) := by
    rintro y -
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective F y
    set r := bas.repr (Submodule.Quotient.mk x)
    set x0 : W := x - ∑ i, r i • glow i
    have hx0 : Ge N₀ (x0 : TV 𝕜) := by
      have : Submodule.Quotient.mk (p := (geK N₀).comap W.subtype) x0 = 0 := by
        simp only [x0, Submodule.Quotient.mk_sub, mk_fsum,
          Submodule.Quotient.mk_smul, hglow, r, bas.sum_repr, sub_self]
      exact (Submodule.Quotient.mk_eq_zero _).1 this
    obtain ⟨μ, hμW, hμge⟩ := peel_cvec W γ Hi (n := N₀) (N - N₀).toNat
      (fun m _ _ h => hpeel m h)
      (fun m hm hnm z hz hzm => hout m hm (fun h => hnm ⟨hm, h⟩) z hz hzm) x0.2 hx0
    rw [show N₀ + ((N - N₀).toNat : ℤ) = N by omega] at hμW hμge
    set z : W := x0 - ∑ b ∈ T, μ b • g b
    have hz : (z : TV 𝕜) = x0 - ∑ b ∈ T, μ b • γ b := by
      simp only [z, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, hgv]
    have hzF : z ∈ F := by show Ge N (z : TV 𝕜); rw [hz]; exact hμge
    have hxe : x = z + ∑ i, r i • glow i + ∑ b ∈ T, μ b • g b := by
      simp only [z, x0]; abel
    rw [hxe, Submodule.Quotient.mk_add, Submodule.Quotient.mk_add,
      (Submodule.Quotient.mk_eq_zero F).2 hzF, zero_add, mk_fsum, mk_fsum]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_) ?_
    · rw [Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    · rw [← Finset.sum_coe_sort T]
      refine Submodule.sum_mem _ fun b _ => ?_
      rw [Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr b, rfl⟩)
  let bU := Module.Basis.mk hli hsp
  haveI : Module.Free 𝕜 (W ⧸ F) := Module.Free.of_basis bU
  haveI : Module.Finite 𝕜 (W ⧸ F) := Module.Finite.of_basis bU
  let gf : ι ⊕ T → W := fun j => match j with
    | Sum.inl i => glow i
    | Sum.inr u => g u
  let s0 : (W ⧸ F) →ₗ[𝕜] W := bU.constr 𝕜 gf
  have hs0 : ∀ j, s0 (bU j) = gf j := fun j => bU.constr_basis 𝕜 gf j
  have hbU : ∀ j, bU j = v j := fun j => Module.Basis.mk_apply hli hsp j
  have hs : ∀ y, F.mkQ (s0 y) = y := by
    have : F.mkQ ∘ₗ s0 = LinearMap.id := bU.ext fun j => by
      rcases j with i | u <;> rw [LinearMap.comp_apply, hs0, LinearMap.id_apply, hbU]
    exact fun y => LinearMap.congr_fun this y
  have hsg : ∀ u ∈ T, s0 (F.mkQ (g u)) = g u := by
    intro u hu
    have : F.mkQ (g u) = bU (Sum.inr ⟨u, hu⟩) := by rw [hbU]
    rw [this, hs0]
  -- coordinates of `F / F₂`
  let κ : W →ₗ[𝕜] (B → 𝕜) := LinearMap.pi fun b : B => cfL b ∘ₗ rhoK β' M₀ C⁻¹ ∘ₗ W.subtype
  have hBge : ∀ b ∈ B, N ≤ b ∧ b < N + c ∧ Hi b := fun b hb => by
    rw [Finset.mem_filter, Finset.mem_Ico] at hb; exact ⟨hb.1.1, hb.1.2, hb.2⟩
  have hκ : ∀ μ : B → 𝕜, ∀ x ∈ F₂, κ (∑ i, μ i • g i + x) = μ := by
    intro μ x hx
    funext b
    have hx' : Ge (N + c) (x : TV 𝕜) := hx
    simp only [κ, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, map_add, map_sum, map_smul]
    have hb := hBge b b.2
    rw [show cfL (↑b : ℤ) (rhoK β' M₀ C⁻¹ (x : TV 𝕜)) = 0 from
      rhoK_ge_of_ge β' M₀ hlCi hx' b (by omega), add_zero]
    have hi : ∀ i : B, cfL (↑b : ℤ) (rhoK β' M₀ C⁻¹ ((g i : W) : TV 𝕜)) =
        if (i : ℤ) = b then 1 else 0 := by
      intro i
      have hi := hBge i i.2
      rw [hgv, show γ i = cvec β' C i + (γ i - cvec β' C i) by abel, map_add, map_add,
        rhoK_inv_cvec β' hC hregC hregCi (by omega)]
      rw [show cfL (↑b : ℤ) (rhoK β' M₀ C⁻¹ (γ i - cvec β' C i)) = 0 from
        rhoK_ge_of_ge β' M₀ hlCi (hγK i hi.2.2) b (by omega), add_zero]
      show cf (sgl (i : ℤ) (1 : 𝕜)) b = _
      rw [cf_sgl]
      by_cases h : (i : ℤ) = b
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (Ne.symm h), if_neg h]
    simp only [hi, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single b (fun i _ hib => if_neg (fun h => hib (Subtype.ext h)))
      (fun h => absurd (Finset.mem_univ b) h), if_pos rfl]
  have hspan : ∀ x ∈ F, ∃ μ : ℤ → 𝕜, x - ∑ b ∈ B, μ b • g b ∈ F₂ := by
    intro x hx
    have hx' : Ge N (x : TV 𝕜) := hx
    obtain ⟨μ, -, hμge⟩ := peel_cvec W γ Hi (n := N) c.toNat
      (fun m _ _ h => hpeel m h)
      (fun m hm hnm z hz hzm => hout m (by omega) (fun h => hnm ⟨by omega, h⟩) z hz hzm) x.2 hx'
    rw [show N + (c.toNat : ℤ) = N + c by rw [Int.toNat_of_nonneg (by rw [← hcK]; omega)]] at hμge
    refine ⟨μ, ?_⟩
    show Ge (N + c) (((x - ∑ b ∈ B, μ b • g b : W)) : TV 𝕜)
    simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul]
    exact hμge
  -- the matrix entries
  let pe : H1Skew.SX → ℤ → ℤ → 𝕜 := fun X u w => evK (ptK β' w) (H1Skew.cf X (u - w))
  have hAs : As ⊆ T := fun u hu => by
    simp only [As, T, Finset.mem_filter, Finset.mem_Ico] at hu ⊢
    exact ⟨⟨by omega, hu.1.2⟩, hu.2⟩
  have hTB : Disjoint T B := Finset.disjoint_left.2 fun u h1 h2 => by
    simp only [T, B, Finset.mem_filter, Finset.mem_Ico] at h1 h2; omega
  have hzero0 : ∀ X : H1Skew.SX, H1Skew.Low X (-K) → ∀ u ∈ T, u ∉ As → ∀ b ∈ B, pe X u b = 0 := by
    intro X hX u hu huA b hb
    simp only [T, As, Finset.mem_filter, Finset.mem_Ico, not_and] at hu huA
    have := hBge b hb
    have hu' : u < N - K := by by_contra h; exact huA ⟨by omega, hu.1.2⟩ hu.2
    simp only [pe]; rw [hX _ (by omega), evK_zero]
  have hexp : ∀ (L : Rt) (Op : W →ₗ[𝕜] W), (∀ x, (Op x : TV 𝕜) = actK β' L x) →
      H1Skew.ShiftsIn (e : ℤ) (C⁻¹ * ι0 L * C) → H1Skew.Low (ι0 L) (-K) →
      RegS β' (M₀ + K) (C⁻¹ * ι0 L * C) →
      ∀ w ∈ As ∪ B, Op (g w) - ∑ u ∈ T ∪ B, pe (C⁻¹ * ι0 L * C) u w • g u ∈ F₂ := by
    intro L Op hOp hLs hLl hLr w hw
    have hw' : N - K ≤ w ∧ w < N + c ∧ Hi w := by
      rcases Finset.mem_union.1 hw with h | h
      · simp only [As, Finset.mem_filter, Finset.mem_Ico] at h
        exact ⟨h.1.1, by omega, h.2⟩
      · have := hBge w h; exact ⟨by omega, this.2.1, this.2.2⟩
    show Ge (N + c) (((Op (g w) - ∑ u ∈ T ∪ B, pe (C⁻¹ * ι0 L * C) u w • g u : W)) : TV 𝕜)
    have hact := act_cvec β' hC L (s := -K) (M := M₀ + K) (by omega) hLl
      (by rw [show M₀ + K + -K = M₀ by ring]; exact hregC) hLr (n := w) (by omega) (N + c)
    have hco : (((Op (g w) - ∑ u ∈ T ∪ B, pe (C⁻¹ * ι0 L * C) u w • g u : W)) : TV 𝕜) =
        (actK β' L (cvec β' C w) - ∑ u ∈ T ∪ B, pe (C⁻¹ * ι0 L * C) u w • cvec β' C u) +
          actK β' L (γ w - cvec β' C w) -
          ∑ u ∈ T ∪ B, pe (C⁻¹ * ι0 L * C) u w • (γ u - cvec β' C u) := by
      simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, hOp, hgv, map_sub,
        smul_sub, Finset.sum_sub_distrib]
      abel
    rw [hco]
    have hHTB : ∀ u ∈ T ∪ B, Hi u := fun u hu => by
      rcases Finset.mem_union.1 hu with h | h
      · exact (Finset.mem_filter.1 h).2
      · exact (hBge u h).2.2
    have hTBu : T ∪ B = (Finset.Ico N₀ (N + c)).filter Hi := by
      ext u; simp only [T, B, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro (h | h) <;> exact ⟨⟨by omega, by omega⟩, h.2⟩
      · intro h
        by_cases hu : u < N
        · exact Or.inl ⟨⟨h.1.1, hu⟩, h.2⟩
        · exact Or.inr ⟨⟨by omega, h.1.2⟩, h.2⟩
    have hsumeq : ∑ u ∈ T ∪ B, pe (C⁻¹ * ι0 L * C) u w • cvec β' C u =
        ∑ j ∈ Finset.Ico (-K) (N + c - w),
          evK (ptK β' w) (H1Skew.cf (C⁻¹ * ι0 L * C) j) • cvec β' C (w + j) := by
      rw [hTBu, Finset.sum_filter]
      have h1 : ∀ u ∈ Finset.Ico N₀ (N + c),
          (if Hi u then pe (C⁻¹ * ι0 L * C) u w • cvec β' C u else 0) =
          pe (C⁻¹ * ι0 L * C) u w • cvec β' C u := by
        intro u hu
        split_ifs with h
        · rfl
        · have hnd := hcls u w hw'.2.2 (Finset.mem_Ico.1 hu).1 h
          simp only [pe]; rw [hLs _ hnd, evK_zero, zero_smul]
      rw [Finset.sum_congr rfl h1]
      have hlow : H1Skew.Low (C⁻¹ * ι0 L * C) (-K) := by
        simpa using (hlCi.mul hLl).mul hlC
      rw [← Finset.sum_subset (s₁ := Finset.Ico (w - K) (N + c))
        (fun u hu => by simp only [Finset.mem_Ico] at hu ⊢; omega)
        (fun u hu hu' => by
          simp only [Finset.mem_Ico, not_and, not_lt] at hu hu'
          have : u - w < -K := by
            by_contra h; exact absurd (hu' (by omega)) (by omega)
          simp only [pe]; rw [hlow _ this, evK_zero, zero_smul])]
      refine Finset.sum_nbij' (fun u => u - w) (fun j => w + j) ?_ ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_coe, Finset.mem_Ico] at hu ⊢; omega
      · intro j hj; simp only [Finset.mem_coe, Finset.mem_Ico] at hj ⊢; omega
      · intro u _; ring
      · intro j _; ring
      · intro u _; simp only [pe, add_sub_cancel]
    rw [hsumeq]
    refine (geK (N + c)).sub_mem ((geK (N + c)).add_mem hact ?_) ?_
    · have := ge_actK β' (hγK w hw'.2.2) hLl
      exact geK_mono this (by omega)
    · exact ge_fsum _ _ fun u hu => geK_smul _ (geK_mono (hγK u (hHTB u hu)) (by omega))
  have hPe := hexp Pt Pop (fun x => rfl) hPs hlP hregP
  have hQe := hexp Qt Qop (fun x => rfl) hQs hlQ hregQ
  have htr := abs_traceK Pop Qop hcomm F F₂
    (fun x hx => geK_mono hx (by omega))
    (fun x hx => by
      show Ge N (actK β' Pt (x : TV 𝕜))
      exact geK_mono (ge_actK β' (hx : Ge (N + c) (x : TV 𝕜)) hlP) (by omega))
    (fun x hx => by
      show Ge N (actK β' Qt (x : TV 𝕜))
      exact geK_mono (ge_actK β' (hx : Ge (N + c) (x : TV 𝕜)) hlQ) (by omega))
    T B As hTB hAs g
    (fun b hb => by
      show Ge N ((g b : W) : TV 𝕜)
      exact geK_mono (hγ b (hBge b hb).2.2).1 (hBge b hb).1)
    hspan s0 hs hsg κ hκ (pe P') (pe Q') (hzero0 P' hlP') (hzero0 Q' hlQ') hPe hQe
  rw [htr]
  -- regroup by classes
  let cls : ℤ → Prop := fun u => (u % (e : ℤ)).toNat ∈ I
  have hAs' : As = (Finset.Ico (N + (-(A : ℤ)) * e) (N + 0 * e)).filter cls := by
    ext u
    simp only [As, Hi, cls, Finset.mem_filter, Finset.mem_Ico]
    rw [show N + (-(A : ℤ)) * e = N - K by rw [hKAe]; ring, show N + 0 * (e : ℤ) = N by ring]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, h2⟩
  have hB' : B = (Finset.Ico (N + 0 * e) (N + ((A : ℤ) + 1) * e)).filter cls := by
    ext u
    simp only [B, Hi, cls, Finset.mem_filter, Finset.mem_Ico]
    rw [show N + 0 * (e : ℤ) = N by ring, ← hc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, h2⟩
  have hvan : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → ∀ a b : ℤ,
      ¬ (e : ℤ) ∣ (N + i + a * e) - (N + i' + b * e) := by
    intro i hi i' hi' hne a b hd
    have hi1 : (i : ℤ) < e := by have := Finset.mem_range.1 (hI hi); omega
    have hi2 : (i' : ℤ) < e := by have := Finset.mem_range.1 (hI hi'); omega
    have hd' : (e : ℤ) ∣ (i : ℤ) - i' := by
      have : (i : ℤ) - i' = (N + i + a * e) - (N + i' + b * e) - (a - b) * e := by ring
      rw [this]; exact dvd_sub hd (dvd_mul_left _ _)
    have := Int.eq_zero_of_abs_lt_dvd hd' (by rw [abs_lt]; constructor <;> omega)
    exact hne (by omega)
  rw [hAs', sum_classes he hI hNe]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [evK_bdryF (R := M₀ + K) hregP hregQ (by rw [← hKAe]; omega), hB']
  have hin1 : ∀ a : ℤ, ∑ b ∈ (Finset.Ico (N + 0 * e) (N + ((A : ℤ) + 1) * e)).filter cls,
      (pe P' (N + i + a * e) b * pe Q' b (N + i + a * e) -
        pe Q' (N + i + a * e) b * pe P' b (N + i + a * e)) =
      ∑ b ∈ Finset.Ico (0 : ℤ) (A + 1),
        (pe P' (N + i + a * e) (N + i + b * e) * pe Q' (N + i + b * e) (N + i + a * e) -
          pe Q' (N + i + a * e) (N + i + b * e) * pe P' (N + i + b * e) (N + i + a * e)) := by
    intro a
    rw [sum_classes he hI hNe, Finset.sum_eq_single i]
    · intro i' hi' hne
      refine Finset.sum_eq_zero fun b _ => ?_
      have h1 := hvan i hi i' hi' (Ne.symm hne) a b
      have h2 : ¬ (e : ℤ) ∣ (N + i' + b * e) - (N + i + a * e) := fun h =>
        h1 (by rw [← neg_sub]; exact (dvd_neg).2 h)
      simp only [pe]
      rw [hPs _ h1, hQs _ h2, hQs _ h1, hPs _ h2]; simp [evK_zero]
    · intro h; exact absurd hi h
  rw [Finset.sum_congr rfl fun a _ => hin1 a]
  refine Finset.sum_nbij' (fun a => (-a).toNat) (fun a : ℕ => -(a : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp only [Finset.mem_coe, Finset.mem_Ico, Finset.mem_Icc] at ha ⊢; omega
  · intro a ha; simp only [Finset.mem_coe, Finset.mem_Ico, Finset.mem_Icc] at ha ⊢; omega
  · intro a ha; simp only [Finset.mem_coe, Finset.mem_Ico] at ha; omega
  · intro a _; simp
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_Ico] at ha
    rw [show a = -(((-a).toNat : ℕ) : ℤ) by omega]
    set a' := (-a).toNat
    refine Finset.sum_nbij' (fun b => b.toNat) (fun b : ℕ => (b : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro b hb; simp only [Finset.mem_coe, Finset.mem_Ico, Finset.mem_range] at hb ⊢; omega
    · intro b hb; simp only [Finset.mem_coe, Finset.mem_Ico, Finset.mem_range] at hb ⊢; omega
    · intro b hb; simp only [Finset.mem_coe, Finset.mem_Ico] at hb; omega
    · intro b _; simp
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_Ico] at hb
      rw [show b = ((b.toNat : ℕ) : ℤ) by omega]
      set b' := b.toNat
      simp only [pe]
      rw [show N + (i : ℤ) + -(a' : ℤ) * e - (N + i + (b' : ℤ) * e) = -(((a' : ℤ) + b') * e) by ring,
        show N + (i : ℤ) + (b' : ℤ) * e - (N + i + -(a' : ℤ) * e) = ((a' : ℤ) + b') * e by ring,
        show N + (i : ℤ) + -(a' : ℤ) * e = N + i + -((a' : ℤ) * e) by ring]
      simp only [neg_neg, Int.toNat_natCast]

/-- `W / W_{≥N}` is finite when `W` has a common lower bound (`𝕜` Noetherian). -/
theorem finite_quot_geK [IsNoetherianRing 𝕜] (W : Submodule 𝕜 (TV 𝕜)) {i₀ : ℤ}
    (hW : ∀ u ∈ W, Ge i₀ u) (N : ℤ) : Module.Finite 𝕜 (W ⧸ (geK N).comap W.subtype) := by
  let φ : W →ₗ[𝕜] (Finset.Ico i₀ N → 𝕜) := LinearMap.pi fun j => cfL (j : ℤ) ∘ₗ W.subtype
  have hker : LinearMap.ker φ = (geK N).comap W.subtype := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, mem_geK]
    constructor
    · intro h p hp
      by_cases hp' : p < i₀
      · exact hW x x.2 p hp'
      · have := congrFun h ⟨p, Finset.mem_Ico.2 ⟨by omega, hp⟩⟩
        simpa [φ, cfL] using this
    · intro h
      funext j
      have := h j (Finset.mem_Ico.1 j.2).2
      simpa [φ, cfL] using this
  have hinj : Function.Injective (((geK N).comap W.subtype).liftQ φ hker.symm.le) := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot _ _ _ hker.le]
  exact Module.Finite.of_injective _ hinj

end DC1.Indicial
