import DC1.Indicial.HalfIntBridge
import DC1.ThmX.InfMap

/-!
# Steps 1 and 3 of Theorem X (`e3:thm:X`), at `t = 0`, for any `M ∈ ℂ(t)[∂]`

`M` has lowest shift `-w` at `0` with lowest polynomial `f` of degree `a`, `w = e·a`. The
objects are those of `DC1/HalfInt/Formal.lean` (`U1`, `kerT`, `positions`, `IsClassSet`) and the
engine of `DC1/Indicial/` (`act`, `cf_act_low`). The §5 inputs (`lem:high`, `lem:S`,
`lem:surj`) enter as hypotheses.

* `finrank_kerT_le` — `lem:fuchs`(1), log-free part, with no finiteness of the shifts: the
  solutions in `T_β` inject into `ℂ^R`, `R` the root positions `{n | f(β + n) = 0}`.
* `step1` — `dim ker = a·|I|` (`lem:surj`) and `≤ |R| ≤ a` force `|I| = 1`, `|R| = a` and all
  roots of `f` in `β + R`.
* `step3` — descent by `w` from a large position of each class `i + ej (mod w)` meets a root
  position (`lem:S`); `a` classes, `a` root positions: all root positions are `≡ i (mod e)`.
* `heta_of_steps` — hence (H`η`) for `f`.
-/

noncomputable section

namespace DC1.ThmX

open DC1 DC1.HalfInt Polynomial

/-! ## The log-free action on `T_β = t^β ℂ((t))` -/

/-- `M` acting on `t^β ℂ((t))` (positions relative to `β`). -/
def actT (β : ℂ) (M : Rt) (u : LS) : LS :=
  Indicial.toLS (Indicial.act (Indicial.scalN β) M (Indicial.ofLS u))

theorem Cl_actT (β : ℂ) (M : Rt) (u : LS) : Cl (actT β M u) = actM β M (Cl u) :=
  (Indicial.actM_Cl β M (Indicial.ofLS u)).symm

theorem mem_kerT_iff' (β : ℂ) (M : Rt) (u : LS) : u ∈ kerT β M ↔ actT β M u = 0 :=
  Indicial.mem_kerT_iff β M (Indicial.ofLS u) |>.trans
    ⟨fun h => by simp [actT, h]; rfl, fun h => by
      have := congrArg Indicial.ofLS h
      simp only [actT, Indicial.ofLS_toLS] at this
      rw [this]; rfl⟩

theorem actT_mem_U1 {β : ℂ} {M : Rt} {u : LS} (hu : u ∈ U1 β M) : actT β M u ∈ U1 β M := by
  obtain ⟨N, hN⟩ := hu
  refine ⟨N, fun k j m hm => ?_⟩
  rw [Cl_actT, ← Module.End.mul_apply, ← pow_succ]
  exact hN (k + 1) j m hm

/-- The lowest coefficient of `M u`. -/
theorem actT_low {M : Rt} {s : ℤ} (hlow : HasLowestShift M s) (β : ℂ) {u : LS} {n : ℤ}
    (hu : ∀ k < n, u.coeff k = 0) :
    (∀ k < n + s, (actT β M u).coeff k = 0) ∧
      (actT β M u).coeff (n + s) = (shiftPoly M s).eval (β + n) * u.coeff n := by
  have hge : Indicial.Ge n (Indicial.ofLS u) := fun k hk => hu k hk
  refine ⟨fun k hk => Indicial.ge_act _ (Indicial.HasLowestShift.lowerBd hlow) hge k hk, ?_⟩
  have := Indicial.cf_act_low (Indicial.scalN β) (Indicial.HasLowestShift.lowerBd hlow) hge
  exact this.trans (Indicial.lowC_scalN β M s n (u.coeff n))

theorem order_eq_of {v : LS} {n : ℤ} (hlow : ∀ k < n, v.coeff k = 0) (hn : v.coeff n ≠ 0) :
    v ≠ 0 ∧ v.order = n := by
  have hv : v ≠ 0 := by rintro rfl; exact hn rfl
  refine ⟨hv, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) ?_⟩
  by_contra h
  push Not at h
  exact (fun h => hv (HahnSeries.coeff_order_eq_zero.1 h)) (hlow _ h)

theorem coeff_lt_order {u : LS} {k : ℤ} (hk : k < u.order) : u.coeff k = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order hk

/-! ## `lem:fuchs`(1), log-free part -/

/-- The root positions `{n ∈ ℤ | f(β + n) = 0}`. -/
theorem addInt_injective (β : ℂ) : Function.Injective (fun n : ℤ => β + n) :=
  fun a b h => by simpa using h

def rootPos (f : ℂ[X]) (β : ℂ) : Finset ℤ :=
  f.roots.toFinset.preimage (fun n : ℤ => β + n) (Set.injOn_of_injective (addInt_injective β))

theorem mem_rootPos_iff' {f : ℂ[X]} {β : ℂ} {n : ℤ} : n ∈ rootPos f β ↔ β + n ∈ f.roots.toFinset :=
  Finset.mem_preimage

theorem mem_rootPos {f : ℂ[X]} (hf : f ≠ 0) {β : ℂ} {n : ℤ} :
    n ∈ rootPos f β ↔ f.eval (β + n) = 0 := by
  rw [rootPos, Finset.mem_preimage, Multiset.mem_toFinset, mem_roots hf, IsRoot]

theorem card_rootPos_le (f : ℂ[X]) (β : ℂ) : (rootPos f β).card ≤ f.roots.toFinset.card :=
  Finset.card_le_card_of_injOn (fun n : ℤ => β + n)
    (fun n hn => (mem_rootPos_iff').1 (Finset.mem_coe.1 hn)) (Set.injOn_of_injective (addInt_injective β))

theorem card_roots_toFinset_le (f : ℂ[X]) : f.roots.toFinset.card ≤ f.natDegree :=
  (Multiset.toFinset_card_le _).trans (card_roots' f)

theorem finrank_kerT_le {M : Rt} {s : ℤ} (hlow : HasLowestShift M s) (β : ℂ) :
    FiniteDimensional ℂ (kerT β M) ∧
      Module.finrank ℂ (kerT β M) ≤ (rootPos (shiftPoly M s) β).card := by
  set f := shiftPoly M s
  have hf : f ≠ 0 := hlow.1
  set R := rootPos f β
  let Λ : kerT β M →ₗ[ℂ] (R → ℂ) :=
    { toFun := fun u n => (u : LS).coeff n
      map_add' := fun u v => by ext n; simp
      map_smul' := fun c u => by ext n; simp }
  have hzero : ∀ u, Λ u = 0 → u = 0 := by
    intro u hu
    by_contra hu0
    have hu0' : (u : LS) ≠ 0 := fun h => hu0 (Subtype.ext h)
    set n := (u : LS).order
    have hcn : (u : LS).coeff n ≠ 0 := (fun h => hu0' (HahnSeries.coeff_order_eq_zero.1 h))
    have hk : actT β M u = 0 := (mem_kerT_iff' β M u).1 u.2
    have := (actT_low hlow β (u := (u : LS)) (n := n) (fun k hk => coeff_lt_order hk)).2
    rw [hk] at this
    have hroot : f.eval (β + n) = 0 := by
      rcases mul_eq_zero.1 this.symm with h | h
      · exact h
      · exact absurd h hcn
    have := congrFun hu ⟨n, (mem_rootPos hf).2 hroot⟩
    exact hcn this
  have hinj : Function.Injective Λ := fun u v huv =>
    sub_eq_zero.1 (hzero _ (by rw [map_sub, huv, sub_self]))
  haveI : FiniteDimensional ℂ (kerT β M) := Module.Finite.of_injective Λ hinj
  refine ⟨inferInstance, ?_⟩
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this

/-! ## Step 1 -/

theorem step1 {M : Rt} {w e a : ℕ} (hw : w = e * a) (he : 0 < e) (ha : 1 ≤ a)
    (hlow : HasLowestShift M (-(w : ℤ))) (hdeg : (shiftPoly M (-(w : ℤ))).natDegree = a)
    (β : ℂ) (I : Finset ℕ) (hne : I.Nonempty)
    (hsurj : e * Module.finrank ℂ (kerT β M) = w * I.card) :
    I.card = 1 ∧ (rootPos (shiftPoly M (-(w : ℤ))) β).card = a ∧
      ∀ z, (shiftPoly M (-(w : ℤ))).eval z = 0 →
        ∃ n ∈ rootPos (shiftPoly M (-(w : ℤ))) β, z = β + n := by
  set f := shiftPoly M (-(w : ℤ))
  have hf : f ≠ 0 := hlow.1
  have hdim : Module.finrank ℂ (kerT β M) = a * I.card := by
    rw [hw, mul_assoc] at hsurj
    exact Nat.eq_of_mul_eq_mul_left he hsurj
  have h1 : Module.finrank ℂ (kerT β M) ≤ (rootPos f β).card := (finrank_kerT_le hlow β).2
  have h2 := card_rootPos_le f β
  have h3 := card_roots_toFinset_le f
  have hI1 : 1 ≤ I.card := Finset.card_pos.2 hne
  have hle : a * I.card ≤ a := by rw [← hdim]; omega
  have hcard : I.card = 1 := by
    have : I.card ≤ 1 := by
      by_contra h; push Not at h
      have : a * 2 ≤ a * I.card := Nat.mul_le_mul_left a h
      omega
    omega
  refine ⟨hcard, by rw [hcard] at hdim; omega, fun z hz => ?_⟩
  have hsub : (rootPos f β).image (fun n : ℤ => β + n) ⊆ f.roots.toFinset := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    exact (mem_rootPos_iff').1 hn
  have heq : (rootPos f β).image (fun n : ℤ => β + n) = f.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)]
    rw [hcard] at hdim; omega
  have hz' : z ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hf]; exact hz
  rw [← heq] at hz'
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hz'
  exact ⟨n, hn, rfl⟩

/-! ## Step 3 -/

theorem descend {M : Rt} {w : ℕ} (hlow : HasLowestShift M (-(w : ℤ))) {β : ℂ} {n : ℤ}
    (hn : n ∈ positions (U1 β M)) (hf : (shiftPoly M (-(w : ℤ))).eval (β + n) ≠ 0) :
    n - w ∈ positions (U1 β M) := by
  obtain ⟨u, hu, hu0, rfl⟩ := hn
  have hlo := actT_low hlow β (u := u) (n := u.order) (fun k hk => coeff_lt_order hk)
  have hc : (actT β M u).coeff (u.order + -(w : ℤ)) ≠ 0 := by
    rw [hlo.2]; exact mul_ne_zero hf ((fun h => hu0 (HahnSeries.coeff_order_eq_zero.1 h)))
  obtain ⟨hv, hord⟩ := order_eq_of hlo.1 hc
  exact ⟨actT β M u, actT_mem_U1 hu, hv, by rw [hord]; ring⟩

theorem step3 {M : Rt} {w e a : ℕ} (hw : w = e * a) (he : 0 < e) (ha : 1 ≤ a)
    (hlow : HasLowestShift M (-(w : ℤ))) (β : ℂ) (i : ℕ)
    (hI : IsClassSet (U1 β M) e {i}) (hbd : ∃ N₀ : ℤ, ∀ n ∈ positions (U1 β M), N₀ ≤ n)
    (hR : (rootPos (shiftPoly M (-(w : ℤ))) β).card = a) :
    ∀ r ∈ rootPos (shiftPoly M (-(w : ℤ))) β, (e : ℤ) ∣ r - i := by
  classical
  set f := shiftPoly M (-(w : ℤ))
  have hf : f ≠ 0 := hlow.1
  set R := rootPos f β
  have hie : i < e := Finset.mem_range.1 (hI.1 (Finset.mem_singleton_self i))
  obtain ⟨N, hN⟩ := hI.2
  obtain ⟨N₀, hN₀⟩ := hbd
  have hw1 : (1 : ℤ) ≤ w := by rw [hw]; push_cast; nlinarith
  have hew : (e : ℤ) ∣ w := ⟨a, by rw [hw]; push_cast; ring⟩
  -- every class `c ≡ i (mod e)` modulo `w` contains a root position
  have class_root : ∀ c : ℤ, c % e = i → ∃ r ∈ R, (w : ℤ) ∣ c - r := by
    intro c hc
    obtain ⟨K, hK0, hKN⟩ : ∃ K : ℤ, 0 ≤ K ∧ N - c ≤ K :=
      ⟨((N - c).toNat : ℤ), by positivity, Int.self_le_toNat _⟩
    obtain ⟨n₀, hn₀def⟩ : ∃ n₀ : ℤ, n₀ = c + w * K := ⟨_, rfl⟩
    have hn₀N : N ≤ n₀ := by
      have : K ≤ (w : ℤ) * K := by nlinarith
      rw [hn₀def]; linarith
    have hn₀e : n₀ % e = i := by
      obtain ⟨q, hq⟩ := hew
      rw [show n₀ = c + e * (q * K) by rw [hn₀def, hq]; ring, Int.add_mul_emod_self_left, hc]
    have hn₀ : n₀ ∈ positions (U1 β M) := (hN n₀ hn₀N).2 (by rw [hn₀e]; simp)
    by_contra hno
    push Not at hno
    have hall : ∀ k : ℕ, n₀ - k * w ∈ positions (U1 β M) := by
      intro k
      induction k with
      | zero => simpa using hn₀
      | succ k ih =>
        have hfk : f.eval (β + (n₀ - k * w : ℤ)) ≠ 0 := by
          intro h0
          apply hno _ ((mem_rootPos hf).2 h0)
          exact ⟨k - K, by rw [hn₀def]; ring⟩
        have := descend hlow ih hfk
        rwa [show n₀ - (k : ℤ) * w - w = n₀ - ((k + 1 : ℕ) : ℤ) * w by push_cast; ring] at this
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n₀ - N₀ + 1 ≤ (k : ℤ) := ⟨(n₀ - N₀ + 1).toNat, Int.self_le_toNat _⟩
    have h1 := hN₀ _ (hall k)
    have : (k : ℤ) ≤ k * w := by nlinarith
    linarith
  -- the classes `i + e j`, `j < a`, give `a` distinct root positions
  choose g hgR hgw using fun j : Fin a => class_root ((i : ℤ) + e * j) (by
    rw [Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by omega) (by omega))
  let G : Fin a → R := fun j => ⟨g j, hgR j⟩
  have hGinj : Function.Injective G := by
    intro j j' h
    have h' : g j = g j' := congrArg Subtype.val h
    have hd : (w : ℤ) ∣ e * ((j : ℤ) - j') := by
      have := dvd_sub (hgw j) (hgw j')
      rw [h'] at this
      rw [show (e : ℤ) * ((j : ℤ) - j') = (i + e * j - g j') - (i + e * j' - g j') by ring]
      exact this
    rw [hw, Nat.cast_mul] at hd
    have hd' : (a : ℤ) ∣ (j : ℤ) - j' := (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast he.ne')) hd
    have hj := j.2; have hj' := j'.2
    apply Fin.ext
    obtain ⟨q, hq⟩ := hd'
    have : q = 0 := by
      by_contra hq0
      rcases lt_or_gt_of_ne hq0 with h | h <;> nlinarith
    rw [this, mul_zero, sub_eq_zero] at hq
    exact_mod_cast hq
  have hGsurj : Function.Surjective G :=
    ((Fintype.bijective_iff_injective_and_card G).2 ⟨hGinj, by simp [R, hR]⟩).2
  intro r hr
  obtain ⟨j, hj⟩ := hGsurj ⟨r, hr⟩
  have hjr : g j = r := congrArg Subtype.val hj
  have h1 := dvd_trans hew (hgw j)
  rw [hjr] at h1
  have : r - i = e * j - (i + e * j - r) := by ring
  rw [this]
  exact dvd_sub (dvd_mul_right _ _) h1

/-- (H`η`) from Steps 1 and 3. -/
theorem heta_of_steps {f : ℂ[X]} (hf : f ≠ 0) {β : ℂ} {R : Finset ℤ} {e i : ℕ}
    (hcov : ∀ z, f.eval z = 0 → ∃ n ∈ R, z = β + n) (hcong : ∀ r ∈ R, (e : ℤ) ∣ r - i) :
    Heta f e := by
  intro r₁ hr₁ r₂ hr₂ k hk
  obtain ⟨n₁, hn₁, rfl⟩ := hcov r₁ ((mem_roots hf).1 hr₁)
  obtain ⟨n₂, hn₂, rfl⟩ := hcov r₂ ((mem_roots hf).1 hr₂)
  have : ((n₁ - n₂ : ℤ) : ℂ) = (k : ℂ) := by push_cast; rw [← hk]; ring
  have hk' : n₁ - n₂ = k := by exact_mod_cast this
  rw [← hk', show n₁ - n₂ = (n₁ - i) - (n₂ - i) by ring]
  exact dvd_sub (hcong n₁ hn₁) (hcong n₂ hn₂)

end DC1.ThmX
