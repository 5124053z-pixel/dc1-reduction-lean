import DC1.Indicial.Kernel

/-!
# Lemma `lem:surj` for a lattice (`λ = 0`)

`U ⊂ T` a subspace with `T^{≥K} ⊂ U ⊂ T^{≥i}`, stable under `p, q` with `[p, q] = 1`, where `p`
lowers the order by `w` and is bijective `T^{≥n+w} → T^{≥n}` for `n ≥ M₁`. Then `p U = U` and
`dim ker(p|_U) = w`.

Surjectivity (Remark 3 in `PLAN.md`, replacing the dual-space argument of the paper): `pᵏ U`
decreases, contains `T^{≥N}`, so stabilises at `U∞` with `p U∞ = U∞`, `q U∞ ⊂ U∞`; `U/U∞` is a
finite-dimensional module with `[p, q] = 1`, hence `0` (trace).
-/

noncomputable section

namespace DC1.Indicial

open DC1 Polynomial

set_option synthInstance.maxHeartbeats 400000

/-- S1: there is no nonzero finite-dimensional module with `[p, q] = 1`. -/
theorem finrank_eq_zero_of_comm {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (p q : Module.End ℂ W) (h : p * q - q * p = 1) : Module.finrank ℂ W = 0 := by
  have := congrArg (LinearMap.trace ℂ W) h
  rw [map_sub, LinearMap.trace_mul_comm, sub_self, LinearMap.trace_one] at this
  exact_mod_cast this.symm

theorem comm_pow {R : Type*} [Ring R] (p q : R) (h : p * q - q * p = 1) (k : ℕ) :
    q * p ^ (k + 1) = p ^ (k + 1) * q - ((k : R) + 1) * p ^ k := by
  have hqp : q * p = p * q - 1 := by rw [← h]; abel
  induction k with
  | zero => simp [hqp]
  | succ k ih =>
    calc q * p ^ (k + 1 + 1) = (q * p ^ (k + 1)) * p := by rw [pow_succ, mul_assoc]
      _ = (p ^ (k + 1) * q - ((k : R) + 1) * p ^ k) * p := by rw [ih]
      _ = p ^ (k + 1) * (q * p) - ((k : R) + 1) * p ^ (k + 1) := by
        rw [sub_mul, mul_assoc, mul_assoc, ← pow_succ]
      _ = p ^ (k + 1 + 1) * q - (((k + 1 : ℕ) : R) + 1) * p ^ (k + 1) := by
        rw [hqp, mul_sub, ← mul_assoc, ← pow_succ]
        push_cast
        noncomm_ring

/-- `T^{≥a}` as a subspace. -/
def geS (a : ℤ) : Submodule ℂ (TV ℂ) where
  carrier := {u | Ge a u}
  zero_mem' := ge_zero a
  add_mem' := ge_add
  smul_mem' c _ hu := ge_smul c hu

theorem mem_geS {a : ℤ} {u : TV ℂ} : u ∈ geS a ↔ Ge a u := Iff.rfl

theorem geS_anti {a b : ℤ} (h : a ≤ b) : geS b ≤ geS a := fun _ hu n hn => hu n (by omega)

/-- The coefficients on `[i, n)`. -/
def win (i n : ℤ) : TV ℂ →ₗ[ℂ] (Finset.Ico i n → ℂ) where
  toFun u k := cf u k
  map_add' u v := by funext k; simp
  map_smul' c u := by funext k; simp

section lattice

variable (U : Submodule ℂ (TV ℂ)) (i : ℤ) (hlo : ∀ u ∈ U, Ge i u)

/-- `U / T^{≥n}`. -/
abbrev Uq (n : ℤ) := U ⧸ (geS n).comap U.subtype

include hlo in
theorem win_ker (n : ℤ) : LinearMap.ker ((win i n).comp U.subtype) = (geS n).comap U.subtype := by
  ext ⟨u, hu⟩
  simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    Submodule.mem_comap, mem_geS]
  constructor
  · intro h k hk
    by_cases hik : i ≤ k
    · have := congrFun h ⟨k, Finset.mem_Ico.mpr ⟨hik, hk⟩⟩
      exact this
    · exact hlo u hu k (by omega)
  · intro h
    funext ⟨k, hk⟩
    exact h k (Finset.mem_Ico.mp hk).2

include hlo in
theorem Uq_finite (n : ℤ) : FiniteDimensional ℂ (Uq U n) := by
  let f := ((geS n).comap U.subtype).liftQ ((win i n).comp U.subtype) (win_ker U i hlo n).ge
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, win_ker U i hlo n, Submodule.mkQ_map_self]
  exact Module.Finite.of_injective f hf

/-- `dim U/T^{≥n+1} = dim U/T^{≥n} + 1` once `T^{≥n} ⊂ U`. -/
theorem finrank_Uq_succ (n : ℤ) (hhi : ∀ u, Ge n u → u ∈ U) [FiniteDimensional ℂ (Uq U (n + 1))] :
    Module.finrank ℂ (Uq U (n + 1)) = Module.finrank ℂ (Uq U n) + 1 := by
  let S1 := (geS (n + 1)).comap U.subtype
  let S0 := (geS n).comap U.subtype
  have hle : S1 ≤ S0 := Submodule.comap_mono (geS_anti (by omega))
  let φ : Uq U (n + 1) →ₗ[ℂ] Uq U n := Submodule.factor hle
  have hφ : Function.Surjective φ := Submodule.factor_surjective hle
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ, finrank_top] at h1
  rw [← h1]
  congr 1
  -- the kernel is spanned by the class of `t^n`
  let e : U := ⟨sgl n 1, hhi _ (ge_sgl _ _)⟩
  have hker : LinearMap.ker φ = Submodule.span ℂ {S1.mkQ e} := by
    apply le_antisymm
    · intro x hx
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective S1 x
      have hu0 : (u : TV ℂ) ∈ geS n := by
        have : S0.mkQ u = 0 := hx
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
      rw [Submodule.mem_span_singleton]
      refine ⟨cf (u : TV ℂ) n, ?_⟩
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.eq]
      show (cf (u : TV ℂ) n • sgl n 1 : TV ℂ) - u ∈ geS (n + 1)
      intro k hk
      rw [cf_sub, cf_smul, cf_sgl]
      by_cases hkn : k = n
      · subst hkn; simp
      · rw [if_neg hkn, hu0 k (by omega)]; simp
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      show φ (S1.mkQ e) = 0
      show S0.mkQ e = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ge_sgl _ _
  rw [hker, finrank_span_singleton]
  rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
  intro h
  have := h n (by omega)
  simp [e, cf_sgl] at this

end lattice

section surj

variable (p q : Module.End ℂ (TV ℂ)) (hpq : p * q - q * p = 1) (w : ℕ) (M₁ : ℤ)
  (hdown : ∀ a u, Ge a u → Ge (a - w) (p u))
  (hup : ∀ n ≥ M₁, ∀ v, Ge n v → ∃ u, Ge (n + w) u ∧ p u = v)
  (hinj : ∀ n ≥ M₁, ∀ u, Ge (n + w) u → p u = 0 → u = 0)
  (U : Submodule ℂ (TV ℂ)) (hpU : ∀ u ∈ U, p u ∈ U) (hqU : ∀ u ∈ U, q u ∈ U)
  (i K : ℤ) (hlo : ∀ u ∈ U, Ge i u) (hhi : ∀ u, Ge K u → u ∈ U)

/-- `pᵏ U`. -/
def pU (k : ℕ) : Submodule ℂ (TV ℂ) := U.map (p ^ k)

theorem pU_succ (k : ℕ) : pU p U (k + 1) = (pU p U k).map p := by
  rw [pU, pU, ← Submodule.map_comp, pow_succ', Module.End.mul_eq_comp]

include hpU in
theorem pU_anti (k : ℕ) : pU p U (k + 1) ≤ pU p U k := by
  induction k with
  | zero =>
    rw [pU_succ]; rintro _ ⟨u, hu, rfl⟩
    simpa [pU] using hpU u (by simpa [pU] using hu)
  | succ k ih =>
    calc pU p U (k + 1 + 1) = (pU p U (k + 1)).map p := pU_succ p U (k + 1)
      _ ≤ (pU p U k).map p := Submodule.map_mono ih
      _ = pU p U (k + 1) := (pU_succ p U k).symm

include hpU in
theorem pU_le (k : ℕ) : pU p U k ≤ U := by
  induction k with
  | zero => intro v hv; simpa [pU] using hv
  | succ k ih => exact (pU_anti p U hpU k).trans ih

include hup hhi in
theorem geS_le_pU (N : ℤ) (hN : M₁ ≤ N) (hK : K ≤ N) (k : ℕ) : geS N ≤ pU p U k := by
  induction k with
  | zero => intro v hv; simpa [pU] using hhi v (fun n hn => hv n (by omega))
  | succ k ih =>
    intro v hv
    obtain ⟨u, hu, rfl⟩ := hup N hN v hv
    rw [pU_succ]
    exact ⟨u, ih (fun n hn => hu n (by omega)), rfl⟩

include hpq hdown hup hpU hqU hlo hhi in
/-- Lemma `lem:surj` (surjectivity): `p U = U`. -/
theorem surj_lattice : ∀ v ∈ U, ∃ u ∈ U, p u = v := by
  classical
  set N := max M₁ K
  have hN : M₁ ≤ N := le_max_left _ _
  have hK : K ≤ N := le_max_right _ _
  -- the images of `pᵏ U` in `U / T^{≥N}`, a decreasing chain of finite-dimensional spaces
  haveI := Uq_finite U i hlo N
  let S := (geS N).comap U.subtype
  let img : ℕ → Submodule ℂ (Uq U N) := fun k => ((pU p U k).comap U.subtype).map S.mkQ
  let r : ℕ → ℕ := fun k => Module.finrank ℂ (img k)
  have hex : ∃ n, ∃ k, r k = n := ⟨_, 0, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨m, hm⟩ := Nat.find_spec hex
  have himg_mono : ∀ k, img (k + 1) ≤ img k := fun k =>
    Submodule.map_mono (Submodule.comap_mono (pU_anti p U hpU k))
  have hstab : img (m + 1) = img m := by
    apply Submodule.eq_of_le_of_finrank_le (himg_mono m)
    have := Nat.find_min' hex ⟨m + 1, rfl⟩
    show r m ≤ r (m + 1)
    rw [hm]; exact this
  -- recover `pᵐ⁺¹ U = pᵐ U` from the images (both contain `T^{≥N}`)
  have hrec : ∀ k, ∀ v (hv : v ∈ U), (⟨v, hv⟩ : U) ∈ (pU p U k).comap U.subtype ↔
      S.mkQ ⟨v, hv⟩ ∈ img k := by
    intro k v hv
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨x, hx, hxe⟩
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hxe
      have h2 : (v : TV ℂ) = x + -((x : TV ℂ) - v) := by abel
      show v ∈ pU p U k
      rw [h2]
      exact (pU p U k).add_mem hx ((pU p U k).neg_mem (geS_le_pU p w M₁ hup U K hhi N hN hK k hxe))
  have heq : pU p U (m + 1) = pU p U m := by
    apply le_antisymm (pU_anti p U hpU m)
    intro v hv
    have hvU : v ∈ U := pU_le p U hpU m hv
    have h1 := (hrec m v hvU).mp hv
    rw [← hstab] at h1
    exact (hrec (m + 1) v hvU).mpr h1
  set Ui := pU p U m with hUi
  have hpi : pU p U (m + 1) = Ui.map p := pU_succ p U m
  have hqi : ∀ u ∈ Ui, q u ∈ Ui := by
    intro u hu
    rw [← heq] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    have hc := congrArg (fun F : Module.End ℂ (TV ℂ) => F v) (comm_pow p q hpq m)
    simp only [Module.End.mul_apply, LinearMap.sub_apply] at hc
    rw [hc]
    refine Ui.sub_mem ?_ ?_
    · rw [← heq]; exact ⟨q v, hqU v hv, rfl⟩
    · have h1 : ((m : Module.End ℂ (TV ℂ)) + 1) = ((m + 1 : ℕ) : Module.End ℂ (TV ℂ)) := by
        push_cast; rfl
      rw [h1, Module.End.natCast_apply]
      exact Ui.nsmul_mem ⟨v, hv, rfl⟩ _
  -- the quotient `U / U∞`
  let T := Ui.comap U.subtype
  have hST : S ≤ T := Submodule.comap_mono (geS_le_pU p w M₁ hup U K hhi N hN hK m)
  haveI : FiniteDimensional ℂ (U ⧸ T) :=
    Module.Finite.of_surjective (Submodule.factor hST) (Submodule.factor_surjective hST)
  let pr : Module.End ℂ U := p.restrict hpU
  let qr : Module.End ℂ U := q.restrict hqU
  have hpT : T ≤ T.comap pr := by
    intro u hu
    show p u ∈ Ui
    rw [← heq, hpi]; exact ⟨u, hu, rfl⟩
  have hqT : T ≤ T.comap qr := fun u hu => hqi u hu
  let pb := T.mapQ T pr hpT
  let qb := T.mapQ T qr hqT
  have hb : pb * qb - qb * pb = 1 := by
    apply Submodule.linearMap_qext
    ext u
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.one_apply, pb, qb, Submodule.mapQ_apply]
    rw [← Submodule.Quotient.mk_sub]
    congr 1
    apply Subtype.ext
    have := congrArg (fun F : Module.End ℂ (TV ℂ) => F u) hpq
    simpa [pr, qr] using this
  have h0 := finrank_eq_zero_of_comm pb qb hb
  rw [Module.finrank_zero_iff] at h0
  intro v hv
  have hvT : (⟨v, hv⟩ : U) ∈ T := by
    rw [← Submodule.Quotient.mk_eq_zero]; exact Subsingleton.elim _ _
  have : v ∈ pU p U (m + 1) := heq ▸ hvT
  rw [hpi] at this
  obtain ⟨u, hu, rfl⟩ := this
  exact ⟨u, pU_le p U hpU m hu, rfl⟩

include hlo hhi in
theorem finrank_Uq_add (N : ℤ) (hK : K ≤ N) (k : ℕ) :
    Module.finrank ℂ (Uq U (N + k)) = Module.finrank ℂ (Uq U N) + k := by
  induction k with
  | zero =>
    have h0 : N + ((0 : ℕ) : ℤ) = N := by simp
    rw [h0, add_zero]
  | succ k ih =>
    haveI := Uq_finite U i hlo (N + k + 1)
    have h := finrank_Uq_succ U (N + k) (fun u hu => hhi u (fun n hn => hu n (by omega)))
    rw [show N + ((k + 1 : ℕ) : ℤ) = N + k + 1 by push_cast; ring, h, ih]
    ring

include hpq hdown hup hinj hpU hqU hlo hhi in
/-- Lemma `lem:surj` (`λ = 0`): `dim ker(p|_U) = w`. -/
theorem finrank_ker_lattice :
    FiniteDimensional ℂ (LinearMap.ker (p.restrict hpU)) ∧
      Module.finrank ℂ (LinearMap.ker (p.restrict hpU)) = w := by
  classical
  set N := max M₁ K
  have hN : M₁ ≤ N := le_max_left _ _
  have hK : K ≤ N := le_max_right _ _
  let S₁ := (geS (N + w)).comap U.subtype
  let S₀ := (geS N).comap U.subtype
  let pr : Module.End ℂ U := p.restrict hpU
  have hS : S₁ ≤ S₀.comap pr := by
    intro u hu
    have := hdown (N + w) u hu
    rw [add_sub_cancel_right] at this
    exact this
  let Φ : Uq U (N + w) →ₗ[ℂ] Uq U N := S₁.mapQ S₀ pr hS
  haveI := Uq_finite U i hlo (N + w)
  haveI := Uq_finite U i hlo N
  have hΦ : Function.Surjective Φ := by
    intro x
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective S₀ x
    obtain ⟨u, hu, rfl⟩ := surj_lattice p q hpq w M₁ hdown hup U hpU hqU i K hlo hhi v hv
    exact ⟨Submodule.Quotient.mk ⟨u, hu⟩, rfl⟩
  let KU := LinearMap.ker pr
  let ι : KU →ₗ[ℂ] U ⧸ S₁ := S₁.mkQ.comp KU.subtype
  have hι : Function.Injective ι := by
    rintro ⟨⟨u, huU⟩, hk⟩ ⟨⟨v, hvU⟩, hk'⟩ huv
    have h1 : S₁.mkQ ⟨u, huU⟩ = S₁.mkQ ⟨v, hvU⟩ := huv
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at h1
    have hu' : Ge (N + w) (u - v) := h1
    have hpu : p u = 0 := congrArg Subtype.val (show pr ⟨u, huU⟩ = 0 from hk)
    have hpv : p v = 0 := congrArg Subtype.val (show pr ⟨v, hvU⟩ = 0 from hk')
    have := hinj N hN (u - v) hu' (by rw [map_sub, hpu, hpv, sub_zero])
    have huv' : u = v := sub_eq_zero.mp this
    subst huv'
    rfl
  have hrange : LinearMap.range ι = LinearMap.ker Φ := by
    apply le_antisymm
    · rintro _ ⟨⟨u, hk⟩, rfl⟩
      show S₀.mkQ (pr u) = 0
      rw [show pr u = 0 from hk, map_zero]
    · intro x hx
      obtain ⟨⟨u, huU⟩, rfl⟩ := Submodule.Quotient.mk_surjective S₁ x
      have hx' : Ge N (p u) := by
        have : S₀.mkQ (pr ⟨u, huU⟩) = 0 := hx
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
      obtain ⟨v, hv, hpv⟩ := hup N hN (p u) hx'
      have hvU : v ∈ U := hhi v (fun n hn => hv n (by omega))
      refine ⟨⟨⟨u - v, U.sub_mem huU hvU⟩, ?_⟩, ?_⟩
      · show pr _ = 0
        apply Subtype.ext
        show p (u - v) = 0
        rw [map_sub, hpv, sub_self]
      · show S₁.mkQ _ = S₁.mkQ _
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        show (u - v) - u ∈ geS (N + w)
        rw [sub_sub_cancel_left]
        exact (geS (N + w)).neg_mem hv
  have hfinK : FiniteDimensional ℂ KU := Module.Finite.of_injective ι hι
  refine ⟨hfinK, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hΦ, finrank_top, ← hrange, LinearMap.finrank_range_of_inj hι,
    finrank_Uq_add U i K hlo hhi N hK w] at h1
  show Module.finrank ℂ KU = w
  omega

end surj

/-! ## The operator case -/

/-- Lemma `lem:surj` (`λ = 0`) for `P, Q ∈ ℂ(t)[∂]` with `[P, Q] = 1`, `P` of lowest shift `-w`
whose lowest coefficients `c_n` are bijective for `n ≥ M₀`, and a lattice `U` stable under `P, Q`:
`P U = U` and `dim ker(P|_U) = w`. -/
theorem lem_surj_lattice (N : Module.End ℂ ℂ) (P Q : Rt) (hPQ : P * Q - Q * P = 1) (w : ℕ)
    (hlow : HasLowestShift P (-(w : ℤ))) (M₀ : ℤ)
    (hbij : ∀ n ≥ M₀, Function.Bijective (lowC N P (-(w : ℤ)) n))
    (U : Submodule ℂ (TV ℂ)) (hpU : ∀ u ∈ U, act N P u ∈ U) (hqU : ∀ u ∈ U, act N Q u ∈ U)
    (i K : ℤ) (hlo : ∀ u ∈ U, Ge i u) (hhi : ∀ u, Ge K u → u ∈ U) :
    (∀ v ∈ U, ∃ u ∈ U, act N P u = v) ∧
      FiniteDimensional ℂ (LinearMap.ker ((act N P).restrict hpU)) ∧
      Module.finrank ℂ (LinearMap.ker ((act N P).restrict hpU)) = w := by
  have hpq : act N P * act N Q - act N Q * act N P = 1 := by
    rw [← map_mul, ← map_mul, ← map_sub, hPQ, map_one]
  have hdown : ∀ a u, Ge a u → Ge (a - w) (act N P u) := fun a u hu => by
    have := ge_act N (HasLowestShift.lowerBd hlow) hu
    rwa [← sub_eq_add_neg] at this
  have hup : ∀ n ≥ M₀, ∀ v, Ge n v → ∃ u, Ge (n + w) u ∧ act N P u = v := by
    intro n hn v hv
    exact upward N hlow (n + w) (fun m hm => (hbij m (by omega)).2) v
      (by rwa [show n + (w : ℤ) + -(w : ℤ) = n by ring])
  have hinj : ∀ n ≥ M₀, ∀ u, Ge (n + w) u → act N P u = 0 → u = 0 := by
    intro n hn u hu hpu
    have h := Kge_eq_bot N hlow (n + w) (fun m hm => (hbij m (by omega)).1)
    have : u ∈ Kge N P (n + w) := ⟨hpu, hu⟩
    rw [h] at this
    exact this
  exact ⟨surj_lattice _ _ hpq w M₀ hdown hup U hpU hqU i K hlo hhi,
    finrank_ker_lattice _ _ hpq w M₀ hdown hup hinj U hpU hqU i K hlo hhi⟩

end DC1.Indicial
