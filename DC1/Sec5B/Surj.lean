import DC1.Sec5B.U1

/-!
# Lemma `lem:surj` (`λ = 0`) for a non-lattice `U`

`W ⊂ T` with a common lower bound, stable under `p, q` with `[p, q] = 1`, where `p` lowers orders
by at most `w`, is injective on `T^{≥n+w}` and maps `W_{≥n+w}` onto `W_{≥n}` for `n ≥ M₁`
(upward solving *inside* `W`). Then `p W = W` and `dim ker(p|_W) = #(Λ(W) ∩ [N, N+w))` for
`N ≥ M₁`. (For `W = U_1(β)` upward solving stays in `W` because `W` is a bounded-orbit space; no
basis `C t^{β+n}` from Lemma `lem:high` is needed.) The proof follows `DC1/Indicial/Surj.lean`
(lattice case), with `W_{≥N}` in place of `T^{≥N}`.
-/

noncomputable section

namespace DC1.Sec5B

open DC1 DC1.HalfInt DC1.Indicial Polynomial

set_option synthInstance.maxHeartbeats 400000

attribute [-instance] Indicial.instModuleK

/-- `LS ≃ T` (`Indicial.TV ℂ`). -/
def eT : HalfInt.LS ≃ₗ[ℂ] TV ℂ where
  toFun := Indicial.ofLS
  invFun := Indicial.toLS
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Λ`-membership in `T`. -/
def PosT (W : Submodule ℂ (TV ℂ)) (n : ℤ) : Prop := ∃ v ∈ W, Ge n v ∧ Indicial.cf v n ≠ 0

section trunc

variable (W : Submodule ℂ (TV ℂ))

theorem finrank_Uq_succ' (n : ℤ) [FiniteDimensional ℂ (Uq W (n + 1))] [Decidable (PosT W n)] :
    Module.finrank ℂ (Uq W (n + 1)) = Module.finrank ℂ (Uq W n) + if PosT W n then 1 else 0 := by
  let S1 := (geS (n + 1)).comap W.subtype
  let S0 := (geS n).comap W.subtype
  have hle : S1 ≤ S0 := Submodule.comap_mono (geS_anti (by omega))
  let φ : Uq W (n + 1) →ₗ[ℂ] Uq W n := Submodule.factor hle
  have hφ : Function.Surjective φ := Submodule.factor_surjective hle
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ, finrank_top] at h1
  rw [← h1]
  congr 1
  have hmem : ∀ x ∈ LinearMap.ker φ, ∃ u : W, Ge n (u : TV ℂ) ∧ S1.mkQ u = x := by
    intro x hx
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective S1 x
    refine ⟨u, ?_, rfl⟩
    have : S0.mkQ u = 0 := hx
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  split_ifs with hn
  · obtain ⟨e, heW, hge, hen⟩ := hn
    let e' : W := ⟨e, heW⟩
    have hker : LinearMap.ker φ = Submodule.span ℂ {S1.mkQ e'} := by
      apply le_antisymm
      · intro x hx
        obtain ⟨u, hu0, rfl⟩ := hmem x hx
        rw [Submodule.mem_span_singleton]
        refine ⟨Indicial.cf (u : TV ℂ) n / Indicial.cf e n, ?_⟩
        rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        show (Indicial.cf (u : TV ℂ) n / Indicial.cf e n) • e - u ∈ geS (n + 1)
        intro k hk
        rw [Indicial.cf_sub, Indicial.cf_smul, smul_eq_mul]
        by_cases hkn : k = n
        · subst hkn; field_simp; ring
        · rw [hge k (by omega), hu0 k (by omega)]; simp
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        show S0.mkQ e' = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hge
    rw [hker, finrank_span_singleton]
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    intro h
    exact hen (h n (by omega))
  · have hker : LinearMap.ker φ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨u, hu0, rfl⟩ := hmem x hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      show Ge (n + 1) (u : TV ℂ)
      intro k hk
      by_cases hkn : k = n
      · subst hkn
        by_contra hc
        exact hn ⟨u, u.2, hu0, hc⟩
      · exact hu0 k (by omega)
    rw [hker, finrank_bot]

variable {W} {i : ℤ} (hlo : ∀ u ∈ W, Ge i u)
include hlo

open Classical in
theorem finrank_Uq_add (N : ℤ) (k : ℕ) :
    Module.finrank ℂ (Uq W (N + k)) =
      Module.finrank ℂ (Uq W N) + ((Finset.Ico N (N + k)).filter (PosT W)).card := by
  induction k with
  | zero =>
    have h0 : N + ((0 : ℕ) : ℤ) = N := by omega
    rw [h0]; simp
  | succ k ih =>
    haveI := Uq_finite W i hlo (N + k + 1)
    have h := finrank_Uq_succ' W (N + k)
    rw [show N + ((k + 1 : ℕ) : ℤ) = N + k + 1 by push_cast; ring, h, ih]
    rw [show N + (k : ℤ) + 1 = (N + k) + 1 by ring]
    have : Finset.Ico N (N + k + 1) = insert (N + k) (Finset.Ico N (N + k)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [this, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.card_insert_of_notMem (by simp)]; ring
    · ring

end trunc

section surj

variable (p q : Module.End ℂ (TV ℂ)) (hpq : p * q - q * p = 1) (w : ℕ) (M₁ : ℤ)
  (hdown : ∀ a u, Ge a u → Ge (a - w) (p u))
  (W : Submodule ℂ (TV ℂ)) (hpU : ∀ u ∈ W, p u ∈ W) (hqU : ∀ u ∈ W, q u ∈ W)
  (hup : ∀ n ≥ M₁, ∀ v ∈ W, Ge n v → ∃ u ∈ W, Ge (n + w) u ∧ p u = v)
  (hinj : ∀ n ≥ M₁, ∀ u, Ge (n + w) u → p u = 0 → u = 0)
  (i : ℤ) (hlo : ∀ u ∈ W, Ge i u)

include hup in
theorem geS_le_pU' (N : ℤ) (hN : M₁ ≤ N) (k : ℕ) : ∀ v ∈ W, Ge N v → v ∈ pU p W k := by
  induction k with
  | zero => intro v hv _; simpa [pU] using hv
  | succ k ih =>
    intro v hv hge
    obtain ⟨u, huW, hu, rfl⟩ := hup N hN v hv hge
    rw [pU_succ]
    exact ⟨u, ih u huW (fun n hn => hu n (by omega)), rfl⟩

include hpq hup hpU hqU hlo in
/-- `lem:surj` (surjectivity): `p W = W`. -/
theorem surj_gen : ∀ v ∈ W, ∃ u ∈ W, p u = v := by
  classical
  set N := M₁
  haveI := Uq_finite W i hlo N
  let S := (geS N).comap W.subtype
  let img : ℕ → Submodule ℂ (Uq W N) := fun k => ((pU p W k).comap W.subtype).map S.mkQ
  let r : ℕ → ℕ := fun k => Module.finrank ℂ (img k)
  have hex : ∃ n, ∃ k, r k = n := ⟨_, 0, rfl⟩
  obtain ⟨m, hm⟩ := Nat.find_spec hex
  have himg_mono : ∀ k, img (k + 1) ≤ img k := fun k =>
    Submodule.map_mono (Submodule.comap_mono (pU_anti p W hpU k))
  have hstab : img (m + 1) = img m := by
    apply Submodule.eq_of_le_of_finrank_le (himg_mono m)
    have := Nat.find_min' hex ⟨m + 1, rfl⟩
    show r m ≤ r (m + 1)
    rw [hm]; exact this
  have hrec : ∀ k, ∀ v (hv : v ∈ W), (⟨v, hv⟩ : W) ∈ (pU p W k).comap W.subtype ↔
      S.mkQ ⟨v, hv⟩ ∈ img k := by
    intro k v hv
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨x, hx, hxe⟩
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hxe
      have h2 : (v : TV ℂ) = x + -((x : TV ℂ) - v) := by abel
      show v ∈ pU p W k
      rw [h2]
      exact (pU p W k).add_mem hx ((pU p W k).neg_mem
        (geS_le_pU' p w M₁ W hup N le_rfl k _ (W.sub_mem x.2 hv) hxe))
  have heq : pU p W (m + 1) = pU p W m := by
    apply le_antisymm (pU_anti p W hpU m)
    intro v hv
    have hvW : v ∈ W := pU_le p W hpU m hv
    have h1 := (hrec m v hvW).mp hv
    rw [← hstab] at h1
    exact (hrec (m + 1) v hvW).mpr h1
  set Ui := pU p W m with hUi
  have hpi : pU p W (m + 1) = Ui.map p := pU_succ p W m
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
  let T := Ui.comap W.subtype
  have hST : S ≤ T := fun u hu => geS_le_pU' p w M₁ W hup N le_rfl m u u.2 hu
  haveI : FiniteDimensional ℂ (W ⧸ T) :=
    Module.Finite.of_surjective (Submodule.factor hST) (Submodule.factor_surjective hST)
  let pr : Module.End ℂ W := p.restrict hpU
  let qr : Module.End ℂ W := q.restrict hqU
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
  have hvT : (⟨v, hv⟩ : W) ∈ T := by
    rw [← Submodule.Quotient.mk_eq_zero]; exact Subsingleton.elim _ _
  have : v ∈ pU p W (m + 1) := heq ▸ hvT
  rw [hpi] at this
  obtain ⟨u, hu, rfl⟩ := this
  exact ⟨u, pU_le p W hpU m hu, rfl⟩

include hpq hdown hup hinj hpU hqU hlo in
open Classical in
/-- `lem:surj` (`λ = 0`): `dim ker(p|_W) = #(Λ(W) ∩ [N, N + w))` for `N ≥ M₁`. -/
theorem finrank_ker_gen (N : ℤ) (hN : M₁ ≤ N) :
    FiniteDimensional ℂ (LinearMap.ker (p.restrict hpU)) ∧
      Module.finrank ℂ (LinearMap.ker (p.restrict hpU)) =
        ((Finset.Ico N (N + w)).filter (PosT W)).card := by
  let S₁ := (geS (N + w)).comap W.subtype
  let S₀ := (geS N).comap W.subtype
  let pr : Module.End ℂ W := p.restrict hpU
  have hS : S₁ ≤ S₀.comap pr := by
    intro u hu
    have := hdown (N + w) u hu
    rw [add_sub_cancel_right] at this
    exact this
  let Φ : Uq W (N + w) →ₗ[ℂ] Uq W N := S₁.mapQ S₀ pr hS
  haveI := Uq_finite W i hlo (N + w)
  haveI := Uq_finite W i hlo N
  have hΦ : Function.Surjective Φ := by
    intro x
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective S₀ x
    obtain ⟨u, hu, rfl⟩ := surj_gen p q hpq w M₁ W hpU hqU hup i hlo v hv
    exact ⟨Submodule.Quotient.mk ⟨u, hu⟩, rfl⟩
  let KU := LinearMap.ker pr
  let ι : KU →ₗ[ℂ] W ⧸ S₁ := S₁.mkQ.comp KU.subtype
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
      obtain ⟨v, hvU, hv, hpv⟩ := hup N hN (p u) (hpU u huU) hx'
      refine ⟨⟨⟨u - v, W.sub_mem huU hvU⟩, ?_⟩, ?_⟩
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
    finrank_Uq_add hlo N w] at h1
  show Module.finrank ℂ KU = _
  omega

end surj

end DC1.Sec5B
