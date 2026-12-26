import DC1.Sec5B.Surj

/-!
# Approximate eigenvectors inside `U` (second half of Lemma `lem:high`, finite precision)

Positions and truncations:
* `finrank_Uq_pos`: `dim U/U_{≥N} = #(Λ(U) ∩ [i, N))` for a lower bound `i`;
* `finrank_win`: the coefficients on `[M, K)` of `U_{≥M}` span a space of dimension
  `#(Λ(U) ∩ [M, K))`.

**Lagrange step** (`exists_approx`): let `X, Y` map `T_{≥m}` to `T_{≥m+h}`, be local, with `Y`
triangular with nonzero diagonal on `[M, ∞)`, preserve `U`, and let `#Λ(U) ∩ [M,K) =
#Λ(U) ∩ [M+h, K+h)`. If `γ_m` (`M ≤ m < K`) have lowest term `t^m` and solve `X γ_m = λ_m Y γ_m`
with distinct `λ_m`, then for every position `n ∈ [M,K)` of `U` some element of `U_{≥M}` agrees with
`γ_n` below `K`. (In the paper `ϑ = y⁻¹x` preserves `U_{≥M}`, and the Lagrange projectors of `ϑ` give
`C t^{β+n} ∈ U`; here only finite truncations are used, so no closedness of `U` is needed: `ȳ` is
bijective on the truncations by the dimension count.)
-/

noncomputable section

namespace DC1.Indicial

open DC1 Polynomial DC1.Sec5B

attribute [-instance] Indicial.instModuleK

set_option synthInstance.maxHeartbeats 400000

/-! ## Counting positions -/

theorem finrank_Uq_pos (U : Submodule ℂ (TV ℂ)) (i : ℤ) (hlo : ∀ u ∈ U, Ge i u) (N : ℤ)
    (hN : i ≤ N) [DecidablePred (PosT U)] :
    Module.finrank ℂ (Uq U N) = ((Finset.Ico i N).filter (PosT U)).card := by
  classical
  have h := Sec5B.finrank_Uq_add hlo i (N - i).toNat
  rw [show i + ((N - i).toNat : ℤ) = N by omega] at h
  rw [h]
  have h0 : Module.finrank ℂ (Uq U i) = 0 := by
    have : (geS i).comap U.subtype = ⊤ := by
      rw [eq_top_iff]; intro u _; exact hlo u u.2
    obtain ⟨hu⟩ := (Submodule.unique_quotient_iff_eq_top).2 this
    haveI : Subsingleton (Uq U i) := @Unique.instSubsingleton _ hu
    exact Module.finrank_zero_of_subsingleton
  rw [h0, zero_add]
  congr 1
  apply Finset.filter_congr_decidable

theorem posT_inf_iff (U : Submodule ℂ (TV ℂ)) {M n : ℤ} (hn : M ≤ n) :
    PosT (U ⊓ geS M) n ↔ PosT U n := by
  constructor
  · rintro ⟨v, hv, h1, h2⟩; exact ⟨v, (Submodule.mem_inf.1 hv).1, h1, h2⟩
  · rintro ⟨v, hv, h1, h2⟩
    exact ⟨v, Submodule.mem_inf.2 ⟨hv, fun k hk => h1 k (by omega)⟩, h1, h2⟩

/-- The truncation of `U_{≥M}` to `[M, K)`. -/
def truncS (U : Submodule ℂ (TV ℂ)) (M K : ℤ) : Submodule ℂ (Finset.Ico M K → ℂ) :=
  (U ⊓ geS M).map (win M K)

open Classical in
theorem finrank_win (U : Submodule ℂ (TV ℂ)) (M K : ℤ) (hMK : M ≤ K) :
    Module.finrank ℂ (truncS U M K) = ((Finset.Ico M K).filter (PosT U)).card := by
  classical
  set U' := U ⊓ geS M
  have hlo : ∀ u ∈ U', Ge M u := fun u hu => (Submodule.mem_inf.1 hu).2
  set φ := (win M K).comp U'.subtype
  have hr : truncS U M K = LinearMap.range φ := by
    rw [truncS, LinearMap.range_comp, Submodule.range_subtype]
  rw [hr, ← LinearEquiv.finrank_eq φ.quotKerEquivRange, win_ker U' M hlo K]
  rw [finrank_Uq_pos U' M hlo K hMK]
  congr 1
  apply Finset.filter_congr
  intro n hn
  exact posT_inf_iff U (Finset.mem_Ico.1 hn).1

/-! ## Lifting truncations -/

theorem cf_finsum {ι : Type*} (s : Finset ι) (F : ι → TV ℂ) (m : ℤ) :
    cf (∑ i ∈ s, F i) m = ∑ i ∈ s, cf (F i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, cf_add, ih]

/-- `c ↦ Σ_{m ∈ [M,K)} c_m t^m`. -/
def liftW (M K : ℤ) : (Finset.Ico M K → ℂ) →ₗ[ℂ] TV ℂ where
  toFun c := ∑ j : Finset.Ico M K, sgl (j : ℤ) (c j)
  map_add' c d := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    apply TV.ext; intro m; simp only [cf_add, cf_smul, cf_sgl, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp
  map_smul' a c := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    apply TV.ext; intro m; simp only [cf_add, cf_smul, cf_sgl, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp

theorem cf_liftW (M K : ℤ) (c : Finset.Ico M K → ℂ) (m : ℤ) :
    cf (liftW M K c) m = if h : m ∈ Finset.Ico M K then c ⟨m, h⟩ else 0 := by
  show cf (∑ j : Finset.Ico M K, sgl (j : ℤ) (c j)) m = _
  rw [cf_finsum]
  simp only [cf_sgl]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb; rw [if_neg]; intro h'; apply hb; ext; exact h'.symm
    · simp
  · apply Finset.sum_eq_zero; intro b _; rw [if_neg]; intro h'; apply h; rw [h']; exact b.2

theorem win_liftW (M K : ℤ) (c : Finset.Ico M K → ℂ) : win M K (liftW M K c) = c := by
  funext j; show cf (liftW M K c) j = c j; rw [cf_liftW, dif_pos j.2]

theorem ge_liftW (M K : ℤ) (c : Finset.Ico M K → ℂ) : Ge M (liftW M K c) := fun m hm => by
  rw [cf_liftW, dif_neg (by simp; omega)]

theorem liftW_win_agree (M K : ℤ) {u : TV ℂ} (hu : Ge M u) {n : ℤ} (hn : n < K) :
    cf (liftW M K (win M K u)) n = cf u n := by
  rw [cf_liftW]
  split_ifs with h
  · rfl
  · rw [hu n (by simp at h; omega)]

/-! ## Polynomials of an operator -/

theorem aeval_eigen {V : Type*} [AddCommGroup V] [Module ℂ V] (f : V →ₗ[ℂ] V) {v : V} {μ : ℂ}
    (h : f v = μ • v) (p : ℂ[X]) : aeval f p v = p.eval μ • v := by
  have hpow : ∀ n : ℕ, (f ^ n) v = μ ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, eval_add, add_smul]
  | monomial n a =>
    rw [aeval_monomial, Module.End.mul_apply, hpow, Module.algebraMap_end_apply, smul_smul,
      eval_monomial]

theorem aeval_mem {V : Type*} [AddCommGroup V] [Module ℂ V] (f : V →ₗ[ℂ] V) (S : Submodule ℂ V)
    (hS : ∀ v ∈ S, f v ∈ S) (p : ℂ[X]) {v : V} (hv : v ∈ S) : aeval f p v ∈ S := by
  have hpow : ∀ n : ℕ, ∀ v ∈ S, (f ^ n) v ∈ S := by
    intro n
    induction n with
    | zero => intro v hv; simpa using hv
    | succ n ih => intro v hv; rw [pow_succ', Module.End.mul_apply]; exact hS _ (ih v hv)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact S.add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    exact S.smul_mem _ (hpow n v hv)

/-! ## The Lagrange step -/

section lagrange

variable (Xo Yo : TV ℂ →ₗ[ℂ] TV ℂ) (h M K : ℤ)

/-- Triangular expansion in the `γ̄_m`. -/
theorem exists_expand (γ : ℤ → Finset.Ico M K → ℂ)
    (hγ0 : ∀ m (j : Finset.Ico M K), (j : ℤ) < m → γ m j = 0)
    (hγ1 : ∀ m (hm : m ∈ Finset.Ico M K), γ m ⟨m, hm⟩ = 1) :
    ∀ k : ℕ, ∀ j : ℤ, M ≤ j → K - j ≤ k → ∀ c : Finset.Ico M K → ℂ,
      (∀ i : Finset.Ico M K, (i : ℤ) < j → c i = 0) →
      ∃ a : ℤ → ℂ, c = ∑ m ∈ Finset.Ico j K, a m • γ m := by
  classical
  intro k
  induction k with
  | zero =>
    intro j _ hj c hc
    refine ⟨0, ?_⟩
    rw [Finset.Ico_eq_empty_of_le (a := j) (b := K) (by omega), Finset.sum_empty]
    funext i; exact hc i (by have := (Finset.mem_Ico.1 i.2).2; omega)
  | succ k ih =>
    intro j hMj hj c hc
    by_cases hjK : K ≤ j
    · refine ⟨0, ?_⟩
      rw [Finset.Ico_eq_empty_of_le (a := j) (b := K) (by omega), Finset.sum_empty]
      funext i; exact hc i (by have := (Finset.mem_Ico.1 i.2).2; omega)
    have hjI : j ∈ Finset.Ico M K := Finset.mem_Ico.2 ⟨hMj, by omega⟩
    set c' := c - c ⟨j, hjI⟩ • γ j
    obtain ⟨a, ha⟩ := ih (j + 1) (by omega) (by omega) c' (fun i hi => by
      simp only [c', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hij : (i : ℤ) = j
      · have : i = ⟨j, hjI⟩ := Subtype.ext hij
        subst this; rw [hγ1]; ring
      · rw [hc i (by omega), hγ0 j i (by omega)]; ring)
    refine ⟨Function.update a j (c ⟨j, hjI⟩), ?_⟩
    have hI : Finset.Ico j K = insert j (Finset.Ico (j + 1) K) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp), Function.update_self]
    rw [Finset.sum_congr rfl (fun m hm => by
      rw [Function.update_of_ne (by simp at hm; omega)]), ← ha]
    simp only [c']; abel

variable {Xo Yo h M K}

open Classical in
/-- **The Lagrange step.** -/
theorem exists_approx (hMK : M ≤ K)
    (hXge : ∀ u, Ge M u → Ge (M + h) (Xo u)) (hYge : ∀ u, Ge M u → Ge (M + h) (Yo u))
    (hXloc : ∀ u v, Ge M u → Ge M v → ∀ p, (∀ n, n + h ≤ p → cf u n = cf v n) →
      cf (Xo u) p = cf (Xo v) p)
    (hYloc : ∀ u v, Ge M u → Ge M v → ∀ p, (∀ n, n + h ≤ p → cf u n = cf v n) →
      cf (Yo u) p = cf (Yo v) p)
    (gY : ℤ → ℂ) (hYlead : ∀ m u, M ≤ m → Ge m u → cf (Yo u) (m + h) = gY m * cf u m)
    (hgY : ∀ m ≥ M, gY m ≠ 0)
    (U : Submodule ℂ (TV ℂ)) (hXU : ∀ u ∈ U, Xo u ∈ U) (hYU : ∀ u ∈ U, Yo u ∈ U)
    (hcount : ((Finset.Ico M K).filter (PosT U)).card =
      ((Finset.Ico (M + h) (K + h)).filter (PosT U)).card)
    (γ : ℤ → TV ℂ) (hγge : ∀ m, Ge m (γ m)) (hγ1 : ∀ m, cf (γ m) m = 1)
    (lam : ℤ → ℂ) (hγeq : ∀ m ∈ Finset.Ico M K, Xo (γ m) = lam m • Yo (γ m))
    (hlam : Set.InjOn lam (Finset.Ico M K))
    (n : ℤ) (hn : n ∈ Finset.Ico M K) (hpos : PosT U n) :
    ∃ g ∈ U, Ge M g ∧ ∀ m < K, cf g m = cf (γ n) m := by
  classical
  set W := win M K
  set W' := win (M + h) (K + h)
  set lf := liftW M K
  set Yb := W' ∘ₗ Yo ∘ₗ lf
  set Xb := W' ∘ₗ Xo ∘ₗ lf
  have hYb : ∀ u, Ge M u → W' (Yo u) = Yb (W u) := by
    intro u hu
    funext j
    show cf (Yo u) j = cf (Yo (lf (W u))) j
    refine hYloc u _ hu (ge_liftW M K _) j fun m hm => ?_
    rw [liftW_win_agree M K hu (by have := (Finset.mem_Ico.1 j.2).2; omega)]
  have hXb : ∀ u, Ge M u → W' (Xo u) = Xb (W u) := by
    intro u hu
    funext j
    show cf (Xo u) j = cf (Xo (lf (W u))) j
    refine hXloc u _ hu (ge_liftW M K _) j fun m hm => ?_
    rw [liftW_win_agree M K hu (by have := (Finset.mem_Ico.1 j.2).2; omega)]
  -- `Ȳ` is injective
  have hinj : Function.Injective Yb := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    by_contra hne
    have hex : ∃ i : Finset.Ico M K, c i ≠ 0 := by
      by_contra h'; push_neg at h'; exact hne (funext h')
    set S := (Finset.univ.filter fun i : Finset.Ico M K => c i ≠ 0)
    have hS : S.Nonempty := by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [S, hi]⟩
    obtain ⟨i0, hi0S, hmin⟩ := S.exists_min_image (fun i => (i : ℤ)) hS
    have hci0 : c i0 ≠ 0 := by simpa [S] using hi0S
    have hge : Ge (i0 : ℤ) (lf c) := by
      intro m hm
      rw [cf_liftW]
      split_ifs with hmI
      · by_contra h0
        have := hmin ⟨m, hmI⟩ (by simp [S, h0])
        simp at this; omega
      · rfl
    have hlead := hYlead i0 (lf c) (Finset.mem_Ico.1 i0.2).1 hge
    have hmem : (i0 : ℤ) + h ∈ Finset.Ico (M + h) (K + h) := by
      have := Finset.mem_Ico.1 i0.2; simp only [Finset.mem_Ico]; omega
    have h0 := congrFun hc ⟨_, hmem⟩
    have : cf (Yo (lf c)) ((i0 : ℤ) + h) = 0 := h0
    rw [hlead, cf_liftW, dif_pos i0.2] at this
    exact mul_ne_zero (hgY _ (Finset.mem_Ico.1 i0.2).1) hci0 this
  have hcard : Module.finrank ℂ (Finset.Ico M K → ℂ) =
      Module.finrank ℂ (Finset.Ico (M + h) (K + h) → ℂ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Int.card_Ico]
    congr 1; ring
  have hsurj : Function.Surjective Yb :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard).1 hinj
  set E := LinearEquiv.ofBijective Yb ⟨hinj, hsurj⟩
  set th := E.symm.toLinearMap ∘ₗ Xb
  set S := truncS U M K
  set S' := truncS U (M + h) (K + h)
  have hmemS : ∀ u ∈ U, Ge M u → W u ∈ S := fun u hu hge =>
    ⟨u, Submodule.mem_inf.2 ⟨hu, hge⟩, rfl⟩
  have hmemS' : ∀ u ∈ U, Ge (M + h) u → W' u ∈ S' := fun u hu hge =>
    ⟨u, Submodule.mem_inf.2 ⟨hu, hge⟩, rfl⟩
  have hYS : S.map (E : (Finset.Ico M K → ℂ) →ₗ[ℂ] _) = S' := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨c, ⟨u, hu, rfl⟩, rfl⟩
      have hu' := Submodule.mem_inf.1 hu
      show Yb (W u) ∈ S'
      rw [← hYb u hu'.2]
      exact hmemS' _ (hYU u hu'.1) (hYge u hu'.2)
    · rw [LinearEquiv.finrank_map_eq, finrank_win U M K hMK, finrank_win U _ _ (by omega), hcount]
  have hthS : ∀ c ∈ S, th c ∈ S := by
    rintro _ ⟨u, hu, rfl⟩
    have hu' := Submodule.mem_inf.1 hu
    have hx : Xb (W u) ∈ S' := by
      rw [← hXb u hu'.2]; exact hmemS' _ (hXU u hu'.1) (hXge u hu'.2)
    rw [← hYS] at hx
    obtain ⟨c, hc, hce⟩ := hx
    show E.symm (Xb (W u)) ∈ S
    rw [← hce]
    simpa using hc
  -- eigenvectors
  have heig : ∀ m ∈ Finset.Ico M K, th (W (γ m)) = lam m • W (γ m) := by
    intro m hm
    have hgm : Ge M (γ m) := fun k hk => hγge m k (by have := (Finset.mem_Ico.1 hm).1; omega)
    show E.symm (Xb (W (γ m))) = _
    rw [LinearEquiv.symm_apply_eq]
    show Xb (W (γ m)) = Yb (lam m • W (γ m))
    rw [← hXb _ hgm, hγeq m hm, map_smul, map_smul, hYb _ hgm]
  -- expand a vector of `U` with lowest position `n`
  obtain ⟨v, hvU, hvge, hvn⟩ := hpos
  have hvM : Ge M v := fun k hk => hvge k (by have := (Finset.mem_Ico.1 hn).1; omega)
  have hexp := exists_expand M K (fun m => W (γ m))
    (fun m j hj => hγge m j hj) (fun m hm => hγ1 m) (K - n).toNat n (Finset.mem_Ico.1 hn).1
    (by omega) (W v) (fun i hi => hvge i hi)
  obtain ⟨a, ha⟩ := hexp
  have han : a n = cf v n := by
    have := congrFun ha ⟨n, hn⟩
    show _ = (W v) ⟨n, hn⟩
    rw [this, Finset.sum_apply, Finset.sum_eq_single n]
    · simp only [Pi.smul_apply, smul_eq_mul]
      show a n = a n * cf (γ n) n
      rw [hγ1, mul_one]
    · intro m hm hmn
      simp only [Pi.smul_apply, smul_eq_mul]
      show a m * cf (γ m) n = 0
      rw [hγge m n (by simp at hm; omega), mul_zero]
    · intro h'; exact absurd (Finset.mem_Ico.2 ⟨le_rfl, (Finset.mem_Ico.1 hn).2⟩) h'
  set p : ℂ[X] := ∏ m ∈ Finset.Ioo n K, (X - C (lam m))
  have hpn : p.eval (lam n) ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro m hm
    simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
    intro heq
    have hmI : m ∈ Finset.Ico M K := by
      simp only [Finset.mem_Ioo] at hm; have := Finset.mem_Ico.1 hn
      simp only [Finset.mem_Ico]; omega
    have := hlam (Finset.mem_coe.2 hn) (Finset.mem_coe.2 hmI) heq
    simp at hm; omega
  have hpm : ∀ m ∈ Finset.Ioo n K, p.eval (lam m) = 0 := by
    intro m hm
    rw [eval_prod]
    exact Finset.prod_eq_zero hm (by simp)
  have hval : aeval th p (W v) = (a n * p.eval (lam n)) • W (γ n) := by
    rw [ha, map_sum, Finset.sum_eq_single n]
    · rw [map_smul, aeval_eigen th (heig n hn), smul_smul]
    · intro m hm hmn
      have hmI : m ∈ Finset.Ico M K := by
        have := Finset.mem_Ico.1 hn; simp only [Finset.mem_Ico] at hm ⊢; omega
      rw [map_smul, aeval_eigen th (heig m hmI), hpm m (by simp at hm ⊢; omega), zero_smul,
        smul_zero]
    · intro h'; exact absurd (Finset.mem_Ico.2 ⟨le_rfl, (Finset.mem_Ico.1 hn).2⟩) h'
  have hcoef : a n * p.eval (lam n) ≠ 0 := mul_ne_zero (by rw [han]; exact hvn) hpn
  have hmem : W (γ n) ∈ S := by
    have := S.smul_mem (a n * p.eval (lam n))⁻¹ (aeval_mem th S hthS p (hmemS v hvU hvM))
    rwa [hval, smul_smul, inv_mul_cancel₀ hcoef, one_smul] at this
  obtain ⟨g, hg, hgW⟩ := hmem
  have hg' := Submodule.mem_inf.1 hg
  refine ⟨g, hg'.1, hg'.2, fun m hm => ?_⟩
  by_cases hmM : m < M
  · rw [hg'.2 m hmM, hγge n m (by have := (Finset.mem_Ico.1 hn).1; omega)]
  · have := congrFun hgW ⟨m, Finset.mem_Ico.2 ⟨by omega, hm⟩⟩
    exact this

end lagrange

end DC1.Indicial
