import DC1.Indicial.Upward

/-!
# The kernel of `L` filtered by positions (for Lemma `lem:fuchs`)

`K = ker L`, `K^{≥n} = K ∩ T^{≥n}`. If the lowest coefficients `c_m` are surjective above `n`,
then `K^{≥n} / K^{≥n+1} ≅ ker c_n` (lowest coefficient). Summing over positions gives
`rank K = Σ_n rank (ker c_n)`.
-/

noncomputable section

namespace DC1.Indicial

open DC1 Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `K^{≥n}`. -/
def Kge (N : Module.End ℂ V) (L : Rt) (n : ℤ) : Submodule ℂ (TV V) where
  carrier := {u | act N L u = 0 ∧ Ge n u}
  zero_mem' := ⟨map_zero _, ge_zero n⟩
  add_mem' := fun hu hv => ⟨by rw [map_add, hu.1, hv.1, add_zero], ge_add hu.2 hv.2⟩
  smul_mem' := fun c u hu => ⟨by rw [map_smul, hu.1]; exact TV.ext fun m => by simp, ge_smul c hu.2⟩

variable (N : Module.End ℂ V) {L : Rt} {s : ℤ} (hL : HasLowestShift L s)
include hL

theorem lowC_cf_eq_zero {n : ℤ} {u : TV V} (hu : u ∈ Kge N L n) : lowC N L s n (cf u n) = 0 := by
  have := cf_act_low N (HasLowestShift.lowerBd hL) hu.2
  rw [hu.1] at this
  exact this.symm

/-- The lowest-coefficient map `K^{≥n} → ker c_n`. -/
def lowMap (n : ℤ) : Kge N L n →ₗ[ℂ] LinearMap.ker (lowC N L s n) where
  toFun u := ⟨cf u.1 n, lowC_cf_eq_zero N hL u.2⟩
  map_add' u v := by ext; simp
  map_smul' c u := by ext; simp

theorem lowMap_ker (n : ℤ) (u : Kge N L n) : lowMap N hL n u = 0 ↔ u.1 ∈ Kge N L (n + 1) := by
  constructor
  · intro h
    have h' : cf u.1 n = 0 := congrArg Subtype.val h
    refine ⟨u.2.1, fun m hm => ?_⟩
    rcases lt_or_eq_of_le (show m ≤ n by omega) with h1 | h1
    · exact u.2.2 m h1
    · rw [h1]; exact h'
  · intro h
    apply Subtype.ext
    exact h.2 n (by omega)

theorem lowMap_surj (n : ℤ) (hsurj : ∀ m ≥ n + 1, Function.Surjective (lowC N L s m)) :
    Function.Surjective (lowMap N hL n) := by
  rintro ⟨γ, hγ⟩
  have hγ' : lowC N L s n γ = 0 := hγ
  let v := sgl n γ
  have hv : Ge (n + 1 + s) (act N L v) := by
    intro p hp
    rcases lt_or_eq_of_le (show p ≤ n + s by omega) with h1 | h1
    · exact ge_act N (HasLowestShift.lowerBd hL) (ge_sgl n γ) p h1
    · rw [h1, cf_act_low N (HasLowestShift.lowerBd hL) (ge_sgl n γ), cf_sgl, if_pos rfl]
      exact hγ'
  obtain ⟨x, hx, hLx⟩ := upward N hL (n + 1) hsurj (-act N L v) (fun p hp => by
    rw [cf_neg, hv p hp, neg_zero])
  refine ⟨⟨v + x, ?_, ?_⟩, ?_⟩
  · rw [map_add, hLx, add_neg_cancel]
  · exact ge_add (ge_sgl n γ) (ge_mono (by omega) hx)
  · apply Subtype.ext
    show cf (v + x) n = γ
    rw [cf_add, cf_sgl, if_pos rfl, hx n (by omega), add_zero]

theorem Kge_eq_bot (M : ℤ) (hinj : ∀ m ≥ M, Function.Injective (lowC N L s m)) :
    Kge N L M = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  by_contra h0
  obtain ⟨n₀, hn₀, hne⟩ := exists_low u h0
  have hM : M ≤ n₀ := by
    by_contra h; exact hne (hu.2 n₀ (by omega))
  have hu' : u ∈ Kge N L n₀ := ⟨hu.1, hn₀⟩
  exact hne (hinj n₀ hM (by rw [lowC_cf_eq_zero N hL hu', map_zero]))

theorem Kge_eq_ker (i : ℤ) (hinj : ∀ m < i, Function.Injective (lowC N L s m)) (u : TV V)
    (hu : act N L u = 0) : u ∈ Kge N L i := by
  refine ⟨hu, ?_⟩
  by_contra h
  have h0 : u ≠ 0 := fun h' => h (h' ▸ ge_zero i)
  obtain ⟨n₀, hn₀, hne⟩ := exists_low u h0
  have hi : n₀ < i := by
    by_contra h'
    exact h (ge_mono (by omega) hn₀)
  exact hne (hinj n₀ hi (by rw [lowC_cf_eq_zero N hL ⟨hu, hn₀⟩, map_zero]))

/-- `rank K^{≥n} = rank (ker c_n) + rank K^{≥n+1}`. -/
theorem rank_Kge_succ (n : ℤ) (hsurj : ∀ m ≥ n + 1, Function.Surjective (lowC N L s m)) :
    Module.rank ℂ (Kge N L n) =
      Module.rank ℂ (LinearMap.ker (lowC N L s n)) + Module.rank ℂ (Kge N L (n + 1)) := by
  have h1 := LinearMap.rank_range_add_rank_ker (lowMap N hL n)
  rw [LinearMap.range_eq_top.mpr (lowMap_surj N hL n hsurj), rank_top] at h1
  rw [← h1]
  congr 1
  have : LinearMap.ker (lowMap N hL n) ≃ₗ[ℂ] Kge N L (n + 1) :=
    { toFun := fun u => ⟨u.1.1, (lowMap_ker N hL n u.1).mp u.2⟩
      invFun := fun u => ⟨⟨u.1, u.2.1, ge_mono (by omega) u.2.2⟩,
        (lowMap_ker N hL n _).mpr u.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact this.rank_eq

/-- The kernel count: if the `c_m` are surjective everywhere, injective outside `[i, M)`, then
`rank (ker L) = Σ_{i ≤ n < M} rank (ker c_n)`. -/
theorem rank_ker_eq_sum (i M : ℤ) (hiM : i ≤ M)
    (hsurj : ∀ m, Function.Surjective (lowC N L s m))
    (hinj : ∀ m, (m < i ∨ M ≤ m) → Function.Injective (lowC N L s m)) :
    Module.rank ℂ (LinearMap.ker (act N L)) =
      ∑ n ∈ Finset.Ico i M, Module.rank ℂ (LinearMap.ker (lowC N L s n)) := by
  have hK : LinearMap.ker (act N L) = Kge N L i := by
    ext u
    exact ⟨fun hu => Kge_eq_ker N hL i (fun m hm => hinj m (Or.inl hm)) u hu, fun hu => hu.1⟩
  rw [hK]
  have aux : ∀ k : ℕ, Module.rank ℂ (Kge N L (M - k)) =
      ∑ n ∈ Finset.Ico (M - k) M, Module.rank ℂ (LinearMap.ker (lowC N L s n)) := by
    intro k
    induction k with
    | zero =>
      rw [show M - ((0 : ℕ) : ℤ) = M by simp, Finset.Ico_self, Finset.sum_empty, Kge_eq_bot N hL M (fun m hm => hinj m (Or.inr hm)), rank_bot]
    | succ k ih =>
      have e : M - ((k + 1 : ℕ) : ℤ) + 1 = M - k := by push_cast; ring
      rw [rank_Kge_succ N hL _ (fun m _ => hsurj m), e, ih]
      have hI : Finset.Ico (M - ((k + 1 : ℕ) : ℤ)) M =
          insert (M - ((k + 1 : ℕ) : ℤ)) (Finset.Ico (M - k) M) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
      rw [hI, Finset.sum_insert (by simp; omega)]
  have := aux (M - i).toNat
  rwa [show M - ((M - i).toNat : ℤ) = i by omega] at this

end DC1.Indicial
