import DC1.Indicial.Trace

/-!
# `F = X + c` (Lemma `lem:Fs`, `e = 1`) and its consequences

From one lattice `W ⊂ T_β` (over `ℂ`): `rank Y_{N+1} = rank Y_N + 1`, so `F(β+N+1) = F(β+N) + 1`
for all large `N`, hence `F = X + c` as a polynomial.
-/

noncomputable section

namespace DC1.Indicial

open DC1 Polynomial

/-- A polynomial with `g(x₀+N+1) = g(x₀+N) + 1` for all large integers `N` is `X + c`. -/
theorem eq_X_add_C_of_step (g : ℂ[X]) (x₀ : ℂ) (K : ℤ)
    (h : ∀ N : ℤ, K ≤ N → g.eval (x₀ + N + 1) = g.eval (x₀ + N) + 1) : ∃ c : ℂ, g = X + C c := by
  set hh := g - X with hhdef
  have hstep : ∀ N : ℤ, K ≤ N → hh.eval (x₀ + (N + 1 : ℤ)) = hh.eval (x₀ + N) := by
    intro N hN
    simp only [hhdef, eval_sub, eval_X]
    push_cast
    rw [← add_assoc, h N hN]; ring
  have hconst : ∀ k : ℕ, hh.eval (x₀ + (K + k : ℤ)) = hh.eval (x₀ + K) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (K + ((k + 1 : ℕ) : ℤ)) = (K + k) + 1 by push_cast; ring, hstep _ (by omega), ih]
  obtain ⟨c, hc⟩ : ∃ c, c = hh.eval (x₀ + K) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  have hz : hh - C c = 0 := by
    rw [hc]
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => x₀ + ((K + k : ℤ) : ℂ))
    · intro k l hkl
      simp only [add_right_inj] at hkl
      have := Int.cast_injective hkl
      omega
    · intro k
      have := hconst k
      simp only [Set.mem_setOf_eq, IsRoot, eval_sub, eval_C]
      rw [this, sub_self]
  have : g = hh + X := by rw [hhdef]; ring
  rw [this, sub_eq_zero.mp hz, add_comm]

variable (P Q : Rt) (W : Submodule ℂ (TV ℂ)) (i : ℤ) (hlo : ∀ x ∈ W, Ge i x)

include hlo in
theorem Yc_finite (N : ℤ) : Module.Finite ℂ (Yc W N) := by
  let f : Yc W N →ₗ[ℂ] (Finset.Ico i N → ℂ) :=
    { toFun := fun y n => cf (y : TV ℂ) n
      map_add' := fun y y' => by funext n; simp
      map_smul' := fun c y => by funext n; simp [cf_smulK] }
  refine Module.Finite.of_injective f fun y y' hyy => ?_
  apply Subtype.ext
  ext n
  by_cases h1 : n < i
  · rw [hlo _ y.2.1 n h1, hlo _ y'.2.1 n h1]
  by_cases h2 : N ≤ n
  · rw [y.2.2 n h2, y'.2.2 n h2]
  exact congrFun hyy ⟨n, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩

include hlo in
theorem finrank_Yc_succ (N : ℤ) (hN : ∀ v, Ge N v → v ∈ W) :
    Module.finrank ℂ (Yc W (N + 1)) = Module.finrank ℂ (Yc W N) + 1 := by
  haveI := Yc_finite W i hlo (N + 1)
  haveI := Yc_finite W i hlo N
  let φ : Yc W (N + 1) →ₗ[ℂ] ℂ :=
    { toFun := fun y => cf (y : TV ℂ) N
      map_add' := fun y y' => by simp
      map_smul' := fun c y => by simp [cf_smulK] }
  have hsgl : sgl N (1 : ℂ) ∈ Yc W (N + 1) :=
    ⟨hN _ (ge_sgl _ _), fun n hn => by rw [cf_sgl, if_neg (by omega)]⟩
  have hφ : Function.Surjective φ := fun c =>
    ⟨c • ⟨_, hsgl⟩, by
      show cf (c • sgl N (1 : ℂ)) N = c
      rw [cf_smul, cf_sgl, if_pos rfl, smul_eq_mul, mul_one]⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ, finrank_top, Module.finrank_self] at h1
  let e : LinearMap.ker φ ≃ₗ[ℂ] Yc W N :=
    { toFun := fun x => ⟨x.1.1, x.1.2.1, fun n hn => by
        rcases lt_or_eq_of_le hn with h | h
        · exact x.1.2.2 n (by omega)
        · rw [← h]; exact x.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1, fun n hn => y.2.2 n (by omega)⟩,
        show cf (y : TV ℂ) N = 0 from y.2.2 N le_rfl⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [← e.finrank_eq]; omega

include hlo in
/-- Lemma `lem:Fs` (`e = 1`): `F = X + c`, from one lattice `W` at `β`. -/
theorem bdF_eq_X_add_C (β : ℂ) (hPQ : P * Q - Q * P = 1) (a b : ℕ)
    (hPa : LowerBd P (-(a : ℤ))) (hQb : LowerBd Q (-(b : ℤ)))
    (hPW : ∀ x ∈ W, actK β P x ∈ W) (hQW : ∀ x ∈ W, actK β Q x ∈ W) (K : ℤ)
    (hK : ∀ v, Ge K v → v ∈ W) : ∃ c : ℂ, bdF P Q a b = X + C c := by
  have hD : ∀ N : ℤ, K ≤ N → (Module.finrank ℂ (Yc W N) : ℂ) = (bdF P Q a b).eval (β + N) := by
    intro N hN
    haveI := Yc_finite W i hlo N
    have := trace_formula_poly β P Q W N (fun v hv => hK v (ge_mono hN hv)) hPW hQW hPQ a b hPa hQb
    rw [this, coe_aeval_eq_eval, eval_comp]
    simp
  refine eq_X_add_C_of_step _ β K fun N hN => ?_
  have h1 := hD (N + 1) (by omega)
  have h2 := hD N hN
  rw [finrank_Yc_succ W i hlo N (fun v hv => hK v (ge_mono hN hv))] at h1
  push_cast at h1
  rw [← add_assoc] at h1
  rw [← h1, ← h2]

end DC1.Indicial
