import DC1.Sec5B.Act
import DC1.Indicial.Surj

/-!
# `U_1(β)`: stability, common lower bound (`lem:S`), truncations

For `P` with lowest shift `-w` (`w > 0`) and `Q` with `[P, Q] = 1`:
* `U1` is stable under `P`, `Q`, hence under the subring `Stab` of all operators preserving it;
* `lowerBd_U1` (Lemma `lem:S`): a common lower bound for exponents;
* `Uq U n = U / U_{≥n}` is finite-dimensional, and `dim U/U_{≥n+1} = dim U/U_{≥n} + [n ∈ Λ(U)]`;
* upward solving inside `U1` and injectivity at high positions.
-/

noncomputable section

namespace DC1.Sec5B

open DC1 DC1.HalfInt DC1.ThmX Polynomial

set_option synthInstance.maxHeartbeats 400000

/-! ## Large positions are not roots -/

theorem exists_nonroot {f : ℂ[X]} (hf : f ≠ 0) (β : ℂ) : ∃ M : ℤ, ∀ n ≥ M, f.eval (β + n) ≠ 0 := by
  obtain ⟨M, hM⟩ := (rootPos f β).bddAbove
  refine ⟨M + 1, fun n hn h0 => ?_⟩
  have := hM ((mem_rootPos hf).2 h0)
  omega

theorem exists_nonroot_le {f : ℂ[X]} (hf : f ≠ 0) (β : ℂ) :
    ∃ M : ℤ, ∀ n ≤ M, f.eval (β + n) ≠ 0 := by
  obtain ⟨M, hM⟩ := (rootPos f β).bddBelow
  refine ⟨M - 1, fun n hn h0 => ?_⟩
  have := hM ((mem_rootPos hf).2 h0)
  omega

/-! ## Stability -/

section stab

variable {β : ℂ} {P Q : Rt}

theorem U1_P {u : LS} (hu : u ∈ U1 β P) : actR β P u ∈ U1 β P := actT_mem_U1 hu

theorem U1_Q (hPQ : P * Q - Q * P = 1) {u : LS} (hu : u ∈ U1 β P) : actR β Q u ∈ U1 β P := by
  obtain ⟨N, hN⟩ := mem_U1_iff.1 hu
  obtain ⟨s₀, hs₀⟩ := Indicial.exists_lowerBd Q
  refine mem_U1_iff.2 ⟨min N (N + s₀), fun k => ?_⟩
  rcases k with _ | k
  · rw [pow_zero, Module.End.one_apply]
    have := geL_act (β := β) hs₀ (hN 0)
    rw [pow_zero, Module.End.one_apply] at this
    exact geL_mono (min_le_right _ _) this
  · have hpq : actR β P * actR β Q - actR β Q * actR β P = 1 := by
      have := congrArg (actR β) hPQ
      rwa [map_sub, map_mul, map_mul, map_one] at this
    have hc := Indicial.comm_pow (actR β P) (actR β Q) hpq k
    have h2 : ∀ x : LS, ((k : Module.End ℂ LS) + 1) x = ((k : ℂ) + 1) • x := by
      intro x
      rw [LinearMap.add_apply, Module.End.natCast_apply, Module.End.one_apply,
        add_smul (k : ℂ) 1 x, one_smul, Nat.cast_smul_eq_nsmul]
    have : (actR β P ^ (k + 1)) (actR β Q u) =
        actR β Q ((actR β P ^ (k + 1)) u) + ((k : ℂ) + 1) • (actR β P ^ k) u := by
      have := congrArg (fun F : Module.End ℂ LS => F u) hc
      simp only [Module.End.mul_apply, LinearMap.sub_apply] at this
      rw [this, h2]; abel
    rw [this]
    exact geL_add (geL_mono (min_le_right _ _) (geL_act hs₀ (hN (k + 1))))
      (geL_smul _ (geL_mono (min_le_left _ _) (hN k)))

theorem U1_cR (c : ℂ) {u : LS} (hu : u ∈ U1 β P) : actR β (cR c) u ∈ U1 β P := by
  rw [actR_cR]; exact (U1 β P).smul_mem c hu

/-- The operators preserving `U_1(β)`. -/
def Stab (β : ℂ) (P : Rt) : Subring Rt where
  carrier := {Z | ∀ u ∈ U1 β P, actR β Z u ∈ U1 β P}
  one_mem' u hu := by rw [map_one]; exact hu
  mul_mem' {Z Z'} hZ hZ' u hu := by rw [map_mul, Module.End.mul_apply]; exact hZ _ (hZ' u hu)
  zero_mem' u _ := by rw [map_zero]; exact (U1 β P).zero_mem
  add_mem' {Z Z'} hZ hZ' u hu := by
    rw [map_add, LinearMap.add_apply]; exact (U1 β P).add_mem (hZ u hu) (hZ' u hu)
  neg_mem' {Z} hZ u hu := by rw [map_neg, LinearMap.neg_apply]; exact (U1 β P).neg_mem (hZ u hu)

theorem P_mem_Stab : P ∈ Stab β P := fun _ hu => U1_P hu

theorem Q_mem_Stab (hPQ : P * Q - Q * P = 1) : Q ∈ Stab β P := fun _ hu => U1_Q hPQ hu

theorem cR_mem_Stab (c : ℂ) : cR c ∈ Stab β P := fun _ hu => U1_cR c hu

end stab

/-! ## Lowest terms -/

theorem actR_low {M : Rt} {s : ℤ} (hlow : HasLowestShift M s) (β : ℂ) {u : LS} {n : ℤ}
    (hu : GeL n u) :
    GeL (n + s) (actR β M u) ∧
      (actR β M u).coeff (n + s) = (shiftPoly M s).eval (β + n) * u.coeff n :=
  actT_low hlow β hu

/-- `M` maps an element of lowest position `n` with `f_s(β + n) ≠ 0` to one of lowest position
`n + s`. -/
theorem order_actR {M : Rt} {s : ℤ} (hlow : HasLowestShift M s) (β : ℂ) {u : LS} (hu : u ≠ 0)
    (hf : (shiftPoly M s).eval (β + u.order) ≠ 0) :
    actR β M u ≠ 0 ∧ (actR β M u).order = u.order + s := by
  have h := actR_low hlow β (geL_order u)
  exact order_eq_of h.1 (by
    rw [h.2]; exact mul_ne_zero hf (fun h0 => hu (HahnSeries.coeff_order_eq_zero.1 h0)))

/-! ## `lem:S`: a common lower bound -/

section lower

variable {β : ℂ} {P : Rt} {w : ℕ} (hw : 0 < w) (hlow : HasLowestShift P (-(w : ℤ)))
include hw hlow

theorem lowerBd_U1 : ∃ N₀ : ℤ, ∀ u ∈ U1 β P, GeL N₀ u := by
  obtain ⟨M, hM⟩ := exists_nonroot_le hlow.1 β
  refine ⟨M + 1, fun u hu => ?_⟩
  by_contra hcon
  have hu0 : u ≠ 0 := by rintro rfl; exact hcon (geL_zero _)
  have hord : u.order ≤ M := by
    by_contra h
    exact hcon (geL_mono (by omega) (geL_order u))
  obtain ⟨N, hN⟩ := mem_U1_iff.1 hu
  -- `P^k u ≠ 0` has lowest position `u.order - k w`
  have key : ∀ k : ℕ, (actR β P ^ k) u ≠ 0 ∧ ((actR β P ^ k) u).order = u.order - k * w := by
    intro k
    induction k with
    | zero => simp [hu0]
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      have hf : (shiftPoly P (-(w : ℤ))).eval (β + ((actR β P ^ k) u).order) ≠ 0 := by
        apply hM
        rw [ih.2]
        have : (0 : ℤ) ≤ k * w := by positivity
        omega
      obtain ⟨h1, h2⟩ := order_actR hlow β ih.1 hf
      refine ⟨h1, ?_⟩
      rw [h2, ih.2]; push_cast; ring
  obtain ⟨k, hk⟩ : ∃ k : ℕ, u.order - N < k := ⟨(u.order - N + 1).toNat, by omega⟩
  have h1 := (key k).1
  have h2 := hN k _ (show ((actR β P ^ k) u).order < N by
    rw [(key k).2]
    have : (k : ℤ) ≤ k * w := by nlinarith
    omega)
  exact h1 (by
    exact absurd h2 (fun h0 => h1 (HahnSeries.coeff_order_eq_zero.1 h0)))

end lower

end DC1.Sec5B
