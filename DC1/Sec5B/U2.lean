import DC1.Sec5B.ClassSetU
import DC1.Sec5B.Spec0
import DC1.HalfInt.LogDer

/-!
# `U_2(β)`: stability under `P`, `Q`, constants; Lemma `lem:high` for `U_2(β)`

`v ∈ U_2(β)` iff some `v L + v₀` (`L = log t`) has bounded `P`-orbit. For `Z ∈ {P, Q, c}`, `Z` maps
`v L + v₀` to `(Z v) L + (…)` (`∂_L` commutes with the action, `dL_comm_actM`), and preserves
bounded orbits (in the model `t^β ℂ((t))[log t]` of `DC1/Indicial/`, through `psiL`); so `U_2(β)`
is `B`-stable. With `U_2 ⊂ U_1` (common lower bound) the class-set argument applies
(`DC1/Sec5B/ClassSetU.lean`).
-/

noncomputable section

namespace DC1.Sec5B

open DC1 DC1.HalfInt Polynomial

set_option synthInstance.maxHeartbeats 400000

theorem eq_lin1_of_dL {h : LogSer} {w : LS} (hd : dL h = Cl w) : h = lin1 w (h 0) := by
  funext j
  rcases j with _ | j
  · simp [lin1]
  · have := congrFun hd j
    rw [dL_apply] at this
    rcases j with _ | j
    · simp only [Nat.cast_zero, zero_add, one_smul] at this
      rw [this]; simp [lin1, Cl]
    · have h0 : h (j + 1 + 1) = 0 := by
        have hc : (((j + 1 : ℕ) : ℂ) + 1) ≠ 0 := by norm_cast
        have h1 : Cl w (j + 1) = 0 := by simp [Cl]
        rw [h1] at this
        exact (smul_eq_zero.1 this).resolve_left hc
      rw [h0]; simp [lin1]

/-- `v L + v₀` in the model `TV ℂ[X]`. -/
def lu (v v₀ : LS) : Indicial.TV ℂ[X] :=
  Indicial.mapT (monomial 1) (Indicial.ofLS v) + Indicial.mapT (monomial 0) (Indicial.ofLS v₀)

theorem psiL_lu (v v₀ : LS) : Indicial.psiL (lu v v₀) = lin1 v v₀ := by
  funext j
  rw [lu, Indicial.psiL_add, Pi.add_apply, Indicial.psiL_mapT_monomial, Indicial.psiL_mapT_monomial]
  rcases j with _ | _ | j <;> simp [lin1]

theorem actM_pow_psiL (β : ℂ) (L : Rt) (k : ℕ) (u : Indicial.TV ℂ[X]) :
    (actM β L ^ k) (Indicial.psiL u) = Indicial.psiL ((Indicial.act (Indicial.logN β) L ^ k) u) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih, Indicial.actM_psiL]; rfl

theorem bddOrbit_psiL_iff {β : ℂ} {P : Rt} {u : Indicial.TV ℂ[X]} :
    BddOrbit β P (Indicial.psiL u) ↔
      ∃ N : ℤ, ∀ k : ℕ, Indicial.Ge N ((Indicial.act (Indicial.logN β) P ^ k) u) := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun k m hm => Polynomial.ext fun j => ?_⟩
    have := hN k j m hm
    rw [actM_pow_psiL, Indicial.psiL_coeff] at this
    simpa using this
  · rintro ⟨N, hN⟩
    refine ⟨N, fun k j m hm => ?_⟩
    rw [actM_pow_psiL, Indicial.psiL_coeff, hN k m hm]
    simp

/-- Bounded orbits in the log model. -/
def BddT (β : ℂ) (P : Rt) (u : Indicial.TV ℂ[X]) : Prop :=
  ∃ N : ℤ, ∀ k : ℕ, Indicial.Ge N ((Indicial.act (Indicial.logN β) P ^ k) u)

theorem bddT_P {β : ℂ} {P : Rt} {u : Indicial.TV ℂ[X]} (hu : BddT β P u) :
    BddT β P (Indicial.act (Indicial.logN β) P u) := by
  obtain ⟨N, hN⟩ := hu
  refine ⟨N, fun k => ?_⟩
  have := hN (k + 1)
  rwa [pow_succ, Module.End.mul_apply] at this

theorem bddT_cR {β : ℂ} {P : Rt} (c : ℂ) {u : Indicial.TV ℂ[X]} (hu : BddT β P u) :
    BddT β P (Indicial.act (Indicial.logN β) (cR c) u) := by
  obtain ⟨N, hN⟩ := hu
  have h : Indicial.act (Indicial.logN β) (cR c) u = c • u := by
    rw [cR, Indicial.act_coefficient, Indicial.mulT_apply, Indicial.lser_C]
    exact HahnModule.single_zero_smul_eq_smul ℤ
  refine ⟨N, fun k => ?_⟩
  rw [h, map_smul]
  exact Indicial.ge_smul c (hN k)

theorem bddT_Q {β : ℂ} {P Q : Rt} (hPQ : P * Q - Q * P = 1) {u : Indicial.TV ℂ[X]}
    (hu : BddT β P u) : BddT β P (Indicial.act (Indicial.logN β) Q u) := by
  obtain ⟨N, hN⟩ := hu
  obtain ⟨s₀, hs₀⟩ := Indicial.exists_lowerBd Q
  set p := Indicial.act (Indicial.logN β) P
  set q := Indicial.act (Indicial.logN β) Q
  refine ⟨min N (N + s₀), fun k => ?_⟩
  rcases k with _ | k
  · rw [pow_zero, Module.End.one_apply]
    have := Indicial.ge_act (Indicial.logN β) hs₀ (hN 0)
    rw [pow_zero, Module.End.one_apply] at this
    exact Indicial.ge_mono (min_le_right _ _) this
  · have hpq : p * q - q * p = 1 := by
      have := congrArg (Indicial.act (Indicial.logN β)) hPQ
      rwa [map_sub, map_mul, map_mul, map_one] at this
    have hc := Indicial.comm_pow p q hpq k
    have h2 : ∀ x : Indicial.TV ℂ[X], ((k : Module.End ℂ (Indicial.TV ℂ[X])) + 1) x =
        ((k : ℂ) + 1) • x := by
      intro x
      rw [LinearMap.add_apply, Module.End.natCast_apply, Module.End.one_apply,
        add_smul (k : ℂ) 1 x, one_smul, Nat.cast_smul_eq_nsmul]
    have : (p ^ (k + 1)) (q u) = q ((p ^ (k + 1)) u) + ((k : ℂ) + 1) • (p ^ k) u := by
      have := congrArg (fun F : Module.End ℂ (Indicial.TV ℂ[X]) => F u) hc
      simp only [Module.End.mul_apply, LinearMap.sub_apply] at this
      rw [this, h2]; abel
    rw [this]
    exact Indicial.ge_add (Indicial.ge_mono (min_le_right _ _) (Indicial.ge_act _ hs₀ (hN (k + 1))))
      (Indicial.ge_smul _ (Indicial.ge_mono (min_le_left _ _) (hN k)))

/-- `Z` preserves `U_2(β)` if it preserves bounded orbits in the log model. -/
theorem U2_stable {β : ℂ} {P Z : Rt}
    (hZ : ∀ u, BddT β P u → BddT β P (Indicial.act (Indicial.logN β) Z u)) {v : LS}
    (hv : v ∈ U2 β P) : actR β Z v ∈ U2 β P := by
  obtain ⟨v₀, hg⟩ := hv
  rw [← psiL_lu, bddOrbit_psiL_iff] at hg
  have hb := hZ _ hg
  rw [BddT, ← bddOrbit_psiL_iff, ← Indicial.actM_psiL, psiL_lu] at hb
  set h := actM β Z (lin1 v v₀)
  have hd : dL h = Cl (actR β Z v) := by
    have := congrArg (fun F : Module.End ℂ LogSer => F (lin1 v v₀)) (dL_comm_actM β Z)
    simp only [Module.End.mul_apply] at this
    rw [this, dL_lin1, Cl_actR]
  refine ⟨h 0, ?_⟩
  rw [← eq_lin1_of_dL hd]
  exact hb

theorem P_mem_StabU2 {β : ℂ} {P : Rt} : P ∈ StabU (U2 β P) β := fun _ hv =>
  U2_stable (fun _ hu => bddT_P hu) hv

theorem Q_mem_StabU2 {β : ℂ} {P Q : Rt} (hPQ : P * Q - Q * P = 1) : Q ∈ StabU (U2 β P) β :=
  fun _ hv => U2_stable (fun _ hu => bddT_Q hPQ hu) hv

theorem cR_mem_StabU2 {β : ℂ} {P : Rt} (c : ℂ) : cR c ∈ StabU (U2 β P) β := fun _ hv =>
  U2_stable (fun _ hu => bddT_cR c hu) hv

end DC1.Sec5B
