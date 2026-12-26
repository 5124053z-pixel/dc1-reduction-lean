import DC1.Indicial.Orbit
import DC1.Indicial.Classes

/-!
# The lattice lemma for `e = 1` (Lemma `lem:high`, Step 2 of `prop:log`, `C = 1`)

`W ⊂ TV 𝕜` a closed `B`-stable `𝕜`-submodule. `A n`: some element of `W ∩ T^{≥n}` has a unit
coefficient at `n`. If the lowest shifts of `B ∖ 0` generate `ℤ` and `A n` holds for arbitrarily
large `n`, then `T^{≥M} ⊂ W` for some `M`.
-/

noncomputable section

namespace DC1.Indicial

open DC1 Polynomial

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℂ 𝕜] (β' : 𝕜) (P Q : Rt)

/-- Lowest shifts of nonzero elements of `B`. -/
def shiftSet (P Q : Rt) : Set ℤ := {h | ∃ z ∈ Bt P Q, HasLowestShift z h}

/-- Positions with a unit lowest coefficient. -/
def UnitPos (W : Submodule 𝕜 (TV 𝕜)) (n : ℤ) : Prop := ∃ x ∈ W, Ge n x ∧ IsUnit (cf x n)

variable (W : Submodule 𝕜 (TV 𝕜)) (hstab : ∀ z ∈ Bt P Q, ∀ x ∈ W, act (scalN β') z x ∈ W)

include hstab in
theorem unitPos_move {z : Rt} (hz : z ∈ Bt P Q) {h n : ℤ} (hzh : HasLowestShift z h)
    (hu : IsUnit (aeval β' ((shiftPoly z h).comp (shX n)))) (hA : UnitPos W n) :
    UnitPos W (n + h) := by
  obtain ⟨x, hx, hge, hux⟩ := hA
  refine ⟨_, hstab z hz x hx, ge_act _ (HasLowestShift.lowerBd hzh) hge, ?_⟩
  rw [cf_act_low _ (HasLowestShift.lowerBd hzh) hge, aeval_scalN]
  exact hu.mul hux

/-- Closedness plus unit positions everywhere above `M` give `T^{≥M} ⊂ W`. -/
theorem ge_le_of_unitPos (hclosed : ∀ v, (∀ K : ℤ, ∃ s ∈ W, Ge K (v - s)) → v ∈ W) (M : ℤ)
    (hA : ∀ n ≥ M, UnitPos W n) (v : TV 𝕜) (hv : Ge M v) : v ∈ W := by
  classical
  have hx : ∀ n ≥ M, ∃ x ∈ W, Ge n x ∧ cf x n = 1 := by
    intro n hn
    obtain ⟨x, hxW, hge, hu⟩ := hA n hn
    refine ⟨(↑(hu.unit⁻¹) : 𝕜) • x, W.smul_mem _ hxW, ge_smulK _ hge, ?_⟩
    rw [cf_smulK]; exact hu.val_inv_mul
  have hs : ∀ k : ℕ, ∃ s ∈ W, Ge (M + k) (v - s) := by
    intro k
    induction k with
    | zero => exact ⟨0, W.zero_mem, by simpa using hv⟩
    | succ k ih =>
      obtain ⟨s, hsW, hge⟩ := ih
      obtain ⟨x, hxW, hxge, hx1⟩ := hx (M + k) (by omega)
      refine ⟨s + cf (v - s) (M + k) • x, W.add_mem hsW (W.smul_mem _ hxW), ?_⟩
      intro n hn
      rw [show v - (s + cf (v - s) (M + k) • x) = (v - s) - cf (v - s) (M + k) • x by abel,
        cf_sub, cf_smulK]
      rcases lt_or_eq_of_le (show n ≤ M + k by push_cast at hn; omega) with h1 | h1
      · rw [hge n h1, hxge n h1, mul_zero, sub_zero]
      · rw [h1, hx1, mul_one, sub_self]
  apply hclosed
  intro K
  obtain ⟨s, hsW, hge⟩ := hs (K - M).toNat
  exact ⟨s, hsW, ge_mono (by omega) hge⟩

include hstab in
/-- The lattice lemma (`e = 1`). -/
theorem lattice_of_unbounded (hclosed : ∀ v, (∀ K : ℤ, ∃ s ∈ W, Ge K (v - s)) → v ∈ W)
    (hvg : AddSubgroup.closure (shiftSet P Q) = ⊤)
    (hunit : ∀ g : ℂ[X], g ≠ 0 → ∃ B : ℤ, ∀ n ≥ B, IsUnit (aeval β' (g.comp (shX n))))
    (w : ℕ) (hw : 0 < w) (hlow : HasLowestShift P (-(w : ℤ)))
    (hunb : ∀ M : ℤ, ∃ n ≥ M, UnitPos W n) : ∃ M : ℤ, ∀ v, Ge M v → v ∈ W := by
  have hmove : ∀ h ∈ shiftSet P Q, ∃ B : ℤ, ∀ n ≥ B, UnitPos W n → UnitPos W (n + h) := by
    rintro h ⟨z, hz, hzh⟩
    obtain ⟨B, hB⟩ := hunit _ hzh.1
    exact ⟨B, fun n hn hA => unitPos_move β' P Q W hstab hz hzh (hB n hn) hA⟩
  have hdown : ∃ B : ℤ, ∀ n ≥ B, UnitPos W n → UnitPos W (n - w) := by
    obtain ⟨B, hB⟩ := hmove _ ⟨P, P_mem_Bt P Q, hlow⟩
    exact ⟨B, fun n hn hA => by rw [sub_eq_add_neg]; exact hB n hn hA⟩
  obtain ⟨M, hM⟩ := eventually_all w hw (UnitPos W) _ hvg hmove hdown hunb
  exact ⟨M, ge_le_of_unitPos W hclosed M hM⟩

end DC1.Indicial
