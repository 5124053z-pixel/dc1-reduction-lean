import DC1.Sec5B.Periodic
import DC1.Indicial.NoLog
import DC1.Reduction.Basic

/-!
# Step 2 of `prop:log`: the ideals `J_n` are eventually `e`-periodic

`W ⊂ TV 𝕜` a `B`-stable `𝕜`-submodule. `J_n ⊂ 𝕜` is the ideal of coefficients at `n` of the
elements of `W ∩ T^{≥n}`. A nonzero `z ∈ B` with lowest shift `h` gives `J_n ⊂ J_{n+h}` once its
lowest coefficient is a unit at `n` (`J_move`). For `𝕜 = ℂ[ε]/ε²` an ideal is determined by whether
it contains `1` and `ε` (`dual_ideal_eq`). Two consequences follow from `Per.eventually_periodic`
(`P` gives the shift `-w`, and the lowest shifts of `B ∖ 0` generate `e`):

* `J_periodic_R`: `J_{n+ek} = J_n` for large `n` over `ℂ[ε]/ε²`;
* `J_periodic_C`: the same over `ℂ`.
-/

noncomputable section

namespace DC1.Sec5B

open DC1 Polynomial DualNumber TrivSqZeroExt Indicial

local notation "R" => DualNumber ℂ

set_option synthInstance.maxHeartbeats 400000

section J

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℂ 𝕜] (W : Submodule 𝕜 (TV 𝕜))

/-- `J_n`: coefficients at `n` of `W ∩ T^{≥n}`. -/
def Jn (n : ℤ) : Ideal 𝕜 where
  carrier := {a | ∃ y ∈ W, Ge n y ∧ cf y n = a}
  zero_mem' := ⟨0, W.zero_mem, ge_zero n, rfl⟩
  add_mem' := by
    rintro _ _ ⟨y, hy, hge, rfl⟩ ⟨y', hy', hge', rfl⟩
    exact ⟨y + y', W.add_mem hy hy', ge_add hge hge', rfl⟩
  smul_mem' := by
    rintro c _ ⟨y, hy, hge, rfl⟩
    exact ⟨c • y, W.smul_mem c hy, ge_smulK c hge, cf_smulK c y n⟩

theorem mem_Jn {n : ℤ} {a : 𝕜} : a ∈ Jn W n ↔ ∃ y ∈ W, Ge n y ∧ cf y n = a := Iff.rfl

variable {W} (β' : 𝕜) {P Q : Rt} (hstab : ∀ z ∈ Bt P Q, ∀ x ∈ W, Indicial.act (scalN β') z x ∈ W)

include hstab in
/-- `z ∈ B` of lowest shift `h`, unit lowest coefficient at `n`: `J_n ⊂ J_{n+h}`. -/
theorem J_move {z : Rt} (hz : z ∈ Bt P Q) {h n : ℤ} (hzh : HasLowestShift z h)
    (hu : IsUnit (aeval β' ((shiftPoly z h).comp (shX n)))) : Jn W n ≤ Jn W (n + h) := by
  rintro _ ⟨y, hy, hge, rfl⟩
  have hL := HasLowestShift.lowerBd hzh
  refine ⟨(↑(hu.unit⁻¹) : 𝕜) • Indicial.act (scalN β') z y, W.smul_mem _ (hstab z hz y hy),
    ge_smulK _ (ge_act _ hL hge), ?_⟩
  rw [cf_smulK, cf_act_low _ hL hge, aeval_scalN, ← mul_assoc, IsUnit.val_inv_mul, one_mul]

/-- The moves of `B ∖ 0` for an ideal-membership predicate. -/
theorem moves_of_J (hunit : ∀ g : ℂ[X], g ≠ 0 → ∃ B : ℤ, ∀ n ≥ B, IsUnit (aeval β' (g.comp (shX n))))
    (hstab : ∀ z ∈ Bt P Q, ∀ x ∈ W, Indicial.act (scalN β') z x ∈ W) (a : 𝕜) {z : Rt} (hz : z ∈ Bt P Q)
    (hz0 : z ≠ 0) : Per.MovesBy (fun n => a ∈ Jn W n) (lowShift z) := by
  have hzh := Found.lowShift_spec hz0
  obtain ⟨B, hB⟩ := hunit _ hzh.1
  exact ⟨B, fun n hn ha => J_move β' hstab hz hzh (hB n hn) ha⟩

/-- Periodicity of an ideal-membership predicate. -/
theorem J_mem_periodic (hunit : ∀ g : ℂ[X], g ≠ 0 → ∃ B : ℤ, ∀ n ≥ B, IsUnit (aeval β' (g.comp (shX n))))
    (hstab : ∀ z ∈ Bt P Q, ∀ x ∈ W, Indicial.act (scalN β') z x ∈ W) {w : ℕ} (hw : 0 < w)
    (hlow : HasLowestShift P (-(w : ℤ))) {e : ℤ}
    (hvg : e ∈ AddSubgroup.closure (lowShift '' {z | z ∈ Bt P Q ∧ z ≠ 0})) (a : 𝕜) :
    ∃ N : ℤ, ∀ n ≥ N, ∀ k : ℤ, n + e * k ≥ N → (a ∈ Jn W (n + e * k) ↔ a ∈ Jn W n) := by
  have hP0 : P ≠ 0 := by rintro rfl; apply hlow.1; unfold shiftPoly coeffs; simp
  have hdown := moves_of_J β' hunit hstab a (P_mem_Bt P Q) hP0
  rw [lowShift_of_has hlow] at hdown
  refine Per.eventually_periodic hw hdown _ ?_ hvg
  rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩
  exact moves_of_J β' hunit hstab a hz hz0

end J

/-! ## Ideals of `ℂ[ε]/ε²` -/

theorem dual_mem_iff (I : Ideal R) (a : R) :
    a ∈ I ↔ a = 0 ∨ (fst a = 0 ∧ (ε : R) ∈ I) ∨ (1 : R) ∈ I := by
  constructor
  · intro ha
    by_cases h1 : (1 : R) ∈ I
    · exact Or.inr (Or.inr h1)
    by_cases hf : fst a = 0
    · by_cases ha0 : a = 0
      · exact Or.inl ha0
      · refine Or.inr (Or.inl ⟨hf, ?_⟩)
        have hs : snd a ≠ 0 := by
          intro hs; apply ha0; exact TrivSqZeroExt.ext hf hs
        have : (ε : R) = inl (snd a)⁻¹ * a := by
          apply TrivSqZeroExt.ext <;> simp [hf, hs]
        rw [this]; exact I.mul_mem_left _ ha
    · exfalso; apply h1
      have hu : IsUnit a := by rw [isUnit_iff_isUnit_fst]; exact isUnit_iff_ne_zero.mpr hf
      obtain ⟨u, rfl⟩ := hu
      have := I.mul_mem_left (↑u⁻¹ : R) ha
      rwa [Units.inv_mul] at this
  · rintro (rfl | ⟨hf, hε⟩ | h1)
    · exact I.zero_mem
    · have : a = inl (snd a) * (ε : R) := by
        apply TrivSqZeroExt.ext <;> simp [hf]
      rw [this]; exact I.mul_mem_left _ hε
    · rw [(Ideal.eq_top_iff_one I).2 h1]; exact Submodule.mem_top

theorem dual_ideal_eq {I I' : Ideal R} (h1 : (1 : R) ∈ I ↔ (1 : R) ∈ I')
    (hε : (ε : R) ∈ I ↔ (ε : R) ∈ I') : I = I' := by
  ext a; rw [dual_mem_iff I a, dual_mem_iff I' a, h1, hε]

theorem field_ideal_eq {I I' : Ideal ℂ} (h1 : (1 : ℂ) ∈ I ↔ (1 : ℂ) ∈ I') : I = I' := by
  rcases Ideal.eq_bot_or_top I with rfl | rfl <;> rcases Ideal.eq_bot_or_top I' with rfl | rfl
  · rfl
  · simp at h1
  · simp at h1
  · rfl

/-! ## Step 2 -/

section step2

variable {P Q : Rt} {w : ℕ} (hw : 0 < w) (hlow : HasLowestShift P (-(w : ℤ))) {e : ℤ}
  (hvg : e ∈ AddSubgroup.closure (lowShift '' {z | z ∈ Bt P Q ∧ z ≠ 0}))

include hw hlow hvg in
/-- **Step 2** over `ℂ[ε]/ε²`. -/
theorem J_periodic_R (β' : R)
    (hunit : ∀ g : ℂ[X], g ≠ 0 → ∃ B : ℤ, ∀ n ≥ B, IsUnit (aeval β' (g.comp (shX n))))
    {W : Submodule R (TV R)} (hstab : ∀ z ∈ Bt P Q, ∀ x ∈ W, Indicial.act (scalN β') z x ∈ W) :
    ∃ N : ℤ, ∀ n ≥ N, ∀ k : ℤ, n + e * k ≥ N → Jn W (n + e * k) = Jn W n := by
  obtain ⟨N₁, h₁⟩ := J_mem_periodic β' hunit hstab hw hlow hvg (1 : R)
  obtain ⟨N₂, h₂⟩ := J_mem_periodic β' hunit hstab hw hlow hvg (ε : R)
  refine ⟨max N₁ N₂, fun n hn k hk => dual_ideal_eq ?_ ?_⟩
  · exact h₁ n (le_trans (le_max_left _ _) hn) k (le_trans (le_max_left _ _) hk)
  · exact h₂ n (le_trans (le_max_right _ _) hn) k (le_trans (le_max_right _ _) hk)

include hw hlow hvg in
/-- **Step 2** over `ℂ`. -/
theorem J_periodic_C (β : ℂ)
    (hunit : ∀ g : ℂ[X], g ≠ 0 → ∃ B : ℤ, ∀ n ≥ B, IsUnit (aeval β (g.comp (shX n))))
    {W : Submodule ℂ (TV ℂ)} (hstab : ∀ z ∈ Bt P Q, ∀ x ∈ W, Indicial.act (scalN β) z x ∈ W) :
    ∃ N : ℤ, ∀ n ≥ N, ∀ k : ℤ, n + e * k ≥ N → Jn W (n + e * k) = Jn W n := by
  obtain ⟨N₁, h₁⟩ := J_mem_periodic β hunit hstab hw hlow hvg (1 : ℂ)
  exact ⟨N₁, fun n hn k hk => field_ideal_eq (h₁ n hn k hk)⟩

/-- Units of the lowest coefficients over `ℂ[ε]/ε²` at `β + ε`. -/
theorem hunit_bE (β : ℂ) :
    ∀ g : ℂ[X], g ≠ 0 → ∃ B : ℤ, ∀ n ≥ B, IsUnit (aeval (bE β) (g.comp (shX n))) := by
  intro g hg
  obtain ⟨_, Mg, -, hwg⟩ := exists_window hg β
  refine ⟨Mg, fun n hn => isUnit_aeval_bE β _ ?_⟩
  rw [eval_comp]; simp only [shX, eval_add, eval_X, eval_C]
  intro h; have := (hwg n h).2; omega

/-- Units of the lowest coefficients over `ℂ` at `β`. -/
theorem hunit_C (β : ℂ) :
    ∀ g : ℂ[X], g ≠ 0 → ∃ B : ℤ, ∀ n ≥ B, IsUnit (aeval β (g.comp (shX n))) := by
  intro g hg
  obtain ⟨_, Mg, -, hwg⟩ := exists_window hg β
  refine ⟨Mg, fun n hn => isUnit_iff_ne_zero.mpr ?_⟩
  rw [coe_aeval_eq_eval, eval_comp]; simp only [shX, eval_add, eval_X, eval_C]
  intro h; have := (hwg n h).2; omega

end step2

end DC1.Sec5B
