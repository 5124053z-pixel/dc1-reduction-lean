import DC1.GGV.K3P
import DC1.Common.Bernstein
import AlgebraicAnalysis.Weyl.Simplicity

/-!
# PBW expansion in `A`, the subalgebra `B ⊂ End(I)`, and `ad P` on `B`

* `pbw_expand`: `a = Σ c_m t^{i_m} ∂^{j_m}` (finite sum over the PBW support of `a`);
* `bsub_endI`: `B = ℂ⟨P,Q⟩ ⊂ End(I)`;
* `φB = weylHom Q P : A → 𝒟` is injective (simplicity of `A`) and its range contains `B`;
* `ad_nilpotent`: `ad P` is locally nilpotent on `B`.
-/

noncomputable section

namespace DC1.GGV

open Polynomial AlgebraicAnalysis AlgebraicAnalysis.Weyl
open scoped nonZeroDivisors

attribute [local instance 10000] DC1.Found.ringD

/-- The PBW basis of `A`. -/
abbrev pbwB : Module.Basis (PhaseVar 1 →₀ ℕ) ℂ A := PBW.presentedPBWBasis ℂ 1

/-- `t`-exponent and `∂`-exponent of a PBW index. -/
abbrev ei (m : PhaseVar 1 →₀ ℕ) : ℕ := m (Sum.inl 0)
abbrev ej (m : PhaseVar 1 →₀ ℕ) : ℕ := m (Sum.inr 0)

theorem monoExp_eq (m : PhaseVar 1 →₀ ℕ) : monoExp (ei m) (ej m) = m := by
  ext k
  rcases k with k | k <;> fin_cases k <;> simp [monoExp]

theorem pbwB_apply (m : PhaseVar 1 →₀ ℕ) : pbwB m = tA ^ ei m * dA ^ ej m := by
  rw [← pbw_monoExp, monoExp_eq]

theorem pbw_expand (a : A) :
    a = ∑ m ∈ (pbwB.repr a).support, pbwB.repr a m • (tA ^ ei m * dA ^ ej m) := by
  conv_lhs => rw [← pbwB.linearCombination_repr a]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun m _ => by rw [pbwB_apply]

theorem ei_ej_injective {m m' : PhaseVar 1 →₀ ℕ} (h1 : ei m = ei m') (h2 : ej m = ej m') : m = m' := by
  rw [← monoExp_eq m, ← monoExp_eq m', h1, h2]

/-! ## `B ⊂ End(I)` -/

theorem endI_add {I : Submodule Aᵐᵒᵖ 𝒟} {a b : 𝒟} (ha : a ∈ EndI I) (hb : b ∈ EndI I) :
    a + b ∈ EndI I := fun z hz => by rw [add_mul]; exact I.add_mem (ha z hz) (hb z hz)

theorem endI_mul {I : Submodule Aᵐᵒᵖ 𝒟} {a b : 𝒟} (ha : a ∈ EndI I) (hb : b ∈ EndI I) :
    a * b ∈ EndI I := fun z hz => by rw [mul_assoc]; exact ha _ (hb z hz)

theorem algebraMap_D_eq (c : ℂ) : algebraMap ℂ 𝒟 c = ιA (algebraMap ℂ A c) := by
  rfl

theorem endI_algebraMap {I : Submodule Aᵐᵒᵖ 𝒟} (c : ℂ) : algebraMap ℂ 𝒟 c ∈ EndI I := by
  intro z hz
  have hc : algebraMap ℂ 𝒟 c * z = z * ιA (algebraMap ℂ A c) := by
    rw [Algebra.commutes, algebraMap_D_eq]
  rw [hc, ← op_smul_def]
  exact I.smul_mem _ hz

theorem bsub_endI (x : CElt) {z : 𝒟} (hz : z ∈ Bsub x.P x.Q) : z ∈ EndI x.I := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | hz
    · exact x.P_mem
    · rw [Set.mem_singleton_iff] at hz; rw [hz]; exact x.Q_mem
  | algebraMap c => exact endI_algebraMap c
  | add a b _ _ ha hb => exact endI_add ha hb
  | mul a b _ _ ha hb => exact endI_mul ha hb

/-! ## `A → B` -/

/-- `t ↦ Q`, `∂ ↦ P`. -/
def φB (x : CElt) : A →ₐ[ℂ] 𝒟 := weylHom x.Q x.P x.comm

theorem φB_injective (x : CElt) : Function.Injective (φB x) := by
  have := Simplicity.isSimpleRing_weylAlg ℂ 1
  exact RingHom.injective (φB x).toRingHom

theorem φB_mono (x : CElt) (i j : ℕ) : φB x (tA ^ i * dA ^ j) = x.Q ^ i * x.P ^ j := by
  simp [φB]

theorem bsub_le_range (x : CElt) : Bsub x.P x.Q ≤ (φB x).range := by
  apply Algebra.adjoin_le
  intro z hz
  rcases hz with rfl | hz
  · exact ⟨dA, by simp [φB]⟩
  · rw [Set.mem_singleton_iff] at hz; exact ⟨tA, by rw [hz]; simp [φB]⟩

theorem φB_mem_bsub (x : CElt) (a : A) : φB x a ∈ Bsub x.P x.Q := by
  rw [pbw_expand a, map_sum]
  refine Subalgebra.sum_mem _ fun m _ => ?_
  rw [map_smul, φB_mono]
  refine Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ?_ _)
    (Subalgebra.pow_mem _ ?_ _)) _
  · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  · exact Algebra.subset_adjoin (Set.mem_insert _ _)

theorem φB_endI (x : CElt) (a : A) : φB x a ∈ EndI x.I := bsub_endI x (φB_mem_bsub x a)

/-! ## `ad P` is locally nilpotent on `B` -/

/-- `ad P`. -/
def adP (P : 𝒟) (z : 𝒟) : 𝒟 := P * z - z * P

theorem adP_add (P a b : 𝒟) : adP P (a + b) = adP P a + adP P b := by
  simp only [adP]; noncomm_ring

theorem adP_smul (P : 𝒟) (c : ℂ) (a : 𝒟) : adP P (c • a) = c • adP P a := by
  simp only [adP, smul_sub, mul_smul_comm, smul_mul_assoc]

theorem adP_iterate_add (P a b : 𝒟) (n : ℕ) :
    (adP P)^[n] (a + b) = (adP P)^[n] a + (adP P)^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, adP_add, ih]

theorem adP_iterate_smul (P : 𝒟) (c : ℂ) (a : 𝒟) (n : ℕ) :
    (adP P)^[n] (c • a) = c • (adP P)^[n] a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, adP_smul, ih]

theorem adP_iterate_zero (P : 𝒟) (n : ℕ) : (adP P)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [adP]

theorem adP_mul (P a b : 𝒟) : adP P (a * b) = adP P a * b + a * adP P b := by
  simp only [adP]; noncomm_ring

theorem adP_central {P c : 𝒟} (hc : ∀ z : 𝒟, c * z = z * c) (z : 𝒟) :
    adP P (c * z) = c * adP P z := by
  rw [adP_mul]
  simp only [adP, hc P, sub_self, zero_mul, zero_add]

theorem adP_Ppow (P : 𝒟) (j : ℕ) : adP P (P ^ j) = 0 := by
  simp only [adP]; rw [← pow_succ', ← pow_succ, sub_self]

theorem adP_mulP (P z : 𝒟) (j : ℕ) : adP P (z * P ^ j) = adP P z * P ^ j := by
  rw [adP_mul, adP_Ppow, mul_zero, add_zero]

theorem adP_Qpow {P Q : 𝒟} (h : P * Q - Q * P = 1) (i : ℕ) :
    adP P (Q ^ (i + 1)) = ((i + 1 : ℕ) : 𝒟) * Q ^ i := by
  induction i with
  | zero => simp [adP, h]
  | succ i ih =>
    rw [pow_succ, adP_mul, ih, show adP P Q = 1 from h, mul_one, mul_assoc, ← pow_succ,
      show ((i + 1 + 1 : ℕ) : 𝒟) = ((i + 1 : ℕ) : 𝒟) + 1 by push_cast; ring, add_mul, one_mul]

theorem adP_mono {P Q : 𝒟} (h : P * Q - Q * P = 1) (i j : ℕ) :
    (adP P)^[i + 1] (Q ^ i * P ^ j) = 0 := by
  have step : ∀ k : ℕ, ∀ c : 𝒟, (∀ z : 𝒟, c * z = z * c) →
      (adP P)^[k + 1] (c * Q ^ k * P ^ j) = 0 := by
    intro k
    induction k with
    | zero =>
      intro c hc
      rw [zero_add, Function.iterate_one, adP_mulP, adP_central hc, pow_zero]
      simp [adP]
    | succ k ih =>
      intro c hc
      rw [Function.iterate_succ_apply, adP_mulP, adP_central hc, adP_Qpow h, ← mul_assoc]
      exact ih _ fun z => by rw [mul_assoc, Nat.cast_comm, ← mul_assoc, hc z, mul_assoc]
  have := step i 1 (fun z => by rw [one_mul, mul_one])
  rwa [one_mul] at this

theorem ad_nilpotent (x : CElt) {z : 𝒟} (hz : z ∈ Bsub x.P x.Q) : ∃ n, (adP x.P)^[n] z = 0 := by
  obtain ⟨a, rfl⟩ := bsub_le_range x hz
  rw [pbw_expand a]
  set s := (pbwB.repr a).support
  refine ⟨s.sup ei + 1, ?_⟩
  rw [map_sum]
  have : ∀ (t : Finset (PhaseVar 1 →₀ ℕ)), t ⊆ s →
      (adP x.P)^[s.sup ei + 1] (∑ m ∈ t, φB x (pbwB.repr a m • (tA ^ ei m * dA ^ ej m))) = 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact adP_iterate_zero _ _
    | insert m t hm ih =>
      rw [Finset.sum_insert hm, adP_iterate_add, ih ((Finset.subset_insert _ _).trans ht), add_zero,
        map_smul, φB_mono, adP_iterate_smul]
      have hle : ei m ≤ s.sup ei := Finset.le_sup (ht (Finset.mem_insert_self m t))
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, show ei m + d + 1 = d + (ei m + 1) by ring, Function.iterate_add_apply,
        adP_mono x.comm, adP_iterate_zero]
      simp
  exact this s le_rfl

end DC1.GGV
