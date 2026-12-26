import DC1.CoverGm.Filt

/-!
# Eigenvectors of `D` and the Kummer generator
-/

namespace DC1.CoverGmAux

open Polynomial FunctionField IsDedekindDomain WithZero

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Algebra ℂ F] [Algebra ℂ[X] F] [IsScalarTower ℂ ℂ[X] F]
  [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ[X] (RatFunc ℂ) F] [FunctionField ℂ F]

local notation "ξ" => (algebraMap ℂ[X] F X)
local notation "tF" => Finf.toFinf F

theorem exists_place_over_X :
    ∃ w : HeightOneSpectrum (ringOfIntegers ℂ F), w.asIdeal.under ℂ[X] = Ideal.span {X} := by
  haveI : (Ideal.span {(X : ℂ[X])}).IsPrime := (Ideal.span_singleton_prime X_ne_zero).2 prime_X
  obtain ⟨Q, -, hQ, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := ringOfIntegers ℂ F)
    (Ideal.span {(X : ℂ[X])}) ⊥ (by
      intro p hp
      have : algebraMap ℂ[X] (ringOfIntegers ℂ F) p = 0 := hp
      rw [(ringOfIntegers.algebraMap_injective ℂ F).eq_iff.mp (this.trans (map_zero _).symm)]
      exact zero_mem _)
  refine ⟨⟨Q, hQ, fun h => ?_⟩, hQu⟩
  subst h
  have : X ∈ (⊥ : Ideal (ringOfIntegers ℂ F)).under ℂ[X] := by rw [hQu]; exact Ideal.subset_span rfl
  have h2 : algebraMap ℂ[X] (ringOfIntegers ℂ F) X = 0 := this
  exact X_ne_zero ((ringOfIntegers.algebraMap_injective ℂ F).eq_iff.mp (h2.trans (map_zero _).symm))

variable (D : Derivation ℤ F F)
  (hD : ∀ p : ℂ[X], D (algebraMap ℂ[X] F p) = algebraMap ℂ[X] F (X * derivative p))
  (hram : ∀ w : HeightOneSpectrum (ringOfIntegers ℂ F),
      w.asIdeal.under ℂ[X] ≠ Ideal.span {X} → w.asIdeal.ramificationIdx ℂ[X] = 1)
include hD

/-- `D r = 1` has no solution. -/
theorem D_ne_one (r : F) : D r ≠ 1 := by
  intro h
  obtain ⟨w, hw⟩ := exists_place_over_X (F := F)
  have hr0 : r ≠ 0 := by rintro rfl; rw [map_zero] at h; exact zero_ne_one h
  by_cases hr : w.valuation F r = 1
  · obtain ⟨c, hc⟩ := exists_const_val_sub_lt w r hr.le
    have h1 := val_D_le_of_over_X D hD w hw (r - algebraMap ℂ F c)
    rw [map_sub, D_const D hD, sub_zero, h, map_one] at h1
    exact not_lt.2 h1 hc
  · have := exact_over_X D hD w hw r hr0 hr
    rw [h, map_one] at this
    exact hr this.symm

include hram in
/-- The constants of `D` are `ℂ`. -/
theorem const_of_D_eq_zero (r : F) (h : D r = 0) : ∃ c : ℂ, r = algebraMap ℂ F c := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨0, by simp⟩
  have hB : ∀ w : HeightOneSpectrum (ringOfIntegers ℂ F), w.valuation F r = 1 := by
    intro w
    by_contra hne
    by_cases hw : w.asIdeal.under ℂ[X] = Ideal.span {X}
    · have := exact_over_X D hD w hw r hr0 hne
      rw [h, map_zero] at this
      exact hr0 ((Valuation.zero_iff _).1 this.symm)
    · exact D_ne_zero_unram D hD w hw (hram w hw) r hr0 hne h
  have hint : IsIntegral ℂ[X] r := by
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one
      (R := ringOfIntegers ℂ F) F r (fun w => (hB w).le)
    rw [← hb]; exact b.2
  have hQ : ∀ Q : HeightOneSpectrum (ringOfIntegers ℂ (Finf F)),
      Q.asIdeal.under ℂ[X] = Ideal.span {X} → Q.valuation (Finf F) (tF r) ≤ 1 := by
    intro Q hQ
    by_contra hne
    have h0 : Dinf D (tF r) = 0 := by
      change -(D r) = 0; rw [h, neg_zero]
    have := exact_over_X (Dinf D) (hDinf D hD) Q hQ (tF r) hr0 (ne_of_gt (not_le.1 hne))
    rw [h0, map_zero] at this
    exact hr0 ((Valuation.zero_iff _).1 this.symm)
  exact eq_const_of_isIntegral_both r hint (isIntegral_inf r hint hQ)

/-- `D` as a `ℂ`-linear endomorphism. -/
noncomputable def Dl : Module.End ℂ F := (toCDer D (D_const D hD)).toLinearMap

theorem Dl_apply (x : F) : Dl D hD x = D x := rfl

/-- `D - μ`. -/
noncomputable def Lmu (μ : ℂ) : Module.End ℂ F := Dl D hD - μ • 1

theorem Lmu_apply (μ : ℂ) (u : F) : Lmu D hD μ u = D u - algebraMap ℂ F μ * u := by
  simp [Lmu, Dl_apply, Algebra.smul_def]

/-- A generalized eigenvector of `D` is an eigenvector. -/
theorem genEig_eig (μ : ℂ) (k : ℕ) (u : F) (hk : (Lmu D hD μ ^ k) u = 0) :
    Lmu D hD μ u = 0 := by
  have hsq : ∀ u : F, (Lmu D hD μ ^ 2) u = 0 → Lmu D hD μ u = 0 := by
    intro u hu
    set z := Lmu D hD μ u with hz
    by_contra hz0
    have hzu : D u = algebraMap ℂ F μ * u + z := by
      rw [hz, Lmu_apply]; ring
    have hDz : D z = algebraMap ℂ F μ * z := by
      have : Lmu D hD μ z = 0 := by rw [hz, ← Module.End.mul_apply, ← sq]; exact hu
      rw [Lmu_apply, sub_eq_zero] at this; exact this
    apply D_ne_one D hD (u / z)
    rw [Derivation.leibniz_div, hzu, hDz, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  induction k generalizing u with
  | zero => simp at hk; simp [hk]
  | succ k ih =>
    rcases k with _ | j
    · simpa using hk
    · apply ih
      have : (Lmu D hD μ ^ 2) ((Lmu D hD μ ^ j) u) = 0 := by
        rw [← Module.End.mul_apply, ← pow_add]; rwa [show 2 + j = j + 1 + 1 by ring]
      have h2 := hsq _ this
      rwa [← Module.End.mul_apply, ← pow_succ'] at h2

/-- Eigenvectors of `D` lying in some `W N`. -/
def Eig : Set F := {y | (∃ N, y ∈ W N) ∧ ∃ μ : ℂ, D y = algebraMap ℂ F μ * y}

include hram in
theorem W_le_span_Eig (N : ℕ) : W N ≤ Submodule.span ℂ (Eig D) := by
  haveI : FiniteDimensional ℂ (W (F := F) N) := Module.Finite.iff_fg.2 (W_fg N)
  let f : Module.End ℂ (W (F := F) N) :=
    (Dl D hD).restrict (p := W N) (q := W N) (fun x hx => W_stable D hD hram hx)
  have htop := Module.End.iSup_maxGenEigenspace_eq_top f
  have hcoe : ∀ (μ : ℂ) (k : ℕ) (y : W (F := F) N),
      (((f - μ • 1) ^ k) y : F) = (Lmu D hD μ ^ k) (y : F) := by
    intro μ k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
      simp [f, Lmu, Dl]
  intro x hx
  have hmem : (⟨x, hx⟩ : W (F := F) N) ∈ ⨆ μ, f.maxGenEigenspace μ := by rw [htop]; trivial
  have key := Submodule.iSup_induction (fun μ => f.maxGenEigenspace μ)
    (motive := fun y : W (F := F) N => (y : F) ∈ Submodule.span ℂ (Eig D)) hmem
    (fun μ y hy => by
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace f μ y).1 hy
      have := genEig_eig D hD μ k y (by rw [← hcoe, hk]; rfl)
      apply Submodule.subset_span
      refine ⟨⟨N, y.2⟩, μ, ?_⟩
      rw [Lmu_apply, sub_eq_zero] at this; exact this)
    (by simp) (fun a b ha hb => by push_cast; exact add_mem ha hb)
  exact key

include hram in
theorem eig_proportional {μ : ℂ} {y y' : F} (hy : D y = algebraMap ℂ F μ * y)
    (hy' : D y' = algebraMap ℂ F μ * y') (hy0 : y' ≠ 0) :
    ∃ c : ℂ, y = algebraMap ℂ F c * y' := by
  have h0 : D (y / y') = 0 := by
    rw [Derivation.leibniz_div, hy, hy', smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  obtain ⟨c, hc⟩ := const_of_D_eq_zero D hD hram _ h0
  exact ⟨c, by rw [← hc, div_mul_cancel₀ _ hy0]⟩

theorem eig_mul {μ ν : ℂ} {y z : F} (hy : D y = algebraMap ℂ F μ * y)
    (hz : D z = algebraMap ℂ F ν * z) : D (y * z) = algebraMap ℂ F (μ + ν) * (y * z) := by
  rw [Derivation.leibniz, hy, hz, smul_eq_mul, smul_eq_mul, map_add]; ring

theorem eig_pow {μ : ℂ} {y : F} (hy : D y = algebraMap ℂ F μ * y) (k : ℕ) :
    D (y ^ k) = algebraMap ℂ F (k * μ) * y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, eig_mul D hD ih hy]; push_cast; ring_nf

theorem eig_xi : D ξ = algebraMap ℂ F 1 * ξ := by rw [map_one, one_mul]; exact D_xi D hD

theorem eig_xi_inv : D ξ⁻¹ = algebraMap ℂ F (-1) * ξ⁻¹ := by
  rw [Derivation.leibniz_inv, D_xi D hD, smul_eq_mul, map_neg, map_one]
  field_simp [xi_ne_zero (F := F)]

theorem eig_rational {μ : ℂ} {y : F} (hy0 : y ≠ 0) (hy : D y = algebraMap ℂ F μ * y) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Module.finrank (RatFunc ℂ) F ∧ ∃ m : ℤ, (k : ℂ) * μ = m := by
  classical
  by_contra hcon
  push Not at hcon
  set n := Module.finrank (RatFunc ℂ) F
  have hdep : ¬ LinearIndependent (RatFunc ℂ) (fun i : Fin (n + 1) => y ^ (i : ℕ)) := by
    intro h; have := h.fintype_card_le_finrank; simp [n] at this
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hdep
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℂ[X])
    Finset.univ g
  choose p hp using fun i => hb i (Finset.mem_univ i)
  have hpF : ∀ i, algebraMap ℂ[X] F (p i) = algebraMap (RatFunc ℂ) F ((b : ℂ[X]) • g i) := by
    intro i; rw [IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) F, hp i]
  have hsum : ∑ i, algebraMap ℂ[X] F (p i) * y ^ (i : ℕ) = 0 := by
    have : ∑ i, algebraMap ℂ[X] F (p i) * y ^ (i : ℕ) =
        algebraMap ℂ[X] F b * ∑ i, g i • y ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpF, Algebra.smul_def, map_mul, Algebra.smul_def, ← mul_assoc,
        ← IsScalarTower.algebraMap_apply]
    rw [this, hg, mul_zero]
  have hb0 : (b : ℂ[X]) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hp0 : p i0 ≠ 0 := by
    intro h
    have := hp i0
    rw [h, map_zero, Algebra.smul_def] at this
    exact mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).2 hb0)
      hi0 this.symm
  set Dg := (Finset.univ.sup fun i => (p i).natDegree) + 1
  have hdeg : ∀ i, (p i).natDegree < Dg := fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i))
  let u : Fin (n + 1) × Fin Dg → F := fun ij => ξ ^ (ij.2 : ℕ) * y ^ (ij.1 : ℕ)
  let lam : Fin (n + 1) × Fin Dg → ℂ := fun ij => (ij.2 : ℂ) + (ij.1 : ℂ) * μ
  have hlam : Function.Injective lam := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [lam] at h
    have hii : i = i' := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · apply hcon ((i' : ℕ) - i) (by omega) (by omega) ((j : ℤ) - j')
        push_cast [Nat.cast_sub hlt.le]
        linear_combination (-1 : ℂ) * h
      · apply hcon ((i : ℕ) - i') (by omega) (by omega) ((j' : ℤ) - j)
        push_cast [Nat.cast_sub hlt.le]
        linear_combination h
    subst hii
    have : (j : ℂ) = j' := by linear_combination h
    exact Prod.ext rfl (Fin.ext (by exact_mod_cast this))
  have hu : ∀ ij, (Dl D hD).HasEigenvector (lam ij) (u ij) := by
    intro ij
    refine ⟨Module.End.mem_eigenspace_iff.2 ?_, ?_⟩
    · rw [Dl_apply, Algebra.smul_def]
      have := eig_mul D hD (eig_pow D hD (eig_xi D hD) ij.2) (eig_pow D hD hy ij.1)
      simpa [u, lam, mul_one] using this
    · exact mul_ne_zero (pow_ne_zero _ xi_ne_zero) (pow_ne_zero _ hy0)
  have hli := Module.End.eigenvectors_linearIndependent' (Dl D hD) lam hlam u hu
  have hzero := Fintype.linearIndependent_iff.1 hli (fun ij => (p ij.1).coeff ij.2) (by
    rw [Fintype.sum_prod_type]
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [algebraMap_eq_aeval_xi, aeval_eq_sum_range' (hdeg i), Finset.sum_mul,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [u, Algebra.smul_def, mul_assoc])
  apply hp0
  ext k
  by_cases hk : k < Dg
  · simpa using hzero (i0, ⟨k, hk⟩)
  · rw [coeff_eq_zero_of_natDegree_lt (by have := hdeg i0; omega)]; simp

theorem eig_inv {μ : ℂ} {y : F} (hy0 : y ≠ 0) (hy : D y = algebraMap ℂ F μ * y) :
    D y⁻¹ = algebraMap ℂ F (-μ) * y⁻¹ := by
  rw [Derivation.leibniz_inv, hy, smul_eq_mul, map_neg]
  field_simp

theorem eig_zpow {μ : ℂ} {y : F} (hy0 : y ≠ 0) (hy : D y = algebraMap ℂ F μ * y) (t : ℤ) :
    D (y ^ t) = algebraMap ℂ F (t * μ) * y ^ t := by
  rcases t with k | k
  · simpa using eig_pow D hD hy k
  · rw [zpow_negSucc, eig_inv D hD (pow_ne_zero _ hy0) (eig_pow D hD hy (k + 1))]
    congr 2
    push_cast [Int.negSucc_eq]
    ring

theorem pow_mem_W {y : F} {N : ℕ} (hy : y ∈ W N) (k : ℕ) : ∃ M, y ^ k ∈ W M := by
  induction k with
  | zero =>
    obtain ⟨M, hM⟩ := B_sub_W (F := F) 1
    exact ⟨M, by simpa using hM⟩
  | succ k ih =>
    obtain ⟨M, hM⟩ := ih
    exact ⟨M + N, by rw [pow_succ]; exact W_mul hM hy⟩

include hram in
/-- **Main algebraic theorem.** -/
theorem exists_kummer : ∃ (d : ℕ) (s : F), 0 < d ∧ s ^ d = ξ ∧
    IntermediateField.adjoin (RatFunc ℂ) {s} = ⊤ := by
  classical
  set n := Module.finrank (RatFunc ℂ) F
  let Λ : Set ℂ := {μ | ∃ y : F, y ≠ 0 ∧ (∃ N, y ∈ W N) ∧ D y = algebraMap ℂ F μ * y}
  have hint : ∀ m : ℤ, (m : ℂ) ∈ Λ := by
    intro m
    rcases m with k | k
    · obtain ⟨M, hM⟩ := pow_mem_W D hD (xi_mem_W (F := F)) k
      exact ⟨ξ ^ k, pow_ne_zero _ xi_ne_zero, ⟨M, hM⟩, by
        simpa using eig_pow D hD (eig_xi D hD) k⟩
    · obtain ⟨M, hM⟩ := pow_mem_W D hD (xi_inv_mem_W (F := F)) (k + 1)
      exact ⟨ξ⁻¹ ^ (k + 1), pow_ne_zero _ (inv_ne_zero xi_ne_zero), ⟨M, hM⟩, by
        rw [eig_pow D hD (eig_xi_inv D hD) (k + 1)]; push_cast [Int.negSucc_eq]; ring_nf⟩
  have hadd : ∀ μ ∈ Λ, ∀ ν ∈ Λ, μ + ν ∈ Λ := by
    rintro μ ⟨y, hy0, ⟨N, hN⟩, hy⟩ ν ⟨z, hz0, ⟨M, hM⟩, hz⟩
    exact ⟨y * z, mul_ne_zero hy0 hz0, ⟨N + M, W_mul hN hM⟩, eig_mul D hD hy hz⟩
  have hrat : ∀ μ ∈ Λ, ∃ m : ℤ, (n.factorial : ℂ) * μ = m := by
    rintro μ ⟨y, hy0, -, hy⟩
    obtain ⟨k, hk1, hkn, m, hm⟩ := eig_rational D hD hy0 hy
    obtain ⟨t, ht⟩ := Nat.dvd_factorial hk1 hkn
    exact ⟨t * m, by rw [ht]; push_cast; rw [← hm]; ring⟩
  have hneg : ∀ μ ∈ Λ, -μ ∈ Λ := by
    rintro μ ⟨y, hy0, ⟨N, hN⟩, hy⟩
    obtain ⟨k, hk1, -, m, hm⟩ := eig_rational D hD hy0 hy
    obtain ⟨M, hM⟩ := pow_mem_W D hD hN (k - 1)
    obtain ⟨z, hz0, ⟨M', hM'⟩, hz⟩ := hint (-m)
    refine ⟨y ^ (k - 1) * z, mul_ne_zero (pow_ne_zero _ hy0) hz0, ⟨M + M', W_mul hM hM'⟩, ?_⟩
    rw [eig_mul D hD (eig_pow D hD hy (k - 1)) hz]
    congr 2
    push_cast [Nat.cast_sub hk1, ← hm]
    ring
  let S : AddSubgroup ℤ :=
    { carrier := {m | (m : ℂ) / n.factorial ∈ Λ}
      zero_mem' := by simpa using hint 0
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Int.cast_add, add_div] at ha hb ⊢
        exact hadd _ ha _ hb
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, Int.cast_neg, neg_div] at ha ⊢
        exact hneg _ ha }
  have hfac0 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hnS : (n.factorial : ℤ) ∈ S := by
    change ((n.factorial : ℤ) : ℂ) / n.factorial ∈ Λ
    rw [Int.cast_natCast, div_self hfac0]; simpa using hint 1
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic S
  rw [← AddSubgroup.zmultiples_eq_closure] at ha
  have hmemS : ∀ m : ℤ, m ∈ S ↔ ∃ t : ℤ, t * a = m := by
    intro m; rw [ha, AddSubgroup.mem_zmultiples_iff]; simp
  obtain ⟨t0, ht0⟩ := (hmemS _).1 hnS
  have ha0 : a ≠ 0 := by
    rintro rfl; simp at ht0; exact (Nat.factorial_pos n).ne' (by exact_mod_cast ht0.symm)
  obtain ⟨b, hb0, hmemS'⟩ : ∃ b : ℤ, 0 < b ∧ ∀ m, m ∈ S ↔ ∃ t : ℤ, t * b = m := by
    rcases lt_or_gt_of_ne ha0 with h | h
    · refine ⟨-a, by omega, fun m => ?_⟩
      rw [hmemS]
      constructor <;> rintro ⟨t, rfl⟩ <;> exact ⟨-t, by ring⟩
    · exact ⟨a, h, hmemS⟩
  set g : ℕ := b.toNat
  have hgb : (g : ℤ) = b := Int.toNat_of_nonneg hb0.le
  have hgbC : (b : ℂ) = (g : ℂ) := by rw [← hgb, Int.cast_natCast]
  have hgS : (g : ℤ) ∈ S := by rw [hgb]; exact (hmemS' b).2 ⟨1, one_mul b⟩
  have hg0 : 0 < g := by omega
  obtain ⟨t1, ht1⟩ := (hmemS' _).1 hnS
  have hgdvd : g ∣ n.factorial := by
    have : (g : ℤ) ∣ n.factorial := by rw [← ht1, hgb]; exact Dvd.intro_left t1 rfl
    exact_mod_cast this
  obtain ⟨d, hd⟩ := hgdvd
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, mul_zero] at hd; exact absurd hd (Nat.factorial_pos n).ne'
    · exact h
  set δ : ℂ := (g : ℂ) / n.factorial
  have hδΛ : δ ∈ Λ := by
    have := hgS; change ((g : ℤ) : ℂ) / n.factorial ∈ Λ at this; simpa [δ] using this
  have hdδ : (d : ℂ) * δ = 1 := by
    have h1 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hg0.ne'
    have h2 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd0.ne'
    simp only [δ]; rw [hd]; push_cast
    field_simp
  have hΛ : ∀ μ ∈ Λ, ∃ t : ℤ, μ = t * δ := by
    intro μ hμ
    obtain ⟨m, hm⟩ := hrat μ hμ
    have hmS : m ∈ S := by
      change (m : ℂ) / n.factorial ∈ Λ
      rw [← hm, mul_div_cancel_left₀ _ hfac0]; exact hμ
    obtain ⟨t, rfl⟩ := (hmemS' m).1 hmS
    refine ⟨t, ?_⟩
    rw [← mul_div_cancel_left₀ μ hfac0, hm]
    push_cast
    rw [hgbC]
    simp only [δ]
    ring
  -- the generator
  obtain ⟨s₀, hs₀0, ⟨N₀, hN₀⟩, hs₀⟩ := hδΛ
  have hs₀d : D (s₀ ^ d) = algebraMap ℂ F 1 * s₀ ^ d := by
    rw [eig_pow D hD hs₀ d, hdδ]
  obtain ⟨c, hc⟩ := eig_proportional D hD hram hs₀d (eig_xi D hD) xi_ne_zero
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hc
    exact pow_ne_zero d hs₀0 hc
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ hd0
  have hγ0 : γ ≠ 0 := by rintro rfl; rw [zero_pow hd0.ne'] at hγ; exact inv_ne_zero hc0 hγ.symm
  set s := algebraMap ℂ F γ * s₀ with hsdef
  have hs0 : s ≠ 0 := mul_ne_zero ((map_ne_zero_iff _ (algebraMap ℂ F).injective).2 hγ0) hs₀0
  have hs : D s = algebraMap ℂ F δ * s := by
    rw [hsdef, Derivation.leibniz, hs₀, D_const D hD, smul_eq_mul, smul_eq_mul]; ring
  have hsd : s ^ d = ξ := by
    rw [hsdef, mul_pow, hc, ← map_pow, hγ, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one,
      one_mul]
  refine ⟨d, s, hd0, hsd, ?_⟩
  set E := IntermediateField.adjoin (RatFunc ℂ) {s}
  have hsE : s ∈ E := IntermediateField.mem_adjoin_simple_self _ s
  have hconstE : ∀ c : ℂ, algebraMap ℂ F c ∈ E := by
    intro c
    rw [← algebraMap_ratFunc_const F c]
    exact E.algebraMap_mem _
  have hEig : ∀ y ∈ Eig D, y ∈ E := by
    rintro y ⟨⟨N, hN⟩, μ, hy⟩
    rcases eq_or_ne y 0 with rfl | hy0
    · exact E.zero_mem
    obtain ⟨t, rfl⟩ := hΛ μ ⟨y, hy0, ⟨N, hN⟩, hy⟩
    obtain ⟨c', hc'⟩ := eig_proportional D hD hram hy (eig_zpow D hD hs0 hs t) (zpow_ne_zero t hs0)
    rw [hc']
    exact E.mul_mem (hconstE c') (zpow_mem hsE t)
  have hspan : ∀ x ∈ Submodule.span ℂ (Eig D), x ∈ E := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hEig x hx
    | zero => exact E.zero_mem
    | add x y _ _ hx hy => exact E.add_mem hx hy
    | smul c x _ hx => rw [Algebra.smul_def]; exact E.mul_mem (hconstE c) hx
  have hB : ∀ b : ringOfIntegers ℂ F, (b : F) ∈ E := by
    intro b
    obtain ⟨N, hN⟩ := B_sub_W b
    exact hspan _ (W_le_span_Eig D hD hram N hN)
  rw [eq_top_iff]
  intro x _
  obtain ⟨b1, b2, -, rfl⟩ := IsFractionRing.div_surjective (A := ringOfIntegers ℂ F) x
  exact E.div_mem (hB b1) (hB b2)

end DC1.CoverGmAux
