import DC1.Aprime.Shift

/-!
# Node T4 of `DC1/Aprime/PLAN.md`: K4 (`C:lem:K45`(1)) on `W = {L(1) : L ∈ I}`

If `P` (generator of a realised element) has lowest shift `-w` at `0` with `w ≥ 1`, then its
indicial polynomial `f` has degree `≥ w`. We use the set of orders at `0` of the nonzero
elements of `W` itself (no closure in `ℂ((t))` is needed).
-/

noncomputable section

namespace DC1.Aprime

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open DC1.Found
open scoped nonZeroDivisors RatFunc

attribute [local instance 10000] ringD

/-! ## The action on `ℂ(t)` of coefficients, `∂`, and of `A` -/

theorem act_coeff (c g : Kt) : act (normalCoefficient oreD c) g = c * g := by
  simp [act, mulOp]

theorem act_dR (g : Kt) : act dR g = dKt g := by
  simp [act, dR]

theorem act_jA_poly (a : A) : ∀ p : ℂ[X], ∃ p' : ℂ[X],
    act (jA a) (algebraMap ℂ[X] Kt p) = algebraMap ℂ[X] Kt p' := by
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ _ a
  induction u using FreeAlgebra.induction with
  | grade0 c =>
    intro p
    refine ⟨Polynomial.C c * p, ?_⟩
    rw [AlgHom.commutes, jA_algebraMap, act_coeff, IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt,
      ← map_mul]
    rfl
  | grade1 i =>
    intro p
    rcases i with i | i <;> fin_cases i
    · refine ⟨Polynomial.X * p, ?_⟩
      change act (jA tA) _ = _
      rw [jA_tA, tR, act_coeff, ← map_mul]
    · refine ⟨derivative p, ?_⟩
      change act (jA dA) _ = _
      rw [jA_dA, act_dR, ← oreD_apply, oreD_algebraMap_poly]
  | mul x y hx hy =>
    intro p
    obtain ⟨p1, h1⟩ := hy p
    obtain ⟨p2, h2⟩ := hx p1
    refine ⟨p2, ?_⟩
    simp only [map_mul, Module.End.mul_apply]
    rw [h1, h2]
  | add x y hx hy =>
    intro p
    obtain ⟨p1, h1⟩ := hx p
    obtain ⟨p2, h2⟩ := hy p
    refine ⟨p1 + p2, ?_⟩
    simp only [map_add, LinearMap.add_apply]
    rw [h1, h2]

/-! ## Vanishing of low Laurent coefficients -/

/-- All Laurent coefficients below `B` vanish. -/
def Van (B : ℤ) (g : Kt) : Prop := ∀ n < B, coeff0 g n = 0

theorem van_zero (B : ℤ) : Van B 0 := fun n _ => coeff0_zero n

theorem van_add {B : ℤ} {f g : Kt} (hf : Van B f) (hg : Van B g) : Van B (f + g) := fun n hn => by
  rw [coeff0_eq, map_add, HahnSeries.coeff_add, ← coeff0_eq, ← coeff0_eq, hf n hn, hg n hn,
    add_zero]

theorem van_smul {B : ℤ} {g : Kt} (hg : Van B g) (c : ℂ) : Van B (c • g) := fun n hn => by
  rw [Algebra.smul_def, coeff0_eq, map_mul, IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Φ_poly,
    ← Polynomial.C_eq_algebraMap, ← monomial_zero_left, Φ_monomial, Nat.cast_zero,
    HahnSeries.coeff_single_mul, ← coeff0_eq, sub_zero, hg n hn, mul_zero]

theorem van_mono {B B' : ℤ} {g : Kt} (hg : Van B g) (h : B' ≤ B) : Van B' g :=
  fun n hn => hg n (lt_of_lt_of_le hn h)

theorem van_poly (p : ℂ[X]) : Van 0 (algebraMap ℂ[X] Kt p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact van_add hp hq
  | monomial k c =>
    intro n hn
    rw [coeff0_eq, Φ_poly, Φ_monomial, HahnSeries.coeff_single, if_neg (by omega)]

theorem order_ge_of_van {B : ℤ} {g : Kt} (hg : Van B g) (h0 : g ≠ 0) : B ≤ ord0 g := by
  by_contra h
  push_neg at h
  have := hg _ h
  rw [coeff0_eq] at this
  exact Φ_ne_zero h0 (HahnSeries.coeff_order_eq_zero.mp this)

open Classical in
theorem van_act {L : Rt} {B : ℤ} {g : Kt} (hg : Van B g) :
    Van (B + if L = 0 then 0 else lowShift L) (act L g) := by
  by_cases hL : L = 0
  · subst hL; rw [map_zero]; exact van_zero _
  rw [if_neg hL]
  exact (act_low (lowShift_spec hL) hg).1

/-! ## `W` is `P`-stable; bounds on its orders -/

section

variable (y : CElt) (hy : y.Realised)

theorem act_mem_Wsp {Pt : Rt} (hP : ιR Pt = y.P) {g : Kt} (hg : g ∈ Wsp y.I) :
    act Pt g ∈ Wsp y.I := by
  unfold Wsp at *
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨L, hL, rfl⟩ := hf
    apply Submodule.subset_span
    refine ⟨Pt * L, ?_, ?_⟩
    · rw [map_mul, hP]; exact y.P_mem _ hL
    · rw [map_mul, Module.End.mul_apply]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf => rw [map_smul]; exact Submodule.smul_mem _ c hf

include hy in
theorem Wsp_bdd : ∃ B : ℤ, ∀ g ∈ Wsp y.I, Van B g := by
  classical
  obtain ⟨S, hSfin, hS⟩ := Submodule.fg_def.mp y.frac.1
  have hSR : ∀ x ∈ S, ∃ L : Rt, ιR L = x := fun x hx =>
    hy.1 x (hS ▸ Submodule.subset_span hx)
  choose! Lx hLx using hSR
  set v : 𝒟 → ℤ := fun x => if Lx x = 0 then 0 else lowShift (Lx x)
  set B : ℤ := -(∑ x ∈ hSfin.toFinset, |v x|)
  -- the right submodule of elements all of whose operators send polynomials to `Van B`
  let G : Submodule Aᵐᵒᵖ 𝒟 :=
    { carrier := {z | ∃ L : Rt, ιR L = z ∧ ∀ p : ℂ[X], Van B (act L (algebraMap ℂ[X] Kt p))}
      add_mem' := by
        rintro _ _ ⟨L1, rfl, h1⟩ ⟨L2, rfl, h2⟩
        exact ⟨L1 + L2, map_add _ _ _, fun p => by rw [map_add, LinearMap.add_apply]; exact van_add (h1 p) (h2 p)⟩
      zero_mem' := ⟨0, map_zero _, fun p => by rw [map_zero]; exact van_zero B⟩
      smul_mem' := by
        rintro c _ ⟨L, rfl, h⟩
        refine ⟨L * jA c.unop, ?_, fun p => ?_⟩
        · rw [map_mul, ιR_jA]; rfl
        · obtain ⟨p', hp'⟩ := act_jA_poly c.unop p
          rw [map_mul, Module.End.mul_apply, hp']; exact h p' }
  have hIG : y.I ≤ G := by
    rw [← hS, Submodule.span_le]
    intro x hx
    refine ⟨Lx x, hLx x hx, fun p => ?_⟩
    have h1 := van_act (L := Lx x) (van_poly p)
    refine van_mono h1 ?_
    rw [zero_add]
    have h3 := Finset.single_le_sum (f := fun x => |v x|) (fun _ _ => abs_nonneg _)
      (hSfin.mem_toFinset.mpr hx)
    have h4 := neg_abs_le (v x)
    show B ≤ v x
    simp only [B] at h3 ⊢
    linarith
  refine ⟨B, fun g hg => ?_⟩
  unfold Wsp at hg
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨L, hL, rfl⟩ := hf
    obtain ⟨L', hL', h⟩ := hIG hL
    rw [ιR_injective' hL'] at h
    have := h 1
    rwa [map_one] at this
  | zero => exact van_zero B
  | add f g _ _ hf hg => exact van_add hf hg
  | smul c f _ hf => exact van_smul hf c

include hy in
theorem Wsp_large : ∃ K : ℤ, ∀ k ≥ K, ∃ g ∈ Wsp y.I, g ≠ 0 ∧ ord0 g = k := by
  obtain ⟨_, p, hp, hpI⟩ := hy
  have hp' := algebraMap_ne_zero hp
  refine ⟨ord0 (algebraMap ℂ[X] Kt p), fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = ord0 (algebraMap ℂ[X] Kt p) + m :=
    ⟨(k - ord0 (algebraMap ℂ[X] Kt p)).toNat, by omega⟩
  have hX : algebraMap ℂ[X] Kt (Polynomial.X ^ m) ≠ 0 := algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
  refine ⟨algebraMap ℂ[X] Kt (p * Polynomial.X ^ m), ?_, ?_, ?_⟩
  · apply Submodule.subset_span
    refine ⟨normalCoefficient oreD (algebraMap ℂ[X] Kt (p * Polynomial.X ^ m)), ?_, ?_⟩
    · have := y.I.smul_mem (MulOpposite.op (tA ^ m)) hpI
      rw [op_smul_def, ← ιR_jA, ← map_mul, map_pow, jA_tA, tR, ← map_pow, ← map_mul,
        ← map_pow, ← map_mul] at this
      exact this
    · rw [act_coeff, mul_one]
  · rw [map_mul]; exact mul_ne_zero hp' hX
  · rw [map_mul, ord0_mul hp' hX, map_pow, ord0_pow (algebraMap_ne_zero X_ne_zero), ord0_X,
      mul_one]

end

/-! ## K4 -/

theorem K4 (y : CElt) (hy : y.Realised) (Pt : Rt) (hP : ιR Pt = y.P) {w : ℤ} (hw : 1 ≤ w)
    (h : HasLowestShift Pt (-w)) : w ≤ (shiftPoly Pt (-w)).natDegree := by
  classical
  set f := shiftPoly Pt (-w)
  -- the set of orders
  let Λ : Set ℤ := {k | ∃ g ∈ Wsp y.I, g ≠ 0 ∧ ord0 g = k}
  obtain ⟨B, hB⟩ := Wsp_bdd y hy
  obtain ⟨K, hK⟩ := Wsp_large y hy
  have hΛB : ∀ k ∈ Λ, B ≤ k := by
    rintro k ⟨g, hg, h0, rfl⟩; exact order_ge_of_van (hB g hg) h0
  -- the shift step
  have hstep : ∀ μ ∈ Λ, f.eval (μ : ℂ) ≠ 0 → μ - w ∈ Λ := by
    rintro μ ⟨g, hg, h0, rfl⟩ hf
    have hv : Van (ord0 g) g := fun n hn => by
      rw [coeff0_eq]; exact HahnSeries.coeff_eq_zero_of_lt_order hn
    have hcg : coeff0 g (ord0 g) ≠ 0 := by
      rw [coeff0_eq]; exact (HahnSeries.coeff_order_eq_zero.not).mpr (Φ_ne_zero h0)
    obtain ⟨h1, h2⟩ := act_low h hv
    have hne : coeff0 (act Pt g) (ord0 g + -w) ≠ 0 := by rw [h2]; exact mul_ne_zero hf hcg
    have hPg : act Pt g ≠ 0 := by intro h3; rw [h3, coeff0_zero] at hne; exact hne rfl
    refine ⟨act Pt g, act_mem_Wsp y hP hg, hPg, le_antisymm ?_ ?_⟩
    · rw [coeff0_eq] at hne
      have := HahnSeries.order_le_of_coeff_ne_zero hne
      rw [ord0_eq]; omega
    · have := order_ge_of_van (B := ord0 g + -w) h1 hPg
      omega
  -- least element in each class
  have hleast : ∀ r : ℕ, r < w.toNat → ∃ n ∈ Λ, n % w = r ∧ ∀ k ∈ Λ, k % w = r → n ≤ k := by
    intro r hr
    have hne : ∃ k ∈ Λ, k % w = r := by
      refine ⟨r + w * |K|, hK _ ?_, ?_⟩
      · nlinarith [abs_nonneg K, le_abs_self K]
      · rw [Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
    obtain ⟨k0, hk0Λ, hk0r⟩ := hne
    have hbdd : BddBelow {k | k ∈ Λ ∧ k % w = r} := ⟨B, fun k hk => hΛB k hk.1⟩
    obtain ⟨n, ⟨hnΛ, hnr⟩, hmin⟩ := Int.exists_least_of_bdd
      (P := fun k => k ∈ Λ ∧ k % w = r) ⟨B, fun k hk => hΛB k hk.1⟩ ⟨k0, hk0Λ, hk0r⟩
    exact ⟨n, hnΛ, hnr, fun k hk hkr => hmin k ⟨hk, hkr⟩⟩
  choose! nr hnrΛ hnrr hnrmin using hleast
  have hroot : ∀ r < w.toNat, f.IsRoot (nr r : ℂ) := by
    intro r hr
    by_contra hf
    have := hstep _ (hnrΛ r hr) hf
    have h2 := hnrmin r hr _ this (by rw [Int.sub_emod, Int.emod_self, sub_zero,
      Int.emod_emod_of_dvd _ (dvd_refl w), hnrr r hr])
    omega
  have hf0 : f ≠ 0 := h.1
  have hinj : Set.InjOn (fun r : ℕ => ((nr r : ℤ) : ℂ)) (Finset.range w.toNat) := by
    intro r1 hr1 r2 hr2 he
    simp only [Finset.coe_range, Set.mem_Iio] at hr1 hr2
    simp only at he
    have : nr r1 = nr r2 := by exact_mod_cast he
    have := congrArg (· % w) this
    simp only [hnrr r1 hr1, hnrr r2 hr2] at this
    exact_mod_cast this
  have hsub : (Finset.range w.toNat).image (fun r : ℕ => ((nr r : ℤ) : ℂ)) ⊆ f.roots.toFinset := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, mem_roots hf0]
    exact hroot r (Finset.mem_range.mp hr)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
  have := (Multiset.toFinset_card_le f.roots).trans (card_roots' f)
  omega

end DC1.Aprime
