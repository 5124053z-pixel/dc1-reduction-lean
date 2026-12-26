import Mathlib

/-!
# An elementary Riemann–Hurwitz for rational functions on `ℙ¹` (step 3 of N5)

`R = A/B` (coprime, not constant) unramified over `ℂ*` — the finite fibres over `c ≠ 0` are
reduced, and at `∞` (when `deg A = deg B`) `deg (A - c_∞ B) = n - 1` — is `c μ^d` with `μ`
Möbius. Proof: `W = A'B - AB'` vanishes only at roots of `AB`, with multiplicity `m - 1` at a root
of multiplicity `m`, so `deg W = (deg A - #roots A) + (deg B - #roots B)`; comparing with the
leading coefficient of `W` gives `#roots A + #roots B ≤ 2`.
-/

noncomputable section

namespace DC1.H1F

open Polynomial

/-- The Wronskian `A'B - AB'`. -/
def wr (A B : ℂ[X]) : ℂ[X] := derivative A * B - A * derivative B

theorem coeff_dmul (A B : ℂ[X]) (hab : 1 ≤ A.natDegree + B.natDegree) :
    (derivative A * B).natDegree ≤ A.natDegree + B.natDegree - 1 ∧
      (derivative A * B).coeff (A.natDegree + B.natDegree - 1) =
        A.leadingCoeff * B.leadingCoeff * (A.natDegree : ℂ) := by
  rcases Nat.eq_zero_or_pos A.natDegree with h0 | hpos
  · have : derivative A = 0 := derivative_eq_zero.mpr h0
    rw [this, zero_mul, h0]; simp
  · obtain ⟨k, hk⟩ : ∃ k, A.natDegree = k + 1 := ⟨A.natDegree - 1, by omega⟩
    have he : A.natDegree + B.natDegree - 1 = k + B.natDegree := by omega
    have hd : (derivative A).natDegree ≤ k := by
      have := natDegree_derivative_le A; omega
    rw [he]
    refine ⟨natDegree_mul_le_of_le hd le_rfl, ?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le hd le_rfl, coeff_derivative, leadingCoeff, leadingCoeff,
      hk]
    push_cast; ring

theorem natDegree_wr {A B : ℂ[X]} (hA : A ≠ 0) (hB : B ≠ 0) (hab : A.natDegree ≠ B.natDegree) :
    wr A B ≠ 0 ∧ (wr A B).natDegree = A.natDegree + B.natDegree - 1 := by
  have h1 : 1 ≤ A.natDegree + B.natDegree := by omega
  obtain ⟨d1, c1⟩ := coeff_dmul A B h1
  obtain ⟨d2, c2⟩ := coeff_dmul B A (by omega)
  rw [add_comm B.natDegree] at d2 c2
  have hc : (wr A B).coeff (A.natDegree + B.natDegree - 1) ≠ 0 := by
    rw [wr, coeff_sub, c1, mul_comm A, c2]
    have : A.leadingCoeff * B.leadingCoeff * ((A.natDegree : ℂ) - B.natDegree) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hA) (leadingCoeff_ne_zero.mpr hB))
        (sub_ne_zero.mpr (by exact_mod_cast hab))
    intro h; apply this; linear_combination h
  have h0 : wr A B ≠ 0 := fun h => hc (by rw [h, coeff_zero])
  refine ⟨h0, le_antisymm ?_ (le_natDegree_of_ne_zero hc)⟩
  rw [wr, mul_comm A]
  exact (natDegree_sub_le _ _).trans (max_le d1 d2)

theorem wr_sub (A B : ℂ[X]) (c : ℂ) : wr (A - C c * B) B = wr A B := by
  simp only [wr, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add]; ring

theorem wr_swap (A B : ℂ[X]) : wr B A = -wr A B := by simp only [wr]; ring

theorem rootMultiplicity_wr {A B : ℂ[X]} (hA : A ≠ 0) {r : ℂ} (hAr : A.eval r = 0)
    (hBr : B.eval r ≠ 0) : rootMultiplicity r (wr A B) = rootMultiplicity r A - 1 := by
  obtain ⟨A₁, hA₁, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A hA r
  have hm : 0 < rootMultiplicity r A := (rootMultiplicity_pos hA).mpr hAr
  obtain ⟨k, hk⟩ : ∃ k, rootMultiplicity r A = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm).symm⟩
  rw [hk] at hA₁
  have hA₁r : A₁.eval r ≠ 0 := fun h => hnd (dvd_iff_isRoot.mpr h)
  set V := C ((k + 1 : ℕ) : ℂ) * A₁ * B + (X - C r) * (derivative A₁ * B - A₁ * derivative B)
  have hW : wr A B = (X - C r) ^ k * V := by
    rw [wr, hA₁, derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel]
    simp only [V, pow_succ]; ring
  have hV : V.eval r ≠ 0 := by
    simp only [V, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) hA₁r) hBr
  have hV0 : V ≠ 0 := fun h => hV (by rw [h, eval_zero])
  rw [hW, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero r)) hV0),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hV, hk]
  rfl

theorem no_common_root {A B : ℂ[X]} (hcop : IsCoprime A B) {r : ℂ} (hA : A.eval r = 0)
    (hB : B.eval r = 0) : False := by
  obtain ⟨u, v, huv⟩ := hcop
  have := congrArg (eval r) huv
  rw [eval_add, eval_mul, eval_mul, hA, hB, mul_zero, mul_zero, add_zero, eval_one] at this
  exact zero_ne_one this

theorem wr_root {A B : ℂ[X]}
    (hU : ∀ r c : ℂ, c ≠ 0 → (A - C c * B).eval r = 0 → (derivative (A - C c * B)).eval r ≠ 0)
    {r : ℂ} (hW : (wr A B).eval r = 0) : A.eval r = 0 ∨ B.eval r = 0 := by
  by_contra h
  push Not at h
  obtain ⟨hA, hB⟩ := h
  apply hU r (A.eval r / B.eval r) (div_ne_zero hA hB)
  · rw [eval_sub, eval_mul, eval_C, div_mul_cancel₀ _ hB, sub_self]
  · rw [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add, eval_sub, eval_mul,
      eval_C]
    rw [wr, eval_sub, eval_mul, eval_mul] at hW
    rw [show eval r (derivative A) - eval r A / eval r B * eval r (derivative B) =
      (eval r (derivative A) * eval r B - eval r A * eval r (derivative B)) / eval r B by
        field_simp, hW, zero_div]

theorem sum_mult_sub (P : ℂ[X]) (hP : P ≠ 0) :
    (∑ r ∈ P.roots.toFinset, (rootMultiplicity r P - 1)) + P.roots.toFinset.card = P.natDegree := by
  classical
  have h1 : ∑ r ∈ P.roots.toFinset, rootMultiplicity r P = P.natDegree := by
    rw [← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.sum_count_eq_card (s := P.roots.toFinset)
      (fun a ha => Multiset.mem_toFinset.mpr ha)]
    exact Finset.sum_congr rfl fun r _ => (count_roots P).symm
  rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← h1]
  refine Finset.sum_congr rfl fun r hr => ?_
  have : 0 < rootMultiplicity r P := (rootMultiplicity_pos hP).mpr
    ((mem_roots hP).mp (Multiset.mem_toFinset.mp hr))
  omega

theorem natDegree_wr_eq {A B : ℂ[X]} (hcop : IsCoprime A B) (hA : A ≠ 0) (hB : B ≠ 0)
    (hW0 : wr A B ≠ 0)
    (hU : ∀ r c : ℂ, c ≠ 0 → (A - C c * B).eval r = 0 → (derivative (A - C c * B)).eval r ≠ 0) :
    (wr A B).natDegree + A.roots.toFinset.card + B.roots.toFinset.card =
      A.natDegree + B.natDegree := by
  classical
  have hsum : (wr A B).natDegree = ∑ r ∈ A.roots.toFinset ∪ B.roots.toFinset,
      (wr A B).roots.count r := by
    rw [← IsAlgClosed.card_roots_eq_natDegree]
    refine (Multiset.sum_count_eq_card fun r hr => ?_).symm
    have := wr_root hU ((mem_roots hW0).mp hr)
    rcases this with h | h
    · exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((mem_roots hA).mpr h))
    · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hB).mpr h))
  have hdisj : Disjoint A.roots.toFinset B.roots.toFinset := by
    rw [Finset.disjoint_left]
    intro r hrA hrB
    exact no_common_root hcop ((mem_roots hA).mp (Multiset.mem_toFinset.mp hrA))
      ((mem_roots hB).mp (Multiset.mem_toFinset.mp hrB))
  rw [Finset.sum_union hdisj] at hsum
  have eA : ∑ r ∈ A.roots.toFinset, (wr A B).roots.count r =
      ∑ r ∈ A.roots.toFinset, (rootMultiplicity r A - 1) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hAr := (mem_roots hA).mp (Multiset.mem_toFinset.mp hr)
    rw [count_roots, rootMultiplicity_wr hA hAr (fun hBr => no_common_root hcop hAr hBr)]
  have eB : ∑ r ∈ B.roots.toFinset, (wr A B).roots.count r =
      ∑ r ∈ B.roots.toFinset, (rootMultiplicity r B - 1) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hBr := (mem_roots hB).mp (Multiset.mem_toFinset.mp hr)
    rw [count_roots, ← rootMultiplicity_wr hB hBr (fun hAr => no_common_root hcop hAr hBr),
      wr_swap, ← count_roots, ← count_roots, roots_neg]
  have sA := sum_mult_sub A hA
  have sB := sum_mult_sub B hB
  rw [eA, eB] at hsum
  omega

theorem eq_pow_of_card_one {P : ℂ[X]} (hP : P ≠ 0) (h : P.roots.toFinset.card = 1) :
    ∃ r : ℂ, P = C P.leadingCoeff * (X - C r) ^ P.natDegree := by
  classical
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h
  refine ⟨r, ?_⟩
  have hrep : P.roots = Multiset.replicate P.natDegree r := by
    rw [Multiset.eq_replicate]
    refine ⟨IsAlgClosed.card_roots_eq_natDegree, fun b hb => ?_⟩
    have : b ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr hb
    rw [hr] at this; exact Finset.mem_singleton.mp this
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) IsAlgClosed.card_roots_eq_natDegree]
  rw [hrep, Multiset.map_replicate, Multiset.prod_replicate]

theorem card_roots_pos {P : ℂ[X]} (hP : 1 ≤ P.natDegree) : 1 ≤ P.roots.toFinset.card := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
    rw [degree_eq_natDegree hP0]; exact_mod_cast (by omega : P.natDegree ≠ 0))
  exact Finset.card_pos.mpr ⟨r, Multiset.mem_toFinset.mpr ((mem_roots hP0).mpr hr)⟩

theorem card_roots_zero {P : ℂ[X]} (hP : P.natDegree = 0) : P.roots.toFinset.card = 0 := by
  rw [eq_C_of_natDegree_eq_zero hP, roots_C]; rfl

theorem rh {A B : ℂ[X]} (hcop : IsCoprime A B) (hn : 1 ≤ max A.natDegree B.natDegree)
    (hU : ∀ r c : ℂ, c ≠ 0 → (A - C c * B).eval r = 0 → (derivative (A - C c * B)).eval r ≠ 0)
    (hUi : A.natDegree = B.natDegree →
      (A - C (A.leadingCoeff / B.leadingCoeff) * B).natDegree + 1 = A.natDegree) :
    ∃ (c : ℂ) (d : ℕ) (α β γ δ : ℂ), c ≠ 0 ∧ 0 < d ∧ α * δ - β * γ ≠ 0 ∧
      A * (C γ * X + C δ) ^ d = C c * (C α * X + C β) ^ d * B := by
  have hA : A ≠ 0 := by
    rintro rfl
    have hu : IsUnit B := isCoprime_zero_left.mp hcop
    have := natDegree_eq_zero_of_isUnit hu
    simp [this] at hn
  have hB : B ≠ 0 := by
    rintro rfl
    have hu : IsUnit A := isCoprime_zero_right.mp hcop
    have := natDegree_eq_zero_of_isUnit hu
    simp [this] at hn
  have hlA := leadingCoeff_ne_zero.mpr hA
  have hlB := leadingCoeff_ne_zero.mpr hB
  -- the count
  have hcount : A.roots.toFinset.card + B.roots.toFinset.card ≤ 2 ∧
      (A.natDegree ≠ B.natDegree → A.roots.toFinset.card + B.roots.toFinset.card = 1) := by
    by_cases hab : A.natDegree = B.natDegree
    · refine ⟨?_, fun h => absurd hab h⟩
      have hn' : 1 ≤ A.natDegree := by rw [← hab, max_self] at hn; exact hn
      set A₁ := A - C (A.leadingCoeff / B.leadingCoeff) * B
      have hd1 := hUi hab
      have hA₁ : A₁ ≠ 0 := by
        intro h0
        have : A = C (A.leadingCoeff / B.leadingCoeff) * B := sub_eq_zero.mp h0
        have hu : IsUnit B := by
          rw [this] at hcop
          exact (IsCoprime.isUnit_of_dvd' hcop (dvd_mul_left B _) dvd_rfl)
        have := natDegree_eq_zero_of_isUnit hu; omega
      obtain ⟨hW0, hWd⟩ := natDegree_wr hA₁ hB (by omega)
      rw [wr_sub] at hW0 hWd
      have := natDegree_wr_eq hcop hA hB hW0 hU
      omega
    · obtain ⟨hW0, hWd⟩ := natDegree_wr hA hB hab
      have := natDegree_wr_eq hcop hA hB hW0 hU
      have hcA : A.roots.toFinset.card ≤ A.natDegree :=
        (Multiset.toFinset_card_le _).trans IsAlgClosed.card_roots_eq_natDegree.le
      have hcB : B.roots.toFinset.card ≤ B.natDegree :=
        (Multiset.toFinset_card_le _).trans IsAlgClosed.card_roots_eq_natDegree.le
      have hpos : 1 ≤ A.roots.toFinset.card + B.roots.toFinset.card := by
        rcases le_max_iff.mp hn with h | h
        · have := card_roots_pos h; omega
        · have := card_roots_pos h; omega
      refine ⟨?_, fun _ => ?_⟩ <;> omega
  obtain ⟨hle, hne⟩ := hcount
  by_cases hab : A.natDegree = B.natDegree
  · have hn' : 1 ≤ A.natDegree := by rw [← hab, max_self] at hn; exact hn
    have h1 := card_roots_pos hn'
    have h2 := card_roots_pos (hab ▸ hn')
    obtain ⟨r, hr⟩ := eq_pow_of_card_one hA (by omega)
    obtain ⟨r', hr'⟩ := eq_pow_of_card_one hB (by omega)
    have hrr : r ≠ r' := by
      intro h; subst h
      apply no_common_root hcop (r := r)
      · rw [hr]; simp [zero_pow (by omega : A.natDegree ≠ 0)]
      · rw [hr']; simp [zero_pow (by omega : B.natDegree ≠ 0)]
    have hC : C (A.leadingCoeff / B.leadingCoeff) * C B.leadingCoeff = C A.leadingCoeff := by
      rw [← C_mul, div_mul_cancel₀ _ hlB]
    refine ⟨A.leadingCoeff / B.leadingCoeff, A.natDegree, 1, -r, 1, -r', div_ne_zero hlA hlB,
      hn', by intro h; apply hrr; linear_combination h, ?_⟩
    set a := A.leadingCoeff
    set b := B.leadingCoeff
    set n := A.natDegree
    rw [← hab] at hr'
    rw [hr, hr']
    simp only [map_one, one_mul, map_neg, ← sub_eq_add_neg]
    linear_combination (-((X - C r) ^ n * (X - C r') ^ n)) * hC
  · have h1 := hne hab
    have hC : C (A.leadingCoeff / B.leadingCoeff) * C B.leadingCoeff = C A.leadingCoeff := by
      rw [← C_mul, div_mul_cancel₀ _ hlB]
    rcases le_max_iff.mp hn with ha | hb
    · -- `B` constant, `A = c (X - r)^a`
      have hA1 := card_roots_pos ha
      have hB0 : B.natDegree = 0 := by
        by_contra h; have := card_roots_pos (by omega : 1 ≤ B.natDegree); omega
      obtain ⟨r, hr⟩ := eq_pow_of_card_one hA (by omega)
      have hBc : B = C B.leadingCoeff := by
        rw [eq_C_of_natDegree_eq_zero hB0]; simp [leadingCoeff, hB0]
      refine ⟨A.leadingCoeff / B.leadingCoeff, A.natDegree, 1, -r, 0, 1, div_ne_zero hlA hlB,
        ha, by norm_num, ?_⟩
      set a := A.leadingCoeff
      set b := B.leadingCoeff
      set n := A.natDegree
      rw [hr, hBc]
      simp only [map_one, one_mul, map_neg, ← sub_eq_add_neg, map_zero, zero_mul, zero_add,
        one_pow, mul_one]
      linear_combination (-((X - C r) ^ n)) * hC
    · -- `A` constant, `B = c (X - r)^b`
      have hB1 := card_roots_pos hb
      have hA0 : A.natDegree = 0 := by
        by_contra h; have := card_roots_pos (by omega : 1 ≤ A.natDegree); omega
      obtain ⟨r, hr⟩ := eq_pow_of_card_one hB (by omega)
      have hAc : A = C A.leadingCoeff := by
        rw [eq_C_of_natDegree_eq_zero hA0]; simp [leadingCoeff, hA0]
      refine ⟨A.leadingCoeff / B.leadingCoeff, B.natDegree, 0, 1, 1, -r, div_ne_zero hlA hlB,
        hb, by norm_num, ?_⟩
      set a := A.leadingCoeff
      set b := B.leadingCoeff
      set n := B.natDegree
      rw [hr, hAc]
      simp only [map_one, one_mul, map_neg, ← sub_eq_add_neg, map_zero, zero_mul, zero_add,
        one_pow, mul_one]
      linear_combination (-((X - C r) ^ n)) * hC

end DC1.H1F
