import DC1.Aprime.Shift
import DC1.Aprime.Symbol

/-!
# T5a: the first edge of the Newton polygon at `0` (Lemma 1′, §`ssec:edge`)

Points `(j, i)` with `coeff0 ℓ_j i ≠ 0`. With lowest shift `-w`, all points satisfy
`i ≥ j - w`, the vertex is `V* = (d, d - w)` (`d = deg shiftPoly`), and points with `j > d`
satisfy `i ≥ j - w + 1`. The first edge has the least slope `κ = Kq/q > 1` from `V*`
(`q = j₀ - d` for a point `j₀` realising it). With `Wq = (Kq - q) d + q w` the weight
`q i - Kq j` is `≥ -Wq` on all points, `> -Wq` for `j < d`, `= -Wq` at `V*`; the
`τ^{-Wq}` coefficient of `σ Pt` is `F₀(η)` with `F₀ = η^d · (unit at 0) · …`, `deg F₀ > d`.
-/

noncomputable section

namespace DC1.Aprime

open Polynomial HahnSeries DC1.Found Model

local notation "ι" => algebraMap ℂ[X] Kt

/-- The coefficient of `θ^m` of `shiftPoly` when no higher `c_j` survives. -/
theorem shiftPoly_coeff_of (L : Rt) (s : ℤ) (m : ℕ)
    (hm : ∀ j ∈ (coeffs L).support, m < j → coeff0 ((coeffs L).coeff j) (s + j) = 0) :
    (shiftPoly L s).coeff m =
      if m ∈ (coeffs L).support then coeff0 ((coeffs L).coeff m) (s + m) else 0 := by
  unfold shiftPoly
  rw [finsetSum_coeff]
  have hoff : ∀ j ∈ (coeffs L).support, j ≠ m →
      (C (coeff0 ((coeffs L).coeff j) (s + j)) * descPochhammer ℂ j).coeff m = 0 := by
    intro j hj hjm
    rcases lt_or_gt_of_ne hjm with hlt | hgt
    · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := descPochhammer ℂ j)
        (by rw [descPochhammer_natDegree]; exact hlt),
        mul_zero]
    · rw [hm j hj hgt, C_0, zero_mul, Polynomial.coeff_zero]
  split_ifs with hmem
  · rw [Finset.sum_eq_single m (fun j hj hjm => hoff j hj hjm) (fun h => absurd hmem h)]
    have hmon := monic_descPochhammer ℂ m
    rw [Monic, Polynomial.leadingCoeff, descPochhammer_natDegree] at hmon
    rw [coeff_C_mul, hmon, mul_one]
  · exact Finset.sum_eq_zero fun j hj => hoff j hj (fun h => hmem (h ▸ hj))

section Edge

variable {Pt : Rt} {w : ℤ} (h : HasLowestShift Pt (-w))

theorem c_zero_above : ∀ j ∈ (coeffs Pt).support, (shiftPoly Pt (-w)).natDegree < j →
    coeff0 ((coeffs Pt).coeff j) (-w + j) = 0 := by
  classical
  by_contra hc
  push Not at hc
  set S := (coeffs Pt).support.filter
    (fun j => (shiftPoly Pt (-w)).natDegree < j ∧ coeff0 ((coeffs Pt).coeff j) (-w + j) ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨j, hj, h1, h2⟩ := hc
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, h1, h2⟩⟩
  have hmax := Finset.max'_mem S hS
  rw [Finset.mem_filter] at hmax
  have hco := shiftPoly_coeff_of Pt (-w) (S.max' hS) (fun j hj hlt => by
    by_contra hne
    have : j ∈ S := Finset.mem_filter.mpr ⟨hj, by omega, hne⟩
    exact absurd (Finset.le_max' S j this) (not_le.mpr hlt))
  rw [ite_cond_eq_true _ _ (eq_true hmax.1)] at hco
  have : S.max' hS ≤ (shiftPoly Pt (-w)).natDegree :=
    le_natDegree_of_ne_zero (by rw [hco]; exact hmax.2.2)
  omega

include h in
theorem c_at_d : (shiftPoly Pt (-w)).natDegree ∈ (coeffs Pt).support ∧
    coeff0 ((coeffs Pt).coeff (shiftPoly Pt (-w)).natDegree)
      (-w + (shiftPoly Pt (-w)).natDegree) ≠ 0 := by
  have hco := shiftPoly_coeff_of Pt (-w) _ (fun j hj hlt => c_zero_above j hj hlt)
  have hne : (shiftPoly Pt (-w)).coeff (shiftPoly Pt (-w)).natDegree ≠ 0 :=
    leadingCoeff_ne_zero.mpr h.1
  rw [hco] at hne
  split_ifs at hne with hmem
  · exact ⟨hmem, hne⟩
  · exact absurd rfl hne

end Edge

theorem hat_coeff_eq {q : ℕ} (hq : 0 < q) (f : Kt) (m : ℤ) :
    (hat hq f).coeff m = algebraMap ℂ Kt (if (q : ℤ) ∣ m then coeff0 f (m / q) else 0) := by
  split_ifs with hd
  · obtain ⟨i, rfl⟩ := hd
    rw [hat_coeff_mul, Int.mul_ediv_cancel_left _ (by exact_mod_cast hq.ne')]
  · rw [hat_coeff_not hq f hd, map_zero]

theorem σ_coeff {q : ℕ} (hq : 0 < q) (Kq : ℤ) (L : Rt) (K : ℤ) :
    (σ hq Kq L).coeff K = ∑ j ∈ (coeffs L).support,
      (hat hq ((coeffs L).coeff j)).coeff (K + Kq * j) * (ι X) ^ j := by
  show (Polynomial.sum (coeffs L) fun j f => smono hq Kq j f).coeff K = _
  rw [Polynomial.sum, HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun j _ => smono_coeff j _ K

theorem coeff0_order_ne {f : Kt} (hf : f ≠ 0) : coeff0 f (ord0 f) ≠ 0 := by
  rw [coeff0_eq, ord0_eq]; exact fun h0 => Φ_ne_zero hf (HahnSeries.coeff_order_eq_zero.mp h0)

theorem coeff0_below {f : Kt} {i : ℤ} (hi : i < ord0 f) : coeff0 f i = 0 := by
  rw [coeff0_eq]; exact HahnSeries.coeff_eq_zero_of_lt_order hi

theorem ι_C (a : ℂ) : ι (C a) = algebraMap ℂ Kt a := by
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_eq]

/-- **T5a.** The first edge at `0`: slope `Kq/q > 1`, weight bound `-Wq`, edge polynomial
`F₀` with roots `0` and `α ≠ 0`, `d < deg F₀ ≤ n`, and convexity at `(n, ord₀ ℓ_n)`. -/
theorem first_edge {Pt : Rt} {w : ℤ} (hw : 1 ≤ w) (h : HasLowestShift Pt (-w))
    (hdw : w ≤ (shiftPoly Pt (-w)).natDegree)
    (hdn : (shiftPoly Pt (-w)).natDegree < ordR Pt) :
    ∃ (q : ℕ) (hq : 0 < q) (Kq : ℤ) (F₀ : ℂ[X]) (α : ℂ), (q : ℤ) < Kq ∧ F₀ ≠ 0 ∧ α ≠ 0 ∧
      F₀.IsRoot 0 ∧ F₀.IsRoot α ∧ (shiftPoly Pt (-w)).natDegree < F₀.natDegree ∧
      F₀.natDegree ≤ ordR Pt ∧
      VB (-((Kq - q) * (shiftPoly Pt (-w)).natDegree + q * w)) (σ hq Kq Pt) ∧
      VB (-((Kq - q) * (shiftPoly Pt (-w)).natDegree + q * w) + 1)
        (σ hq Kq Pt - single (-((Kq - q) * (shiftPoly Pt (-w)).natDegree + q * w)) (ι F₀)) ∧
      Kq * ((ordR Pt : ℤ) - (shiftPoly Pt (-w)).natDegree) ≤
        q * (ord0 (lead Pt) - (shiftPoly Pt (-w)).natDegree + w) := by
  classical
  set d := (shiftPoly Pt (-w)).natDegree with hd
  set n := ordR Pt with hn
  set L := coeffs Pt with hL
  have hL0 : L ≠ 0 := by
    intro h0; apply h.1; unfold shiftPoly; rw [← hL, h0]; simp
  have hnS : n ∈ L.support := natDegree_mem_support_of_nonzero hL0
  have hℓ : ∀ j ∈ L.support, L.coeff j ≠ 0 := fun j hj => mem_support_iff.mp hj
  obtain ⟨hdS, hcd⟩ := c_at_d h
  -- points to the right of `V*`
  have hright : ∀ j ∈ L.support, d < j → (j : ℤ) - w + 1 ≤ ord0 (L.coeff j) := by
    intro j hj hdj
    have h1 : -w + (j : ℤ) ≤ ord0 (L.coeff j) := le_ord0_coeff h (hℓ j hj)
    have h2 := c_zero_above j hj hdj
    rcases (show -w + (j : ℤ) < ord0 (L.coeff j) ∨ -w + j = ord0 (L.coeff j) by omega) with h3 | h3
    · omega
    · exact absurd (h3 ▸ h2) (coeff0_order_ne (hℓ j hj))
  set E := L.support.filter (fun j => d < j) with hE
  have hnE : n ∈ E := Finset.mem_filter.mpr ⟨hnS, hdn⟩
  obtain ⟨j₀, hj₀E, hmin⟩ := Finset.exists_min_image E
    (fun j => ((ord0 (L.coeff j) - d + w : ℤ) : ℚ) / ((j : ℚ) - d)) ⟨n, hnE⟩
  obtain ⟨hj₀S, hdj₀⟩ := Finset.mem_filter.mp hj₀E
  set q := j₀ - d with hqdef
  have hq : 0 < q := by omega
  set Kq : ℤ := ord0 (L.coeff j₀) - d + w with hKq
  have he : (q : ℤ) < Kq := by
    have := hright j₀ hj₀S hdj₀
    rw [hqdef, Nat.cast_sub hdj₀.le]; omega
  have hslope : ∀ j ∈ E, Kq * ((j : ℤ) - d) ≤ q * (ord0 (L.coeff j) - d + w) := by
    intro j hj
    have hdj := (Finset.mem_filter.mp hj).2
    have h1 := hmin j hj
    have hq' : (0 : ℚ) < (j₀ : ℚ) - d := by
      have : (d : ℚ) < j₀ := by exact_mod_cast hdj₀
      linarith
    have hj' : (0 : ℚ) < (j : ℚ) - d := by
      have : (d : ℚ) < j := by exact_mod_cast hdj
      linarith
    rw [div_le_div_iff₀ hq' hj'] at h1
    have hqq : (q : ℚ) = (j₀ : ℚ) - d := by
      rw [hqdef, Nat.cast_sub hdj₀.le]
    have : ((Kq * ((j : ℤ) - d) : ℤ) : ℚ) ≤ ((q * (ord0 (L.coeff j) - d + w) : ℤ) : ℚ) := by
      push_cast; rw [hqq]; push_cast at h1; linarith
    exact_mod_cast this
  set Wq : ℤ := (Kq - q) * d + q * w with hWq
  -- the weight bound
  have hb : ∀ j ∈ L.support, ∀ i : ℤ, coeff0 (L.coeff j) i ≠ 0 →
      -Wq ≤ q * i - Kq * j ∧ ((j : ℤ) < d → -Wq < q * i - Kq * j) := by
    intro j hj i hi
    have hq0 : (0 : ℤ) ≤ q := by positivity
    by_cases hjd : j ≤ d
    · have hi' : -w + j ≤ i := by
        by_contra hc; exact hi (low_vanish h j i (by omega))
      have h1 : (0 : ℤ) ≤ (Kq - q) * (d - j) := mul_nonneg (by omega) (by omega)
      have h2 : (0 : ℤ) ≤ q * (i - (j - w)) := mul_nonneg hq0 (by omega)
      constructor
      · rw [hWq]; nlinarith
      · intro hjd'
        have h3 : (0 : ℤ) < (Kq - q) * (d - j) := mul_pos (by omega) (by omega)
        rw [hWq]; nlinarith
    · push Not at hjd
      have hjE : j ∈ E := Finset.mem_filter.mpr ⟨hj, hjd⟩
      have h1 := hslope j hjE
      have hi' : ord0 (L.coeff j) ≤ i := by
        by_contra hc; exact hi (coeff0_below (by omega))
      have h2 : (0 : ℤ) ≤ q * (i - ord0 (L.coeff j)) := mul_nonneg hq0 (by omega)
      refine ⟨?_, fun h' => by omega⟩
      rw [hWq]; nlinarith
  -- the edge polynomial
  set a : ℕ → ℂ := fun j => if (q : ℤ) ∣ (-Wq + Kq * j) then
    coeff0 (L.coeff j) ((-Wq + Kq * j) / q) else 0 with ha
  set F₀ : ℂ[X] := ∑ j ∈ L.support, Polynomial.C (a j) * X ^ j with hF₀
  have hF₀c : ∀ m, F₀.coeff m = if m ∈ L.support then a m else 0 := by
    intro m
    rw [hF₀, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hm
    · rw [Finset.sum_eq_single m (fun j _ hjm => if_neg (Ne.symm hjm)) (fun h' => absurd hm h'),
        if_pos rfl]
    · exact Finset.sum_eq_zero fun j hj => if_neg (fun h' : m = j => hm (by rw [h']; exact hj))
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hlow : ∀ m < d, F₀.coeff m = 0 := by
    intro m hm
    rw [hF₀c]
    split_ifs with hmS
    · rw [ha]; dsimp only
      split_ifs with hdv
      · by_contra hc
        obtain ⟨i, hi⟩ := hdv
        rw [hi, Int.mul_ediv_cancel_left _ hqz] at hc
        have := (hb m hmS i hc).2 (by exact_mod_cast hm)
        omega
      · rfl
    · rfl
  have had : F₀.coeff d = coeff0 (L.coeff d) (-w + d) := by
    rw [hF₀c, if_pos hdS, ha]; dsimp only
    have : -Wq + Kq * d = q * (-w + d) := by rw [hWq]; ring
    rw [this, if_pos (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hqz]
  have haj₀ : F₀.coeff j₀ = coeff0 (L.coeff j₀) (ord0 (L.coeff j₀)) := by
    rw [hF₀c, if_pos hj₀S, ha]; dsimp only
    have hj₀d : (j₀ : ℤ) = d + q := by rw [hqdef, Nat.cast_sub hdj₀.le]; ring
    have : -Wq + Kq * j₀ = q * ord0 (L.coeff j₀) := by rw [hWq, hj₀d, hKq]; ring
    rw [this, if_pos (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hqz]
  have hF₀j₀ : F₀.coeff j₀ ≠ 0 := by rw [haj₀]; exact coeff0_order_ne (hℓ j₀ hj₀S)
  have hF₀0 : F₀ ≠ 0 := fun h0 => hF₀j₀ (by rw [h0, Polynomial.coeff_zero])
  have hdeg1 : d < F₀.natDegree := lt_of_lt_of_le hdj₀ (le_natDegree_of_ne_zero hF₀j₀)
  have hdeg2 : F₀.natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [hF₀c, if_neg]
    intro hmS
    have : m ≤ n := le_natDegree_of_mem_supp m hmS
    exact absurd hm (not_lt.mpr this)
  -- roots
  have hd1 : 1 ≤ d := by omega
  have hroot0 : F₀.IsRoot 0 := by
    rw [IsRoot, ← coeff_zero_eq_eval_zero]; exact hlow 0 (by omega)
  obtain ⟨F₁, hF₁⟩ : X ^ d ∣ F₀ := X_pow_dvd_iff.mpr hlow
  have hF₁0 : F₁.coeff 0 ≠ 0 := by
    have := had
    rw [hF₁, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at this
    rw [this]; exact hcd
  have hF₁deg : 1 ≤ F₁.natDegree := by
    have hF₁ne : F₁ ≠ 0 := fun h0 => hF₀0 (by rw [hF₁, h0, mul_zero])
    have := hdeg1
    rw [hF₁, natDegree_mul (pow_ne_zero _ X_ne_zero) hF₁ne, natDegree_X_pow] at this
    omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root F₁ (by
    have hF₁ne : F₁ ≠ 0 := fun h0 => hF₀0 (by rw [hF₁, h0, mul_zero])
    rw [degree_eq_natDegree hF₁ne]; exact_mod_cast (by omega : F₁.natDegree ≠ 0))
  have hα0 : α ≠ 0 := by
    rintro rfl; exact hF₁0 (by rw [coeff_zero_eq_eval_zero]; exact hα)
  have hrootα : F₀.IsRoot α := by
    rw [IsRoot, hF₁, eval_mul, hα.eq_zero, mul_zero]
  -- the symbol
  have hσlow : ∀ K < -Wq, (σ hq Kq Pt).coeff K = 0 := by
    intro K hK
    rw [σ_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hat_coeff_eq]
    split_ifs with hdv
    · obtain ⟨i, hi⟩ := hdv
      rw [hi, Int.mul_ediv_cancel_left _ hqz]
      by_cases hc : coeff0 (L.coeff j) i = 0
      · rw [hc, map_zero, zero_mul]
      · have := (hb j hj i hc).1; omega
    · rw [map_zero, zero_mul]
  have hσedge : (σ hq Kq Pt).coeff (-Wq) = ι F₀ := by
    rw [σ_coeff, hF₀, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hat_coeff_eq, map_mul, map_pow, ι_C]
  refine ⟨q, hq, Kq, F₀, α, he, hF₀0, hα0, hroot0, hrootα, hdeg1, hdeg2, hσlow, ?_, ?_⟩
  · intro K hK
    rw [HahnSeries.coeff_sub, coeff_single]
    rcases (show K < -Wq ∨ K = -Wq by omega) with h1 | h1
    · rw [hσlow K h1, if_neg (ne_of_lt h1), sub_zero]
    · rw [h1, hσedge, if_pos rfl, sub_self]
  · have := hslope n hnE
    show Kq * ((n : ℤ) - d) ≤ q * (ord0 (L.coeff n) - d + w)
    exact this

end DC1.Aprime
