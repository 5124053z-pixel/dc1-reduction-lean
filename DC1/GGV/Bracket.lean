import DC1.GGV.Symb

/-!
# Lemma B-1: the leading part of a commutator is the Poisson bracket

`pbK f g = ∂_ξ f · ∂_t g − ∂_t f · ∂_ξ g` on `ℂ(t)[ξ]`. For `ρ ≥ 1` and `L, M ≠ 0` in `ℂ(t)[∂]`,
the weight-`(v(L) + v(M) − ρ − σ)` part of `[L, M]` is `pbK (ℓR L) (ℓR M)` (Lemma `C:lem:B1`).
-/

noncomputable section

namespace DC1.GGV

open Polynomial DC1.Found AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization
open scoped nonZeroDivisors

variable {ρ σ : ℕ}

/-! ## `∂_t` on `ℂ(t)[ξ]` -/

/-- The derivative in `t`, coefficientwise. -/
def dT (f : Kt[X]) : Kt[X] := ∑ j ∈ f.support, monomial j (dKt (f.coeff j))

theorem dT_eq_sum {f : Kt[X]} {s : Finset ℕ} (hs : f.support ⊆ s) :
    dT f = ∑ j ∈ s, monomial j (dKt (f.coeff j)) := by
  rw [dT]
  refine Finset.sum_subset hs fun j _ hj => ?_
  rw [notMem_support_iff.mp hj, map_zero, monomial_zero_right]

theorem coeff_dT (f : Kt[X]) (j : ℕ) : (dT f).coeff j = dKt (f.coeff j) := by
  rw [dT, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · intro hj; simp [notMem_support_iff.mp hj]

theorem derivative_eq_sum {f : Kt[X]} {s : Finset ℕ} (hs : f.support ⊆ s) :
    derivative f = ∑ j ∈ s, monomial (j - 1) (f.coeff j * j) := by
  rw [derivative_apply, Polynomial.sum_def]
  refine Finset.sum_subset hs (fun j _ hj => ?_) |>.trans ?_
  · rw [notMem_support_iff.mp hj, zero_mul, map_zero, zero_mul]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul_X_pow_eq_monomial]

/-- The Poisson bracket on `ℂ(t)[ξ]` with `{ξ, t} = 1`. -/
def pbK (f g : Kt[X]) : Kt[X] := derivative f * dT g - dT f * derivative g

/-! ## Top coefficient of a derivative -/

theorem degLe_pred_of_topC {k : ℤ} {c : Kt} (hc : DegLe k c) (h0 : topC k c = 0) :
    DegLe (k - 1) c := by
  rcases hc with h | h
  · exact Or.inl h
  by_cases hc0 : c = 0
  · exact Or.inl hc0
  refine Or.inr ?_
  have : intDeg c ≠ k := fun e => (topC_ne_zero_iff.mpr ⟨hc0, e⟩) h0
  omega

theorem dKt_tpow (k : ℤ) : dKt (tpow k) = algebraMap ℂ Kt k * tpow (k - 1) := by
  have h1 : dKt tK = 1 := by
    rw [← oreD_apply, oreD_algebraMap_poly, derivative_X, map_one]
  rw [tpow, Derivation.leibniz_zpow, h1]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_one, tpow, map_intCast]

theorem dKt_C_mul (a : ℂ) (c : Kt) : dKt (algebraMap ℂ Kt a * c) = algebraMap ℂ Kt a * dKt c := by
  rw [Derivation.leibniz, dKt.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

theorem degLe_dKt {k : ℤ} {c : Kt} (hc : DegLe k c) : DegLe (k - 1) (dKt c) := by
  by_cases h0 : dKt c = 0
  · exact Or.inl h0
  rcases hc with rfl | hc
  · exact absurd (map_zero dKt) h0
  refine Or.inr ?_
  have := intDeg_oreD_le (f := c) (by rwa [oreD_apply])
  rw [oreD_apply] at this
  omega

theorem topC_dKt {k : ℤ} {c : Kt} (hc : DegLe k c) :
    topC (k - 1) (dKt c) = k * topC k c := by
  set κ := topC k c
  set r := c - algebraMap ℂ Kt κ * tpow k
  have hκ : DegLe k (algebraMap ℂ Kt κ * tpow k) := by
    have := (degLe_C κ).mul (degLe_tpow k); rwa [zero_add] at this
  have hr : DegLe k r := hc.add hκ.neg
  have hr0 : topC k r = 0 := by
    rw [show r = c + -(algebraMap ℂ Kt κ * tpow k) from sub_eq_add_neg _ _, topC_add hc hκ.neg,
      topC_neg, topC_smul, topC_tpow, mul_one, add_neg_cancel]
  have hr1 := degLe_dKt (degLe_pred_of_topC hr hr0)
  have hc' : c = algebraMap ℂ Kt κ * tpow k + r := by ring
  have hd : dKt c = algebraMap ℂ Kt (κ * k) * tpow (k - 1) + dKt r := by
    rw [hc', map_add, dKt_C_mul, dKt_tpow, map_mul]
    simp only [map_intCast]; ring
  have hA : DegLe (k - 1) (algebraMap ℂ Kt (κ * k) * tpow (k - 1)) := by
    have := (degLe_C (κ * k)).mul (degLe_tpow (k - 1)); rwa [zero_add] at this
  rw [hd, topC_add hA (hr1.mono (by omega)), topC_smul, topC_tpow, mul_one]
  have : topC (k - 1) (dKt r) = 0 := by
    rcases hr1 with h | h
    · rw [h, topC_zero]
    · exact topC_of_ne (by omega)
  rw [this, add_zero, mul_comm]

theorem symbCoeff_dKt (hρ : 1 ≤ ρ) {m : ℤ} {j : ℕ} {c : Kt} (hc : Le ρ σ m j c) :
    symbCoeff ρ σ (m - ρ) j (dKt c) = dKt (symbCoeff ρ σ m j c) := by
  by_cases hex : ∃ k : ℤ, (ρ : ℤ) * k + σ * j = m
  · obtain ⟨k, hk⟩ := hex
    have hk' : (ρ : ℤ) * (k - 1) + σ * j = m - ρ := by linarith
    rw [symbCoeff_of hρ hk', symbCoeff_of hρ hk, topC_dKt (degLe_of_le hρ hc hk), dKt_C_mul,
      dKt_tpow, map_mul, map_intCast]
    ring
  · have hex' : ¬ ∃ k : ℤ, (ρ : ℤ) * k + σ * j = m - ρ := by
      rintro ⟨k, hk⟩; exact hex ⟨k + 1, by linarith⟩
    rw [symbCoeff_of_not hex', symbCoeff_of_not hex, map_zero]

theorem symbCoeff_shift (hρ : 1 ≤ ρ) {m : ℤ} {j : ℕ} (hj : 1 ≤ j) (c : Kt) :
    symbCoeff ρ σ (m - σ) (j - 1) c = symbCoeff ρ σ m j c := by
  by_cases hex : ∃ k : ℤ, (ρ : ℤ) * k + σ * j = m
  · obtain ⟨k, hk⟩ := hex
    have hk' : (ρ : ℤ) * k + σ * ((j - 1 : ℕ) : ℤ) = m - σ := by
      rw [Nat.cast_sub hj]; push_cast; linarith
    rw [symbCoeff_of hρ hk', symbCoeff_of hρ hk]
  · have hex' : ¬ ∃ k : ℤ, (ρ : ℤ) * k + σ * ((j - 1 : ℕ) : ℤ) = m - σ := by
      rintro ⟨k, hk⟩; rw [Nat.cast_sub hj] at hk; push_cast at hk
      exact hex ⟨k, by linarith⟩
    rw [symbCoeff_of_not hex', symbCoeff_of_not hex]

/-! ## Linearity of `symbK` -/

theorem symbCoeff_neg (hρ : 1 ≤ ρ) (m : ℤ) (j : ℕ) (c : Kt) :
    symbCoeff ρ σ m j (-c) = -symbCoeff ρ σ m j c := by
  by_cases hex : ∃ k : ℤ, (ρ : ℤ) * k + σ * j = m
  · obtain ⟨k, hk⟩ := hex
    rw [symbCoeff_of hρ hk, symbCoeff_of hρ hk, topC_neg, map_neg, neg_mul]
  · rw [symbCoeff_of_not hex, symbCoeff_of_not hex, neg_zero]

theorem le_neg {m : ℤ} {j : ℕ} {c : Kt} (h : Le ρ σ m j c) : Le ρ σ m j (-c) := by
  rcases h with rfl | h
  · rw [neg_zero]; exact le_zero _ _
  · exact Or.inr (by rwa [intDeg_neg'])

theorem bnd_neg {m : ℤ} {f : Kt[X]} (h : Bnd (ρ := ρ) (σ := σ) m f) :
    Bnd (ρ := ρ) (σ := σ) m (-f) := fun N => by rw [coeff_neg]; exact le_neg (h N)

theorem symbK_neg (hρ : 1 ≤ ρ) (m : ℤ) (f : Kt[X]) : symbK ρ σ m (-f) = -symbK ρ σ m f := by
  ext j; rw [coeff_symbK hρ, coeff_neg, coeff_neg, coeff_symbK hρ, symbCoeff_neg hρ]

theorem symbK_sub (hρ : 1 ≤ ρ) {m : ℤ} {f g : Kt[X]} (hf : Bnd (ρ := ρ) (σ := σ) m f)
    (hg : Bnd (ρ := ρ) (σ := σ) m g) : symbK ρ σ m (f - g) = symbK ρ σ m f - symbK ρ σ m g := by
  rw [sub_eq_add_neg, symbK_add hρ hf (bnd_neg hg), symbK_neg hρ, ← sub_eq_add_neg]

theorem symbK_sum (hρ : 1 ≤ ρ) {ι : Type*} (s : Finset ι) {m : ℤ} (g : ι → Kt[X])
    (h : ∀ i ∈ s, Bnd (ρ := ρ) (σ := σ) m (g i)) :
    symbK ρ σ m (∑ i ∈ s, g i) = ∑ i ∈ s, symbK ρ σ m (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext j; simp [coeff_symbK hρ, symbCoeff_zero hρ]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      symbK_add hρ (h a (Finset.mem_insert_self a s))
        (bnd_sum s g fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem symbK_nsmul (hρ : 1 ≤ ρ) {m : ℤ} {f : Kt[X]} (h : Bnd (ρ := ρ) (σ := σ) m f) (n : ℕ) :
    symbK ρ σ m (n • f) = n • symbK ρ σ m f := by
  induction n with
  | zero => ext j; simp [coeff_symbK hρ, symbCoeff_zero hρ]
  | succ n ih => rw [succ_nsmul, succ_nsmul, symbK_add hρ (bnd_nsmul h n) h, ih]

theorem symbK_zero (hρ : 1 ≤ ρ) (m : ℤ) : symbK ρ σ m (0 : Kt[X]) = 0 := by
  ext j; simp [coeff_symbK hρ, symbCoeff_zero hρ]

theorem symbK_monomial (hρ : 1 ≤ ρ) (m : ℤ) (N : ℕ) (c : Kt) :
    symbK ρ σ m (monomial N c) = monomial N (symbCoeff ρ σ m N c) := by
  ext j
  rw [coeff_symbK hρ, coeff_monomial, coeff_monomial]
  split_ifs with h
  · subst h; rfl
  · exact symbCoeff_zero hρ m j

theorem support_symbK (hρ : 1 ≤ ρ) (m : ℤ) (f : Kt[X]) : (symbK ρ σ m f).support ⊆ f.support := by
  intro j hj
  rw [mem_support_iff, coeff_symbK hρ] at hj
  rw [mem_support_iff]
  intro h; rw [h, symbCoeff_zero hρ] at hj; exact hj rfl

/-! ## The splitting `corr = corr₀ + corr₁` -/

/-- The terms with one derivative. -/
def corr0 (P Q : Kt[X]) : Kt[X] :=
  ∑ j ∈ P.support, ∑ k ∈ Q.support, j • monomial (j - 1 + k) (P.coeff j * dKt (Q.coeff k))

/-- The terms with at least two derivatives. -/
def corr1 (P Q : Kt[X]) : Kt[X] :=
  ∑ j ∈ P.support, ∑ k ∈ Q.support, ∑ i ∈ Finset.range (j - 1),
    j.choose (i + 2) • monomial (j - (i + 2) + k) (P.coeff j * (oreD : Kt → Kt)^[i + 2] (Q.coeff k))

theorem corr_split (P Q : Kt[X]) : corr P Q = corr0 P Q + corr1 P Q := by
  rw [corr, corr0, corr1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases j with _ | n
  · simp
  · rw [Finset.sum_range_succ', add_comm]
    congr 1
    · simp only [zero_add, Nat.choose_one_right, Function.iterate_one]; rfl

theorem bnd_zero' (m : ℤ) : Bnd (ρ := ρ) (σ := σ) m (0 : Kt[X]) := fun N => by
  rw [coeff_zero]; exact le_zero _ _

theorem bnd_corr0 {a b : ℤ} {P Q : Kt[X]} (hP : Bnd (ρ := ρ) (σ := σ) a P)
    (hQ : Bnd (ρ := ρ) (σ := σ) b Q) : Bnd (ρ := ρ) (σ := σ) (a + b - (ρ + σ)) (corr0 P Q) := by
  refine bnd_sum _ _ fun j _ => bnd_sum _ _ fun k _ => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [zero_smul]; exact bnd_zero' _
  refine bnd_nsmul (bnd_monomial ?_) _
  have h1 := le_index (hP j) (show 1 ≤ j from hj)
  have h2 := le_oreD (hQ k)
  rw [oreD_apply] at h2
  have := le_mul h1 h2
  refine le_mono this ?_
  push_cast; linarith

theorem bnd_corr1 {a b : ℤ} {P Q : Kt[X]} (hP : Bnd (ρ := ρ) (σ := σ) a P)
    (hQ : Bnd (ρ := ρ) (σ := σ) b Q) :
    Bnd (ρ := ρ) (σ := σ) (a + b - 2 * (ρ + σ)) (corr1 P Q) := by
  refine bnd_sum _ _ fun j _ => bnd_sum _ _ fun k _ => bnd_sum _ _ fun i hi => ?_
  refine bnd_nsmul (bnd_monomial ?_) _
  have hij : i + 2 ≤ j := by have := Finset.mem_range.mp hi; omega
  have h1 := le_index (hP j) hij
  have h2 := le_iterate (hQ k) (i + 2)
  refine le_mono (le_mul h1 h2) ?_
  push_cast
  nlinarith [Int.natCast_nonneg ρ, Int.natCast_nonneg σ, Int.natCast_nonneg i]

/-- The weight-`(a+b−ρ−σ)` part of `corr₀`. -/
theorem symbK_corr0 (hρ : 1 ≤ ρ) {a b : ℤ} {P Q : Kt[X]} (hP : Bnd (ρ := ρ) (σ := σ) a P)
    (hQ : Bnd (ρ := ρ) (σ := σ) b Q) :
    symbK ρ σ (a + b - (ρ + σ)) (corr0 P Q) = derivative (symbK ρ σ a P) * dT (symbK ρ σ b Q) := by
  rw [derivative_eq_sum (support_symbK hρ a P), dT_eq_sum (support_symbK hρ b Q),
    Finset.sum_mul_sum, corr0]
  have hterm : ∀ j k, Bnd (ρ := ρ) (σ := σ) (a + b - (ρ + σ))
      (j • monomial (j - 1 + k) (P.coeff j * dKt (Q.coeff k))) := by
    intro j k
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [zero_smul]; exact bnd_zero' _
    refine bnd_nsmul (bnd_monomial ?_) _
    have h1 := le_index (hP j) (show 1 ≤ j from hj)
    have h2 := le_oreD (hQ k)
    rw [oreD_apply] at h2
    have := le_mul h1 h2
    refine le_mono this ?_
    push_cast; linarith
  rw [symbK_sum hρ _ _ fun j _ => bnd_sum _ _ fun k _ => hterm j k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [symbK_sum hρ _ _ fun k _ => hterm j k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [monomial_mul_monomial, coeff_symbK hρ, coeff_symbK hρ]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [symbK_monomial hρ, symbCoeff_zero hρ, symbK_zero hρ]
  rw [symbK_nsmul hρ (bnd_monomial ?_), symbK_monomial hρ, nsmul_eq_mul, ← C_eq_natCast,
    C_mul_monomial]
  · congr 1
    have h1 := le_index (hP j) (show 1 ≤ j from hj)
    have h2 := le_oreD (hQ k)
    rw [oreD_apply] at h2
    simp only [Nat.cast_one] at h1
    have e : a + b - (ρ + σ) = (a - σ * 1) + (b - ρ) := by ring
    rw [e, symbCoeff_mul hρ h1 h2, symbCoeff_dKt hρ (hQ k)]
    rw [mul_one, symbCoeff_shift hρ hj]
    ring
  · have h1 := le_index (hP j) hj
    have h2 := le_oreD (hQ k)
    rw [oreD_apply] at h2
    have := le_mul h1 h2
    refine le_mono this ?_
    push_cast; linarith

theorem coeffs_sub (L M : Rt) : coeffs (L - M) = coeffs L - coeffs M := by
  exact map_sub (normalFormAddEquiv oreD).symm L M

/-- **Lemma B-1** (`C:lem:B1`). -/
theorem B1 (hρ : 1 ≤ ρ) (L M : Rt) :
    symbK ρ σ (vR ρ σ L + vR ρ σ M - (ρ + σ)) (coeffs (L * M - M * L)) =
      pbK (ℓR ρ σ L) (ℓR ρ σ M) := by
  set a := vR ρ σ L
  set b := vR ρ σ M
  have hP : Bnd (ρ := ρ) (σ := σ) a (coeffs L) := bnd_vR L
  have hQ : Bnd (ρ := ρ) (σ := σ) b (coeffs M) := bnd_vR M
  have hdec : coeffs (L * M - M * L) = corr (coeffs L) (coeffs M) - corr (coeffs M) (coeffs L) := by
    rw [coeffs_sub, coeffs_mul_decomp, coeffs_mul_decomp, mul_comm (coeffs M)]; ring
  have hc1 := bnd_corr hP hQ
  have hc2 := bnd_corr hQ hP
  have e : b + a - (ρ + σ) = a + b - (ρ + σ) := by ring
  rw [e] at hc2
  rw [hdec, symbK_sub hρ hc1 hc2, corr_split, corr_split,
    symbK_add hρ (bnd_corr0 hP hQ) (fun N => le_mono (bnd_corr1 hP hQ N) (by omega)),
    symbK_add hρ (by have := bnd_corr0 hQ hP; rwa [e] at this)
      (fun N => le_mono (bnd_corr1 hQ hP N) (by omega)),
    symbK_eq_zero_of_lt hρ (fun N => le_mono (bnd_corr1 hP hQ N) (by omega)),
    symbK_eq_zero_of_lt hρ (fun N => le_mono (bnd_corr1 hQ hP N) (by omega)),
    add_zero, add_zero, symbK_corr0 hρ hP hQ, ← e, symbK_corr0 hρ hQ hP, pbK, ℓR, ℓR]
  ring

end DC1.GGV
