import DC1.GGV.Top

/-!
# Weighted symbols on `ℂ(t)[ξ]` and leading forms on `ℂ(t)[∂]`

For `ρ ≥ 1`, `σ`, `m ∈ ℤ` and `f ∈ ℂ(t)[ξ]` with all terms of weight `≤ m`
(`Bnd m f`: `ρ·deg f_j + σ j ≤ m`), `symbK ρ σ m f` is the weight-`m` part of the expansion at
`t = ∞`: the coefficient of `ξ^j` is `topC k (f_j) · t^k` with `ρ k + σ j = m`.
It is additive and multiplicative on bounded polynomials. The leading form of `L ∈ ℂ(t)[∂]` is
`ℓR ρ σ L = symbK ρ σ (vR ρ σ L) (coeffs L)`; it is multiplicative (`ℓR_mul`).
-/

noncomputable section

namespace DC1.GGV

open Polynomial DC1.Found AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization
open scoped nonZeroDivisors

variable (ρ σ : ℕ)

open Classical in
/-- The coefficient of `ξ^j` in the weight-`m` part, from the coefficient `c ∈ ℂ(t)`. -/
def symbCoeff (m : ℤ) (j : ℕ) (c : Kt) : Kt :=
  if h : ∃ k : ℤ, (ρ : ℤ) * k + σ * j = m then
    algebraMap ℂ Kt (topC (Classical.choose h) c) * tpow (Classical.choose h)
  else 0

variable {ρ σ}

theorem symbCoeff_of (hρ : 1 ≤ ρ) {m : ℤ} {j : ℕ} {k : ℤ} (hk : (ρ : ℤ) * k + σ * j = m) (c : Kt) :
    symbCoeff ρ σ m j c = algebraMap ℂ Kt (topC k c) * tpow k := by
  have h : ∃ k : ℤ, (ρ : ℤ) * k + σ * j = m := ⟨k, hk⟩
  have hk' := Classical.choose_spec h
  have e : Classical.choose h = k := by
    have h1 : (ρ : ℤ) * Classical.choose h = ρ * k := by linarith
    exact Int.eq_of_mul_eq_mul_left (by omega) h1
  rw [symbCoeff, dif_pos h, e]

theorem symbCoeff_of_not {m : ℤ} {j : ℕ} (h : ¬ ∃ k : ℤ, (ρ : ℤ) * k + σ * j = m) (c : Kt) :
    symbCoeff ρ σ m j c = 0 := by
  rw [symbCoeff, dif_neg h]

theorem symbCoeff_zero (hρ : 1 ≤ ρ) (m : ℤ) (j : ℕ) : symbCoeff ρ σ m j 0 = 0 := by
  by_cases h : ∃ k : ℤ, (ρ : ℤ) * k + σ * j = m
  · obtain ⟨k, hk⟩ := h
    rw [symbCoeff_of hρ hk, topC_zero, map_zero, zero_mul]
  · exact symbCoeff_of_not h 0

/-- `Le` at an exact weight gives the degree bound. -/
theorem degLe_of_le (hρ : 1 ≤ ρ) {m k : ℤ} {j : ℕ} {c : Kt} (h : Le ρ σ m j c)
    (hk : (ρ : ℤ) * k + σ * j = m) : DegLe k c := by
  rcases h with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    have : (ρ : ℤ) * intDeg c ≤ ρ * k := by linarith
    exact le_of_mul_le_mul_left this (by omega)

/-- Strictly below the weight: the top coefficient vanishes. -/
theorem topC_eq_zero_of_lt (hρ : 1 ≤ ρ) {m k : ℤ} {j : ℕ} {c : Kt}
    (h : c = 0 ∨ (ρ : ℤ) * intDeg c + σ * j < m) (hk : (ρ : ℤ) * k + σ * j = m) : topC k c = 0 := by
  rcases h with rfl | h
  · exact topC_zero k
  · apply topC_of_ne
    intro e; rw [e] at h; omega

theorem symbCoeff_eq_zero_of_lt (hρ : 1 ≤ ρ) {m : ℤ} {j : ℕ} {c : Kt}
    (h : c = 0 ∨ (ρ : ℤ) * intDeg c + σ * j < m) : symbCoeff ρ σ m j c = 0 := by
  by_cases hex : ∃ k : ℤ, (ρ : ℤ) * k + σ * j = m
  · obtain ⟨k, hk⟩ := hex
    rw [symbCoeff_of hρ hk, topC_eq_zero_of_lt hρ h hk, map_zero, zero_mul]
  · exact symbCoeff_of_not hex c

theorem symbCoeff_add (hρ : 1 ≤ ρ) {m : ℤ} {j : ℕ} {a b : Kt} (ha : Le ρ σ m j a)
    (hb : Le ρ σ m j b) : symbCoeff ρ σ m j (a + b) = symbCoeff ρ σ m j a + symbCoeff ρ σ m j b := by
  by_cases hex : ∃ k : ℤ, (ρ : ℤ) * k + σ * j = m
  · obtain ⟨k, hk⟩ := hex
    rw [symbCoeff_of hρ hk, symbCoeff_of hρ hk, symbCoeff_of hρ hk,
      topC_add (degLe_of_le hρ ha hk) (degLe_of_le hρ hb hk), map_add, add_mul]
  · rw [symbCoeff_of_not hex, symbCoeff_of_not hex, symbCoeff_of_not hex, add_zero]

/-- The weight-`m` part of `f ∈ ℂ(t)[ξ]`. -/
def symbK (ρ σ : ℕ) (m : ℤ) (f : Kt[X]) : Kt[X] :=
  ∑ j ∈ f.support, monomial j (symbCoeff ρ σ m j (f.coeff j))

theorem coeff_symbK (hρ : 1 ≤ ρ) (m : ℤ) (f : Kt[X]) (j : ℕ) :
    (symbK ρ σ m f).coeff j = symbCoeff ρ σ m j (f.coeff j) := by
  rw [symbK, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; rw [if_neg hb]
  · intro hj
    rw [if_pos rfl, notMem_support_iff.mp hj, symbCoeff_zero hρ]

theorem symbK_ext (hρ : 1 ≤ ρ) {m m' : ℤ} {f f' : Kt[X]}
    (h : ∀ j, symbCoeff ρ σ m j (f.coeff j) = symbCoeff ρ σ m' j (f'.coeff j)) :
    symbK ρ σ m f = symbK ρ σ m' f' := by
  ext j; rw [coeff_symbK hρ, coeff_symbK hρ, h]

theorem symbK_add (hρ : 1 ≤ ρ) {m : ℤ} {f g : Kt[X]} (hf : Bnd (ρ := ρ) (σ := σ) m f)
    (hg : Bnd (ρ := ρ) (σ := σ) m g) : symbK ρ σ m (f + g) = symbK ρ σ m f + symbK ρ σ m g := by
  ext j
  rw [coeff_add, coeff_symbK hρ, coeff_symbK hρ, coeff_symbK hρ, coeff_add,
    symbCoeff_add hρ (hf j) (hg j)]

theorem symbK_eq_zero_of_lt (hρ : 1 ≤ ρ) {m : ℤ} {f : Kt[X]}
    (hf : Bnd (ρ := ρ) (σ := σ) (m - 1) f) : symbK ρ σ m f = 0 := by
  ext j
  rw [coeff_symbK hρ, coeff_zero]
  apply symbCoeff_eq_zero_of_lt hρ
  rcases hf j with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

/-- Multiplicativity of top coefficients at exact weights. -/
theorem symbCoeff_mul (hρ : 1 ≤ ρ) {m n : ℤ} {a b : ℕ} {c d : Kt} (hc : Le ρ σ m a c)
    (hd : Le ρ σ n b d) :
    symbCoeff ρ σ (m + n) (a + b) (c * d) = symbCoeff ρ σ m a c * symbCoeff ρ σ n b d := by
  by_cases hex : ∃ k : ℤ, (ρ : ℤ) * k + σ * a = m
  · obtain ⟨k, hk⟩ := hex
    by_cases hex' : ∃ l : ℤ, (ρ : ℤ) * l + σ * b = n
    · obtain ⟨l, hl⟩ := hex'
      have hkl : (ρ : ℤ) * (k + l) + σ * ((a + b : ℕ) : ℤ) = m + n := by push_cast; linarith
      rw [symbCoeff_of hρ hkl, symbCoeff_of hρ hk, symbCoeff_of hρ hl,
        topC_mul (degLe_of_le hρ hc hk) (degLe_of_le hρ hd hl), tpow_add, map_mul]
      ring
    · rw [symbCoeff_of_not hex', mul_zero]
      apply symbCoeff_eq_zero_of_lt hρ
      rcases hd with rfl | hd
      · exact Or.inl (mul_zero c)
      rcases hc with rfl | hc
      · exact Or.inl (zero_mul d)
      by_cases hc0 : c = 0
      · exact Or.inl (by rw [hc0, zero_mul])
      by_cases hd0 : d = 0
      · exact Or.inl (by rw [hd0, mul_zero])
      right
      rw [intDeg_mul hc0 hd0]
      have : (ρ : ℤ) * intDeg d + σ * b ≠ n := fun e => hex' ⟨_, e⟩
      push_cast
      have : (ρ : ℤ) * intDeg d + σ * b < n := lt_of_le_of_ne hd this
      linarith
  · rw [symbCoeff_of_not hex, zero_mul]
    apply symbCoeff_eq_zero_of_lt hρ
    rcases hd with rfl | hd
    · exact Or.inl (mul_zero c)
    rcases hc with rfl | hc
    · exact Or.inl (zero_mul d)
    by_cases hc0 : c = 0
    · exact Or.inl (by rw [hc0, zero_mul])
    by_cases hd0 : d = 0
    · exact Or.inl (by rw [hd0, mul_zero])
    right
    rw [intDeg_mul hc0 hd0]
    have : (ρ : ℤ) * intDeg c + σ * a ≠ m := fun e => hex ⟨_, e⟩
    push_cast
    have : (ρ : ℤ) * intDeg c + σ * a < m := lt_of_le_of_ne hc this
    linarith

theorem symbCoeff_sum (hρ : 1 ≤ ρ) {ι : Type*} (s : Finset ι) {m : ℤ} {j : ℕ} (g : ι → Kt)
    (h : ∀ i ∈ s, Le ρ σ m j (g i)) :
    symbCoeff ρ σ m j (∑ i ∈ s, g i) = ∑ i ∈ s, symbCoeff ρ σ m j (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, symbCoeff_zero hρ]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      symbCoeff_add hρ (h a (Finset.mem_insert_self a s))
        (le_sum s g fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem symbK_mul (hρ : 1 ≤ ρ) {m n : ℤ} {f g : Kt[X]} (hf : Bnd (ρ := ρ) (σ := σ) m f)
    (hg : Bnd (ρ := ρ) (σ := σ) n g) : symbK ρ σ (m + n) (f * g) = symbK ρ σ m f * symbK ρ σ n g := by
  ext j
  rw [coeff_symbK hρ, coeff_mul, coeff_mul]
  rw [symbCoeff_sum hρ _ _ fun x hx => ?_]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_symbK hρ, coeff_symbK hρ, ← symbCoeff_mul hρ (hf x.1) (hg x.2), hx]
  · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [← hx]; exact le_mul (hf x.1) (hg x.2)

/-! ## Leading forms on `ℂ(t)[∂]` -/

/-- The leading form `ℓ_{ρ,σ}(L)` (expansion at `t = ∞`). -/
def ℓR (ρ σ : ℕ) (L : Rt) : Kt[X] := symbK ρ σ (vR ρ σ L) (coeffs L)

theorem ℓR_ne_zero (hρ : 1 ≤ ρ) {L : Rt} (hL : L ≠ 0) : ℓR ρ σ L ≠ 0 := by
  obtain ⟨n, hn, hv, -⟩ := exists_top (ρ := ρ) (σ := σ) hL
  intro h
  have h1 := congrArg (fun p => p.coeff n) h
  simp only [ℓR, coeff_symbK hρ, coeff_zero] at h1
  rw [symbCoeff_of hρ hv, topC_self (mem_support_iff.mp hn)] at h1
  exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap ℂ Kt).injective).mpr
    (lcInf_ne_zero (mem_support_iff.mp hn))) (tpow_ne_zero _) h1

/-- If the weight-`m` part vanishes and all weights are `≤ m`, then all weights are `< m`. -/
theorem vR_lt_of_symbK_eq_zero (hρ : 1 ≤ ρ) {L : Rt} (hL : L ≠ 0) {m : ℤ}
    (hle : vR ρ σ L ≤ m) (h : symbK ρ σ m (coeffs L) = 0) : vR ρ σ L < m := by
  rcases lt_or_eq_of_le hle with h' | h'
  · exact h'
  · exact absurd (by rw [ℓR, h']; exact h) (ℓR_ne_zero hρ hL)

/-! ## The product formula -/

/-- The derivation corrections in `coeffs (L M)`. -/
def corr (P Q : Kt[X]) : Kt[X] :=
  ∑ j ∈ P.support, ∑ k ∈ Q.support, ∑ i ∈ Finset.range j,
    j.choose (i + 1) • monomial (j - (i + 1) + k) (P.coeff j * (oreD : Kt → Kt)^[i + 1] (Q.coeff k))

theorem coeffs_mul_decomp (L M : Rt) :
    coeffs (L * M) = coeffs L * coeffs M + corr (coeffs L) (coeffs M) := by
  rw [Found.coeffs_mul]
  simp only [monoProd_eq, Finset.sum_add_distrib]
  congr 1
  conv_rhs => rw [(coeffs L).as_sum_support, (coeffs M).as_sum_support, Finset.sum_mul_sum]
  simp only [monomial_mul_monomial]

theorem bnd_corr {a b : ℤ} {P Q : Kt[X]} (hP : Bnd (ρ := ρ) (σ := σ) a P)
    (hQ : Bnd (ρ := ρ) (σ := σ) b Q) : Bnd (ρ := ρ) (σ := σ) (a + b - (ρ + σ)) (corr P Q) := by
  refine bnd_sum _ _ fun j _ => bnd_sum _ _ fun k _ => bnd_sum _ _ fun i hi => ?_
  refine bnd_nsmul (bnd_monomial ?_) _
  have hij : i + 1 ≤ j := Finset.mem_range.mp hi
  have h1 := le_index (hP j) hij
  have h2 := le_iterate (hQ k) (i + 1)
  refine le_mono (le_mul h1 h2) ?_
  push_cast
  nlinarith [Int.natCast_nonneg (ρ + σ), Int.natCast_nonneg i, Int.natCast_nonneg ρ,
    Int.natCast_nonneg σ]

theorem bnd_mul {a b : ℤ} {P Q : Kt[X]} (hP : Bnd (ρ := ρ) (σ := σ) a P)
    (hQ : Bnd (ρ := ρ) (σ := σ) b Q) : Bnd (ρ := ρ) (σ := σ) (a + b) (P * Q) := by
  rw [P.as_sum_support, Q.as_sum_support, Finset.sum_mul_sum]
  refine bnd_sum _ _ fun j _ => bnd_sum _ _ fun k _ => ?_
  rw [monomial_mul_monomial]
  exact bnd_monomial (le_mul (hP j) (hQ k))

theorem bnd_coeffs_mul {a b : ℤ} {L M : Rt} (hL : Bnd (ρ := ρ) (σ := σ) a (coeffs L))
    (hM : Bnd (ρ := ρ) (σ := σ) b (coeffs M)) : Bnd (ρ := ρ) (σ := σ) (a + b) (coeffs (L * M)) := by
  rw [coeffs_mul_decomp]
  refine bnd_add (bnd_mul hL hM) (fun N => le_mono (bnd_corr hL hM N) ?_)
  have : (0 : ℤ) ≤ ρ + σ := by positivity
  linarith

/-- The weight-`(a+b)` part of a product of operators of weights `≤ a`, `≤ b`. -/
theorem symbK_coeffs_mul (hρ : 1 ≤ ρ) {a b : ℤ} {L M : Rt} (hL : Bnd (ρ := ρ) (σ := σ) a (coeffs L))
    (hM : Bnd (ρ := ρ) (σ := σ) b (coeffs M)) :
    symbK ρ σ (a + b) (coeffs (L * M)) = symbK ρ σ a (coeffs L) * symbK ρ σ b (coeffs M) := by
  have hc := bnd_corr hL hM
  rw [coeffs_mul_decomp, symbK_add hρ (bnd_mul hL hM) (fun N => le_mono (hc N) (by omega)),
    symbK_eq_zero_of_lt hρ (fun N => le_mono (hc N) (by omega)), add_zero, symbK_mul hρ hL hM]

theorem ℓR_mul (hρ : 1 ≤ ρ) {L M : Rt} (hL : L ≠ 0) (hM : M ≠ 0) :
    ℓR ρ σ (L * M) = ℓR ρ σ L * ℓR ρ σ M := by
  rw [ℓR, vR_mul ρ σ L M hL hM, symbK_coeffs_mul hρ (bnd_vR L) (bnd_vR M)]; rfl

end DC1.GGV
