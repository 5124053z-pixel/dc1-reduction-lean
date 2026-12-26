import Mathlib

/-!
# The polynomial cores of W1 and W2 (Propositions `C:prop:W1`, `C:prop:W2`)

* `W1_core` : if `φ̂(θ-k) c(θ) - c(θ+w) φ̂(θ)` is a polynomial for `c = p/q` (`p, q` coprime),
  (Hη) holds for `φ̂`, `e ∣ w` and `e ∤ k`, then `q` is constant (`c` is a polynomial).
* `W2_top_coeff` / `W2_degree` : the coefficient of `θ^{a+d-1}` in
  `φ̂(θ-k) n(θ) - n(θ+w) φ̂(θ)` is `-(k a + w d) lc(φ̂) lc(n)`; hence if this polynomial has degree
  `≤ a = deg φ̂` then `deg n ≤ 1`.
-/

namespace DC1.H1W

open Polynomial

/-- (Hη) for `φ`: two roots with integer difference differ by a multiple of `e`. -/
def HetaPoly (φ : ℂ[X]) (e : ℕ) : Prop :=
  ∀ ρ ρ' : ℂ, φ.IsRoot ρ → φ.IsRoot ρ' → ∀ m : ℤ, ρ - ρ' = m → (e : ℤ) ∣ m

/-- **W1, polynomial core.** -/
theorem W1_core (φ p q r : ℂ[X]) (k w e : ℕ) (hw : 1 ≤ w) (hq : q ≠ 0) (hcop : IsCoprime p q)
    (heq : φ.comp (X - C (k : ℂ)) * p * q.comp (X + C (w : ℂ)) - p.comp (X + C (w : ℂ)) * q * φ =
      -r * q * q.comp (X + C (w : ℂ)))
    (hη : HetaPoly φ e) (hew : e ∣ w) (hek : ¬ e ∣ k) : q.natDegree = 0 := by
  classical
  by_contra hdeg
  obtain ⟨α₀, hα₀⟩ := IsAlgClosed.exists_root q (by
    rw [Polynomial.degree_eq_natDegree hq]; exact_mod_cast hdeg)
  -- roots of `q` in the class `α₀ + wℤ`
  set R := q.roots.toFinset.filter (fun ρ => ∃ j : ℤ, ρ = α₀ + j * w)
  have hα₀R : α₀ ∈ R := by
    rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hq]
    exact ⟨hα₀, 0, by simp⟩
  have hne : R.Nonempty := ⟨α₀, hα₀R⟩
  have hmemR : ∀ ρ ∈ R, q.IsRoot ρ ∧ ∃ j : ℤ, ρ = α₀ + j * w := fun ρ hρ => by
    rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hq] at hρ; exact hρ
  have hwpos : (0 : ℝ) < w := by exact_mod_cast hw
  obtain ⟨α, hαR, hαmax⟩ := Finset.exists_max_image R (fun ρ => ρ.re) hne
  obtain ⟨β, hβR, hβmin⟩ := Finset.exists_min_image R (fun ρ => ρ.re) hne
  obtain ⟨hαq, jα, hjα⟩ := hmemR α hαR
  obtain ⟨hβq, jβ, hjβ⟩ := hmemR β hβR
  -- `α + w` and `β - w` are not roots of `q`
  have hαw : ¬ q.IsRoot (α + w) := by
    intro h
    have hmem : α + w ∈ R := by
      rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hq]
      exact ⟨h, jα + 1, by rw [hjα]; push_cast; ring⟩
    have := hαmax _ hmem
    simp at this; linarith
  have hβw : ¬ q.IsRoot (β - w) := by
    intro h
    have hmem : β - w ∈ R := by
      rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hq]
      exact ⟨h, jβ - 1, by rw [hjβ]; push_cast; ring⟩
    have := hβmin _ hmem
    simp at this; linarith
  -- `p` does not vanish at roots of `q`
  have hp : ∀ ρ, q.IsRoot ρ → p.eval ρ ≠ 0 := by
    intro ρ hρ hpρ
    obtain ⟨u, v, huv⟩ := hcop
    have := congrArg (eval ρ) huv
    rw [eval_add, eval_mul, eval_mul, hpρ, hρ.eq_zero, eval_one] at this
    simp at this
  -- evaluate at `α` and at `β - w`
  have h1 := congrArg (eval α) heq
  simp only [eval_sub, eval_mul, eval_comp, eval_add, eval_X, eval_C, eval_neg,
    hαq.eq_zero, mul_zero, zero_mul, sub_zero, neg_zero] at h1
  have hφ1 : φ.IsRoot (α - k) := by
    have h1' : eval (α - k) φ * eval α p * eval (α + w) q = 0 := h1
    rcases mul_eq_zero.1 h1' with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h (hp α hαq)
    · exact absurd h hαw
  have h2 := congrArg (eval (β - w)) heq
  simp only [eval_sub, eval_mul, eval_comp, eval_add, eval_X, eval_C, eval_neg,
    sub_add_cancel, hβq.eq_zero, mul_zero, zero_mul, zero_sub, neg_zero] at h2
  have hφ2 : φ.IsRoot (β - w) := by
    have h2' : eval β p * eval (β - w) q * eval (β - w) φ = 0 := by
      have := neg_eq_zero.1 h2; exact this
    rcases mul_eq_zero.1 h2' with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (hp β hβq)
      · exact absurd h hβw
    · exact h
  -- the two roots of `φ` differ by `(jα - jβ + 1) w - k`
  have hd := hη _ _ hφ1 hφ2 ((jα - jβ + 1) * w - k) (by rw [hjα, hjβ]; push_cast; ring)
  have hew' : (e : ℤ) ∣ (jα - jβ + 1) * w := Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 hew) _
  have : (e : ℤ) ∣ (k : ℤ) := by
    have := (Int.dvd_sub hew' hd)
    simpa using this
  exact hek (Int.natCast_dvd_natCast.1 this)

/-! ## W2 -/

/-- `p(X + c) = p + c p' + R` with `R` of degree `≤ deg p - 2` (coefficients vanish from
`deg p - 1` on). -/
theorem comp_X_add_C_coeff (p : ℂ[X]) (c : ℂ) (m : ℕ) (hm : p.natDegree ≤ m + 1) :
    (p.comp (X + C c)).coeff m = p.coeff m + c * (derivative p).coeff m := by
  rw [comp_eq_sum_left, Polynomial.sum_def, finset_sum_coeff, coeff_derivative]
  have hsupp : ∀ i ∈ p.support, i ≤ m + 1 := fun i hi => (le_natDegree_of_mem_supp i hi).trans hm
  have key : ∀ i ∈ p.support, (C (p.coeff i) * (X + C c) ^ i).coeff m =
      p.coeff i * (if i = m then 1 else 0) + c * (p.coeff i * (if i = m + 1 then (m + 1 : ℂ) else 0)) := by
    intro i hi
    rw [coeff_C_mul, coeff_X_add_C_pow]
    have := hsupp i hi
    rcases Nat.lt_or_ge i m with h | h
    · rw [Nat.choose_eq_zero_of_lt h, if_neg (by omega), if_neg (by omega)]; simp
    · rcases Nat.eq_or_lt_of_le h with h | h
      · subst h; simp
      · have : i = m + 1 := by omega
        subst this
        rw [if_neg (by omega), if_pos rfl, show m + 1 - m = 1 by omega, Nat.choose_succ_self_right]
        push_cast; ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  congr 1
  · split_ifs with h
    · rfl
    · exact (notMem_support_iff.1 h).symm
  · congr 1
    split_ifs with h
    · push_cast; ring
    · rw [notMem_support_iff.1 h]; ring

theorem coeff_mul_eq_zero_of {P Q : ℂ[X]} {A B N : ℕ} (hP : ∀ m, A < m → P.coeff m = 0)
    (hQ : ∀ m, B < m → Q.coeff m = 0) (hN : A + B < N) : (P * Q).coeff N = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rcases Nat.lt_or_ge A x.1 with h | h
  · rw [hP _ h, zero_mul]
  · rw [hQ _ (by omega), mul_zero]

/-- The top coefficient in W2. -/
theorem W2_top_coeff (φ n : ℂ[X]) (k w : ℂ) (ha : 1 ≤ φ.natDegree) :
    (φ.comp (X - C k) * n - n.comp (X + C w) * φ).coeff (φ.natDegree + n.natDegree - 1) =
      -(k * φ.natDegree + w * n.natDegree) * φ.leadingCoeff * n.leadingCoeff := by
  set a := φ.natDegree with ha_eq
  set d := n.natDegree with hd_eq
  -- decompose the shifted polynomials
  set Rφ := φ.comp (X - C k) - φ + C k * derivative φ
  set Rn := n.comp (X + C w) - n - C w * derivative n
  have hRφ : ∀ m, a ≤ m + 1 → Rφ.coeff m = 0 := by
    intro m hm
    have := comp_X_add_C_coeff φ (-k) m hm
    have hX : (X : ℂ[X]) - C k = X + C (-k) := by rw [map_neg, sub_eq_add_neg]
    simp only [Rφ, hX, coeff_add, coeff_sub, coeff_C_mul, this]; ring
  have hRn : ∀ m, d ≤ m + 1 → Rn.coeff m = 0 := by
    intro m hm
    simp only [Rn, coeff_sub, coeff_C_mul, comp_X_add_C_coeff n w m hm]; ring
  have hexp : φ.comp (X - C k) * n - n.comp (X + C w) * φ =
      Rφ * n - Rn * φ - C k * (derivative φ * n) - C w * (derivative n * φ) := by
    simp only [Rφ, Rn]; ring
  have hφhi : ∀ m, a < m → φ.coeff m = 0 := fun m hm => coeff_eq_zero_of_natDegree_lt hm
  have hnhi : ∀ m, d < m → n.coeff m = 0 := fun m hm => coeff_eq_zero_of_natDegree_lt hm
  have t1 : (Rφ * n).coeff (a + d - 1) = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rcases Nat.lt_or_ge (x.1 + 1) a with h | h
    · rw [hnhi _ (by omega), mul_zero]
    · rw [hRφ _ h, zero_mul]
  have t2 : (Rn * φ).coeff (a + d - 1) = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rcases Nat.lt_or_ge (x.1 + 1) d with h | h
    · rw [hφhi _ (by omega), mul_zero]
    · rw [hRn _ h, zero_mul]
  have t3 : (derivative φ * n).coeff (a + d - 1) = a * φ.leadingCoeff * n.leadingCoeff := by
    rw [show a + d - 1 = (a - 1) + d by omega,
      coeff_mul_add_eq_of_natDegree_le (natDegree_derivative_le φ) le_rfl, coeff_derivative,
      show a - 1 + 1 = a by omega]
    simp only [leadingCoeff]
    rw [← ha_eq, ← hd_eq, Nat.cast_sub ha]; push_cast; ring
  have t4 : (derivative n * φ).coeff (a + d - 1) = d * φ.leadingCoeff * n.leadingCoeff := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · rw [hd, Nat.cast_zero, zero_mul, zero_mul]
      have : derivative n = 0 := by
        rw [eq_C_of_natDegree_eq_zero hd, derivative_C]
      rw [this, zero_mul, coeff_zero]
    · rw [show a + d - 1 = (d - 1) + a by omega,
        coeff_mul_add_eq_of_natDegree_le (natDegree_derivative_le n) le_rfl, coeff_derivative,
        show d - 1 + 1 = d by omega]
      simp only [leadingCoeff]
      rw [← ha_eq, ← hd_eq, Nat.cast_sub hd]; push_cast; ring
  rw [hexp, coeff_sub, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, t1, t2, t3, t4]
  ring

/-- **W2, degree core**: if `φ̂(θ-k) n(θ) - n(θ+w) φ̂(θ)` has degree `≤ deg φ̂`, with `k ≥ 1`,
`deg φ̂ ≥ 1`, `w ≥ 0`, then `deg n ≤ 1`. -/
theorem W2_degree (φ n : ℂ[X]) (k w : ℕ) (hk : 1 ≤ k) (ha : 1 ≤ φ.natDegree) (hn : n ≠ 0)
    (h : (φ.comp (X - C (k : ℂ)) * n - n.comp (X + C (w : ℂ)) * φ).natDegree ≤ φ.natDegree) :
    n.natDegree ≤ 1 := by
  by_contra hd
  push Not at hd
  have hφ : φ ≠ 0 := by rintro rfl; simp at ha
  have htop := W2_top_coeff φ n k w ha
  have hne : -((k : ℂ) * φ.natDegree + w * n.natDegree) * φ.leadingCoeff * n.leadingCoeff ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ (leadingCoeff_ne_zero.2 hφ)) (leadingCoeff_ne_zero.2 hn)
    have : (0 : ℝ) < k * φ.natDegree + w * n.natDegree := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have : (1 : ℝ) ≤ φ.natDegree := by exact_mod_cast ha
      positivity
    intro h0
    have h0' : ((k : ℂ) * φ.natDegree + w * n.natDegree) = 0 := neg_eq_zero.1 h0
    have : ((k * φ.natDegree + w * n.natDegree : ℝ) : ℂ) = 0 := by push_cast; exact h0'
    exact absurd (Complex.ofReal_eq_zero.1 this) (ne_of_gt ‹_›)
  rw [← htop] at hne
  have := le_natDegree_of_ne_zero hne
  omega

end DC1.H1W
