import DC1.H1D.Sum

/-!
# H1D: (S1) Taylor `Π f = (f ∘ χ̃) Π`

Both sides are sums over `(j, k)` of `m h^{j+k} f^{(j)} ∂^k / (j! k!)`: the left side via
the Leibniz rule, the right side via the Cauchy product of two shift-convergent sums.
-/

set_option maxHeartbeats 400000

noncomputable section

namespace DC1.H1Skew

open Polynomial
open DC1.HalfInt (Ψ Dinf)

theorem cf_smul (c : ℂ) (x : SX) (k : ℤ) : cf (c • x) k = c • cf x k := rfl

theorem Low.smul {x : SX} {s : ℤ} (h : Low x s) (c : ℂ) : Low (c • x) s := fun k hk => by
  rw [cf_smul, h k hk, smul_zero]

theorem smul_mul_S (c : ℂ) (x y : SX) : (c • x) * y = c • (x * y) := by
  ext m
  have hx := low_ord x
  have hy := low_ord y
  set W := Finset.Ico (ord y) (m - ord x + 1)
  have hW : ∀ j, ord y ≤ j → j + ord x ≤ m → j ∈ W := fun j h1 h2 => by
    rw [Finset.mem_Ico]; omega
  rw [cf_smul, cf_mul_window (hx.smul c) hy W hW, cf_mul_window hx hy W hW, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [term, term, cf_smul, Algebra.smul_def, map_mul, AlgEquiv.commutes, Algebra.smul_def, mul_assoc]

theorem mul_smul_S (c : ℂ) (x y : SX) : x * (c • y) = c • (x * y) := by
  ext m
  have hx := low_ord x
  have hy := low_ord y
  set W := Finset.Ico (ord y) (m - ord x + 1)
  have hW : ∀ j, ord y ≤ j → j + ord x ≤ m → j ∈ W := fun j h1 h2 => by
    rw [Finset.mem_Ico]; omega
  rw [cf_smul, cf_mul_window hx (hy.smul c) W hW, cf_mul_window hx hy W hW, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [term, term, cf_smul, mul_smul_comm]

theorem ofLS_smul (c : ℂ) (u : LaurentSeries ℂ) : ofLS (c • u) = c • ofLS u := by
  ext k
  rw [cf_ofLS, cf_smul, cf_ofLS, HahnSeries.coeff_smul, smul_eq_mul, map_mul, Algebra.smul_def]

theorem ofLS_comm (u v : LaurentSeries ℂ) : ofLS u * ofLS v = ofLS v * ofLS u := by
  rw [← map_mul, ← map_mul, mul_comm]

/-! ## Cauchy product -/

theorem sum_tri_eq {N : ℕ} (c : ℕ × ℕ → Kt) (hc : ∀ p : ℕ × ℕ, N ≤ p.1 + p.2 → c p = 0) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, c (i, j) =
      ∑ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1), c (i, n - i) := by
  rw [← Finset.sum_product', Finset.sum_sigma']
  have e2 : ∑ p ∈ Finset.range N ×ˢ Finset.range N, c p =
      ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N), c p := by
    refine (Finset.sum_filter_of_ne fun p _ hp => ?_).symm
    by_contra h; exact hp (hc p (by omega))
  rw [e2]
  refine Finset.sum_bij' (fun p _ => ⟨p.1 + p.2, p.1⟩) (fun x _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_sigma, Finset.mem_range]; omega
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  · intro p _; ext <;> simp
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    obtain ⟨n, i⟩ := x
    simp only at hx ⊢
    rw [show i + (n - i) = n by omega]
  · intro p _; simp

theorem low_tri (F G : ℕ → SX) (s t : ℤ) (hF : ∀ n, Low (F n) (n + s))
    (hG : ∀ n, Low (G n) (n + t)) (n : ℕ) :
    Low (∑ i ∈ Finset.range (n + 1), F i * G (n - i)) (n + (s + t)) :=
  Low.sum _ fun i hi => by
    rw [Finset.mem_range] at hi
    exact ((hF i).mul (hG (n - i))).mono (by push_cast [show i ≤ n by omega]; omega)

theorem sumS_mul_sumS (F G : ℕ → SX) (s t : ℤ) (hF : ∀ n, Low (F n) (n + s))
    (hG : ∀ n, Low (G n) (n + t)) :
    sumS F s hF * sumS G t hG = sumS (fun n => ∑ i ∈ Finset.range (n + 1), F i * G (n - i))
      (s + t) (low_tri F G s t hF hG) := by
  ext k
  set N : ℕ := (k - s - t).toNat + 1
  set P := ∑ i ∈ Finset.range N, F i
  set Q := ∑ j ∈ Finset.range N, G j
  have e : sumS F s hF * sumS G t hG = P * Q + (sumS F s hF - P) * sumS G t hG +
      P * (sumS G t hG - Q) := by
    simp only [sub_mul, mul_sub]; abel
  rw [e, cf_add, cf_add, ((low_sumS_sub F s hF N).mul (low_sumS G t hG)) k (by omega),
    ((low_partialS F s hF N).mul (low_sumS_sub G t hG N)) k (by omega), add_zero, add_zero,
    cf_sumS_eq' _ _ _ (N := N) (by omega)]
  simp only [P, Q, Finset.sum_mul_sum, cf_sum]
  exact sum_tri_eq (fun p => cf (F p.1 * G p.2) k) fun p hp =>
    ((hF p.1).mul (hG p.2)) k (by push_cast; omega)

/-! ## (S1) -/

/-- `h^j f^{(j)} / j!`. -/
def Eterm (f : LaurentSeries ℂ) (h : PowerSeries ℂ) (j : ℕ) : SX :=
  ofLS (((j.factorial : ℂ)⁻¹) • (psLS h ^ j * Dinf^[j] f))

theorem low_ofLS_of {u : LaurentSeries ℂ} {s : ℤ} (hu : ∀ k < s, u.coeff k = 0) :
    Low (ofLS u) s := fun k hk => by rw [cf_ofLS, hu k hk, map_zero]

theorem low_Eterm (f : LaurentSeries ℂ) (h : PowerSeries ℂ) (j : ℕ) :
    Low (Eterm f h j) (j + f.order) := by
  unfold Eterm
  rw [ofLS_smul]
  refine Low.smul ?_ _
  rw [map_mul, map_pow]
  have h1 : Low (ofLS (psLS h) ^ j) 0 := cf_ofLS_pow_lt h j
  have h2 : Low (ofLS (Dinf^[j] f)) (f.order + j) :=
    low_ofLS_of fun k hk => order_Dinf_iter_ge' f j hk
  exact (h1.mul h2).mono (by omega)

theorem ofLS_compLS (f : LaurentSeries ℂ) (h : PowerSeries ℂ) :
    ofLS (compLS f h) = sumS (Eterm f h) f.order (low_Eterm f h) := by
  ext k
  rw [cf_ofLS, cf_sumS]
  show algebraMap ℂ Kt (∑ j ∈ Finset.range ((k - f.order).toNat + 1),
      (((j.factorial : ℂ)⁻¹) • (psLS h ^ j * Dinf^[j] f)).coeff k) = _
  rw [map_sum]
  rfl

theorem ofLS_mul_dX (a b : LaurentSeries ℂ) (k : ℕ) :
    ofLS a * (ofLS b * dX ^ k) = ofLS (a * b) * dX ^ k := by
  rw [← mul_assoc, ← map_mul]

theorem fact_coef (n i : ℕ) (hi : i ≤ n) :
    ((n.factorial : ℂ)⁻¹ * ((n.choose i : ℕ) : ℂ)) =
      ((i.factorial : ℂ)⁻¹ * ((n - i).factorial : ℂ)⁻¹) := by
  have e' : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h0 : ((n.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  rw [← e']
  field_simp

theorem ring_part (m h : PowerSeries ℂ) (f : LaurentSeries ℂ) (n i : ℕ) (hi : i ≤ n) :
    ofLS (psLS m) * ofLS (psLS h) ^ n * (ofLS (Dinf^[i] f) * dX ^ (n - i)) =
      ofLS (psLS h ^ i * Dinf^[i] f) * (ofLS (psLS m) * ofLS (psLS h) ^ (n - i) * dX ^ (n - i)) := by
  simp only [← map_pow, ← map_mul, ← mul_assoc]
  congr 2
  conv_lhs => rw [show n = i + (n - i) by omega]
  simp only [map_mul, map_pow, pow_add]
  ring

theorem substTerm_mul_ofLS (m h : PowerSeries ℂ) (f : LaurentSeries ℂ) (n : ℕ) :
    substTerm m h n * ofLS f =
      ∑ i ∈ Finset.range (n + 1), Eterm f h i * substTerm m h (n - i) := by
  rw [substTerm, smul_mul_S, mul_assoc, dX_pow_mul_ofLS', Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [mul_smul_S, smul_smul, Eterm, substTerm, ofLS_smul, smul_mul_S, mul_smul_S, smul_smul,
    fact_coef n i (by omega), ring_part m h f n i (by omega)]

theorem subst_mul_ofLS' (m h : PowerSeries ℂ) (f : LaurentSeries ℂ) :
    subst m h * ofLS f = ofLS (compLS f h) * subst m h := by
  rw [subst_eq_sumS', sumS_mul', ofLS_compLS, sumS_mul_sumS]
  exact sumS_congr _ _ (substTerm_mul_ofLS m h f)

end DC1.H1Skew
