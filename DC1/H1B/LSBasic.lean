import DC1.H1.Band
import Mathlib.RingTheory.HahnSeries.HEval
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Basic facts on `ℂ((ξ))`: balls vs order, `∂` as a derivation, `lser ∘ d/dx = ∂ ∘ lser`.
-/

noncomputable section

namespace DC1.H1B

open DC1 DC1.HalfInt DC1.H1Band Polynomial

theorem coeff_order_ne {u : LS} (hu : u ≠ 0) : u.coeff u.order ≠ 0 :=
  fun h => hu (HahnSeries.coeff_order_eq_zero.1 h)

theorem mem_ballLS_iff {n : ℤ} {u : LS} (hu : u ≠ 0) : u ∈ ballLS n ↔ n ≤ u.order := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact coeff_order_ne hu (h _ h')
  · intro h m hm
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hm h)

theorem zero_mem_ballLS (n : ℤ) : (0 : LS) ∈ ballLS n := (ballLS n).zero_mem

theorem ballLS_mono {m n : ℤ} (h : m ≤ n) {u : LS} (hu : u ∈ ballLS n) : u ∈ ballLS m :=
  fun k hk => hu k (lt_of_lt_of_le hk h)

theorem mul_mem_ballLS {m n : ℤ} {u v : LS} (hu : u ∈ ballLS m) (hv : v ∈ ballLS n) :
    u * v ∈ ballLS (m + n) := by
  by_cases h0 : u = 0
  · rw [h0, zero_mul]; exact zero_mem_ballLS _
  by_cases h1 : v = 0
  · rw [h1, mul_zero]; exact zero_mem_ballLS _
  rw [mem_ballLS_iff (mul_ne_zero h0 h1), HahnSeries.order_mul h0 h1]
  exact add_le_add ((mem_ballLS_iff h0).1 hu) ((mem_ballLS_iff h1).1 hv)

theorem single_mem_ballLS {n m : ℤ} (h : m ≤ n) (c : ℂ) : HahnSeries.single n c ∈ ballLS m :=
  fun k hk => by rw [HahnSeries.coeff_single, if_neg (by omega)]

theorem one_mem_ballLS : (1 : LS) ∈ ballLS 0 := single_mem_ballLS le_rfl 1

theorem dLS_mem_ballLS {n : ℤ} {u : LS} (hu : u ∈ ballLS n) : dLS u ∈ ballLS (n - 1) :=
  fun m hm => by rw [dLS_coeff, hu _ (by omega), mul_zero]

/-- `∂` maps `ℂ[[ξ]]` to itself. -/
theorem dLS_mem_ballLS_zero {u : LS} (hu : u ∈ ballLS 0) : dLS u ∈ ballLS 0 := fun m hm => by
  rw [dLS_coeff]
  rcases (show m = -1 ∨ m < -1 by omega) with h | h
  · subst h; norm_num
  · rw [hu _ (by omega), mul_zero]

theorem dLS_mul (u v : LS) : dLS (u * v) = u * dLS v + v * dLS u := by
  show tinv * thetaL 0 (u * v) = u * (tinv * thetaL 0 v) + v * (tinv * thetaL 0 u)
  rw [thetaL_zero_mul]; ring

theorem dLS_pow (u : LS) (n : ℕ) : dLS (u ^ n) = (n : LS) * u ^ (n - 1) * dLS u := by
  induction n with
  | zero =>
    rw [pow_zero]; simp only [Nat.cast_zero, zero_mul]
    ext m; rw [dLS_coeff]
    by_cases h : m + 1 = 0
    · have : (m : ℂ) + 1 = 0 := by exact_mod_cast h
      rw [this, zero_mul]; rfl
    · rw [show (1 : LS) = HahnSeries.single 0 1 from rfl, HahnSeries.coeff_single, if_neg h,
        mul_zero]; rfl
  | succ n ih =>
    rw [pow_succ, dLS_mul, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ]; ring

theorem dLS_one : dLS 1 = 0 := by simpa using dLS_pow 1 0

theorem dLS_inv {u : LS} (hu : u ≠ 0) : dLS u⁻¹ = -(u⁻¹ ^ 2 * dLS u) := by
  have h := dLS_mul u u⁻¹
  rw [mul_inv_cancel₀ hu, dLS_one] at h
  have : dLS u⁻¹ = u⁻¹ * (u * dLS u⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
  rw [this, show u * dLS u⁻¹ = -(u⁻¹ * dLS u) by linear_combination -h]
  ring

theorem lser_dKt (c : Kt) : lser (dKt c) = dLS (lser c) := by
  show _ = tinv * thetaL 0 (lser c)
  rw [thetaL_lser, ← mul_assoc, tinv_mul_tone, one_mul]

theorem dLS_single (n : ℤ) (c : ℂ) :
    dLS (HahnSeries.single n c) = HahnSeries.single (n - 1) ((n : ℂ) * c) := by
  ext m
  rw [dLS_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases h : m = n - 1
  · subst h; rw [if_pos (by ring), if_pos rfl]; push_cast; ring_nf
  · rw [if_neg (by omega), if_neg h, mul_zero]

/-- A power series with vanishing derivative is constant. -/
theorem eq_C_of_dLS_eq_zero {u : LS} (hu : u ∈ ballLS 0) (hd : dLS u = 0) :
    u = HahnSeries.C (u.coeff 0) := by
  ext m
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases h : m = 0
  · subst h; simp
  rw [if_neg h]
  rcases (show m < 0 ∨ 0 < m by omega) with h' | h'
  · exact hu m h'
  · have := congrArg (fun w => HahnSeries.coeff w (m - 1)) hd
    simp only [dLS_coeff, HahnSeries.coeff_zero, sub_add_cancel] at this
    have hm : ((m - 1 : ℤ) : ℂ) + 1 ≠ 0 := by push_cast; ring_nf; exact_mod_cast h
    exact (mul_eq_zero.1 this).resolve_left hm

/-- `u ∈ ℂ[[ξ]]` with `u(0) ≠ 0` has order `0`. -/
theorem order_eq_zero_of {u : LS} (hu : u ∈ ballLS 0) (h0 : u.coeff 0 ≠ 0) : u.order = 0 := by
  have hne : u ≠ 0 := fun h => h0 (by rw [h]; rfl)
  exact le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ((mem_ballLS_iff hne).1 hu)

/-- Units of `ℂ[[ξ]]`. -/
def IsU0 (u : LS) : Prop := u ∈ ballLS 0 ∧ u.coeff 0 ≠ 0

theorem IsU0.ne_zero {u : LS} (h : IsU0 u) : u ≠ 0 := fun e => h.2 (by rw [e]; rfl)

theorem IsU0.order {u : LS} (h : IsU0 u) : u.order = 0 := order_eq_zero_of h.1 h.2

theorem isU0_iff {u : LS} : IsU0 u ↔ u ≠ 0 ∧ u.order = 0 := by
  refine ⟨fun h => ⟨h.ne_zero, h.order⟩, fun ⟨h1, h2⟩ => ⟨(mem_ballLS_iff h1).2 h2.ge, ?_⟩⟩
  have := coeff_order_ne h1
  rwa [h2] at this

theorem IsU0.mul {u v : LS} (hu : IsU0 u) (hv : IsU0 v) : IsU0 (u * v) := by
  rw [isU0_iff] at *
  exact ⟨mul_ne_zero hu.1 hv.1, by rw [HahnSeries.order_mul hu.1 hv.1, hu.2, hv.2, add_zero]⟩

theorem IsU0.inv {u : LS} (hu : IsU0 u) : IsU0 u⁻¹ := by
  rw [isU0_iff] at *
  refine ⟨inv_ne_zero hu.1, ?_⟩
  have h := HahnSeries.order_mul (inv_ne_zero hu.1) hu.1
  rw [inv_mul_cancel₀ hu.1, HahnSeries.order_one, hu.2, add_zero] at h
  exact h.symm

theorem IsU0.pow {u : LS} (hu : IsU0 u) (n : ℕ) : IsU0 (u ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨one_mem_ballLS, by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul hu

theorem IsU0.coeff_mul {u v : LS} (hu : u ∈ ballLS 0) (hv : v ∈ ballLS 0) :
    (u * v).coeff 0 = u.coeff 0 * v.coeff 0 := by
  rw [HahnSeries.coeff_mul]
  rw [Finset.sum_eq_single (0, 0)]
  · intro ij hij hne
    rw [Finset.mem_addAntidiagonal] at hij
    obtain ⟨h1, h2, h3⟩ := hij
    have a1 : 0 ≤ ij.1 := by
      by_contra h; exact h1 (hu _ (by omega))
    have a2 : 0 ≤ ij.2 := by
      by_contra h; exact h2 (hv _ (by omega))
    exact absurd (Prod.ext (by omega) (by omega)) hne
  · intro h
    rw [Finset.mem_addAntidiagonal] at h
    by_contra h'
    apply h
    refine ⟨?_, ?_, by simp⟩
    · intro e; simp only [HahnSeries.mem_support] at e
      exact h' (by rw [show u.coeff (0,0).1 = 0 from e, zero_mul])
    · intro e; simp only [HahnSeries.mem_support] at e
      exact h' (by rw [show v.coeff (0,0).2 = 0 from e, mul_zero])

end DC1.H1B
