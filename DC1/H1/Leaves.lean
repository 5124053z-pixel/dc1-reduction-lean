import Mathlib

/-!
# Self-contained leaves of the H1 tree

* `no_findim_comm` : the core of Lemma `C:lem:K2` (K2) — a nonzero finite-dimensional space
  carries no pair `X, Y` with `[X, Y] = 1` (`tr [X, Y] = 0`).
* `twlat_step4` : Step 4 of Lemma `C:lem:twlat`: if `λ ≠ 0, 1` and `λ^N (Q(N) + 1/(1-λ)) = c` for all
  large `N` with `Q` a polynomial, then `c = 0`.
* `not_isIntegral_inv_one_sub` : the core of Corollary `C:cor:prime`: for a primitive `p`-th root of
  unity `ζ` (`p` prime), `1/(1 - ζ)` is not an algebraic integer.
* `cor_prime_core` : hence no finite sum of integer powers of `ζ` equals `-1/(1-ζ)`.
-/

namespace DC1.H1Leaves

open Polynomial

/-- Core of K2 (`C:lem:K2`): on a finite-dimensional `ℂ`-space, `XY - YX = 1` forces `V = 0`. -/
theorem no_findim_comm {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (X Y : V →ₗ[ℂ] V) (h : X * Y - Y * X = 1) : Subsingleton V := by
  have ht := congrArg (LinearMap.trace ℂ V) h
  rw [map_sub, LinearMap.trace_mul_comm, sub_self, LinearMap.trace_one] at ht
  have h0 : Module.finrank ℂ V = 0 := by exact_mod_cast ht.symm
  exact Module.finrank_zero_iff.1 h0

/-- Step 4 of `C:lem:twlat`. -/
theorem twlat_step4 (l : ℂ) (hl0 : l ≠ 0) (hl1 : l ≠ 1) (Q : ℂ[X]) (c : ℂ) (N₀ : ℕ)
    (h : ∀ N : ℕ, N₀ ≤ N → l ^ N * (Q.eval (N : ℂ) + 1 / (1 - l)) = c) : c = 0 := by
  set R : ℂ[X] := Q + C (1 / (1 - l)) with hR
  have hRe : ∀ N : ℕ, N₀ ≤ N → l ^ N * R.eval (N : ℂ) = c := by
    intro N hN; simpa [hR] using h N hN
  -- `l R(N+1) = R(N)` for large `N`
  set D : ℂ[X] := C l * R.comp (X + C 1) - R with hD
  have hDroot : ∀ N : ℕ, N₀ ≤ N → D.IsRoot (N : ℂ) := by
    intro N hN
    have h1 := hRe N hN
    have h2 := hRe (N + 1) (by omega)
    simp only [IsRoot, hD, eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X]
    have h2' : l ^ N * (l * R.eval ((N : ℂ) + 1)) = l ^ N * R.eval (N : ℂ) := by
      rw [h1, ← h2]; push_cast; ring
    have := mul_left_cancel₀ (pow_ne_zero N hl0) h2'
    rw [this, sub_self]
  have hD0 : D = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + N₀ : ℕ) : ℂ))
    · intro m n hmn
      have : ((m + N₀ : ℕ) : ℂ) = ((n + N₀ : ℕ) : ℂ) := hmn
      have := Nat.cast_injective this
      omega
    · intro n; exact hDroot (n + N₀) (by omega)
  -- leading coefficients: `l · lc R = lc R`, so `R = 0`
  have hR0 : R = 0 := by
    by_contra hR0
    have hlc : (R.comp (X + C 1)).leadingCoeff = R.leadingCoeff := by
      rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
        leadingCoeff_X_add_C, one_pow, mul_one]
    have hdeg : (R.comp (X + C 1)).natDegree = R.natDegree := by
      rw [natDegree_comp, natDegree_X_add_C, mul_one]
    have hc := congrArg (fun p => p.coeff R.natDegree) hD0
    simp only [hD, coeff_sub, coeff_C_mul, coeff_zero] at hc
    have e1 : (R.comp (X + C 1)).coeff R.natDegree = R.leadingCoeff := by
      rw [← hdeg]; exact hlc
    rw [e1] at hc
    have : R.leadingCoeff * (l - 1) = 0 := by
      have : (R.coeff R.natDegree) = R.leadingCoeff := rfl
      rw [this] at hc; linear_combination hc
    rcases mul_eq_zero.1 this with h' | h'
    · exact hR0 (leadingCoeff_eq_zero.1 h')
    · exact hl1 (sub_eq_zero.1 h')
  have := hRe N₀ le_rfl
  rw [hR0, eval_zero, mul_zero] at this
  exact this.symm

/-- Core of `C:cor:prime`: `1/(1 - ζ)` is not an algebraic integer. -/
theorem not_isIntegral_inv_one_sub {ζ : ℂ} {p : ℕ} [hp : Fact p.Prime]
    (hζ : IsPrimitiveRoot ζ p) : ¬ IsIntegral ℤ (1 - ζ)⁻¹ := by
  intro hu
  have hp0 : 0 < p := hp.out.pos
  have ratio : ∀ μ ∈ primitiveRoots p ℂ, IsIntegral ℤ ((1 - ζ) / (1 - μ)) := by
    intro μ hμ
    rw [mem_primitiveRoots hp0] at hμ
    have : NeZero p := ⟨hp0.ne'⟩
    obtain ⟨m, -, hm⟩ := hμ.eq_pow_of_pow_eq_one hζ.pow_eq_one
    have hμ1 : μ ≠ 1 := hμ.ne_one hp.out.one_lt
    have hsub : (1 : ℂ) - μ ≠ 0 := sub_ne_zero.2 (Ne.symm hμ1)
    have : (1 - ζ) / (1 - μ) = ∑ i ∈ Finset.range m, μ ^ i := by
      rw [← hm, div_eq_iff hsub]
      have := geom_sum_mul μ m
      linear_combination this
    rw [this]
    exact IsIntegral.sum _ (fun i _ => (hμ.isIntegral hp0).pow i)
  have hprod : ∏ μ ∈ primitiveRoots p ℂ, (1 - μ) = p := by
    have h := congrArg (eval 1) (cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
    rw [eval_one_cyclotomic_prime, eval_prod] at h
    simpa using h.symm
  have hζ1 : (1 : ℂ) - ζ ≠ 0 := sub_ne_zero.2 (Ne.symm (hζ.ne_one hp.out.one_lt))
  have hint : IsIntegral ℤ ((p : ℂ)⁻¹) := by
    have : (p : ℂ)⁻¹ = ∏ μ ∈ primitiveRoots p ℂ, ((1 - ζ)⁻¹ * ((1 - ζ) / (1 - μ))) := by
      rw [← hprod, ← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl
      intro μ _
      rw [inv_mul_eq_div, div_div_cancel_left' hζ1]
    rw [this]
    exact IsIntegral.prod _ (fun μ hμ => hu.mul (ratio μ hμ))
  have hq : IsIntegral ℤ ((p : ℚ)⁻¹) := by
    rw [← isIntegral_algebraMap_iff (B := ℂ)]
    simpa using hint
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq
  have hn' : (n : ℚ) * p = 1 := by
    simp only [algebraMap_int_eq, eq_intCast] at hn
    rw [hn]; field_simp
  have hz : n * (p : ℤ) = 1 := by exact_mod_cast hn'
  have hu' : IsUnit (p : ℤ) := IsUnit.of_mul_eq_one_right _ hz
  rcases Int.isUnit_iff.1 hu' with h | h
  · have : p = 1 := by exact_mod_cast h
    exact hp.out.one_lt.ne' this
  · have : (0 : ℤ) ≤ p := Int.natCast_nonneg p
    omega

/-- `C:cor:prime` (algebraic part): no finite sum of integer powers of a primitive `p`-th root of
unity `ζ` equals `-1/(1 - ζ)`. -/
theorem cor_prime_core {ζ : ℂ} {p : ℕ} [hp : Fact p.Prime] (hζ : IsPrimitiveRoot ζ p)
    (S : Finset ℤ) : ∑ n ∈ S, ζ ^ n ≠ -(1 - ζ)⁻¹ := by
  intro h
  have hp0 : 0 < p := hp.out.pos
  have hζi : IsIntegral ℤ ζ := hζ.isIntegral hp0
  have hζu : ζ ≠ 0 := hζ.ne_zero hp0.ne'
  have hinv : IsIntegral ℤ ζ⁻¹ := by
    have : ζ⁻¹ = ζ ^ (p - 1) := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hζu, ← pow_succ, Nat.sub_add_cancel hp0,
        hζ.pow_eq_one]
    rw [this]; exact hζi.pow _
  have hS : IsIntegral ℤ (∑ n ∈ S, ζ ^ n) := by
    apply IsIntegral.sum
    intro n _
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast]; exact hζi.pow k
    · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hinv.pow k
  rw [h] at hS
  exact not_isIntegral_inv_one_sub hζ (by simpa using hS.neg)

end DC1.H1Leaves
