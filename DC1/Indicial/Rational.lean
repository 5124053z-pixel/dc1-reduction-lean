import DC1.Indicial.Fuchs
import DC1.Indicial.Scalar

/-!
# Corollary `cor:rational`, first half: a root of `f` gives a nonzero log-free solution
-/

noncomputable section

namespace DC1.Indicial

open DC1 Polynomial

theorem lowC_scalN (β : ℂ) (L : Rt) (s n : ℤ) (v : ℂ) :
    lowC (scalN β) L s n v = (shiftPoly L s).eval (β + n) * v := by
  rw [lowC, aeval_scalN, coe_aeval_eq_eval, eval_comp]
  simp [shX]

/-- Proof of `cor:rational`: a root `β` of `f` gives a nonzero solution in `T_β`, obtained by
solving upwards from the highest root position in `β + ℤ`. -/
theorem exists_ker_of_root (β : ℂ) (P : Rt) (s : ℤ) (hlow : HasLowestShift P s)
    (hβ : (shiftPoly P s).eval β = 0) : ∃ u : TV ℂ, u ≠ 0 ∧ act (scalN β) P u = 0 := by
  classical
  set f := shiftPoly P s
  obtain ⟨i, M, -, hwin⟩ := exists_window hlow.1 β
  have hM : 0 < M := (hwin 0 (by simpa using hβ)).2
  let K := M.toNat
  let n₁ := Nat.findGreatest (fun n : ℕ => f.eval (β + n) = 0) K
  have hn₁ : f.eval (β + (n₁ : ℕ)) = 0 :=
    Nat.findGreatest_spec (P := fun n : ℕ => f.eval (β + n) = 0) (Nat.zero_le K)
      (by simpa using hβ)
  have hnot : ∀ m : ℤ, (n₁ : ℤ) + 1 ≤ m → f.eval (β + m) ≠ 0 := by
    intro m hm h0
    have h1 := hwin m h0
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k := ⟨m.toNat, by omega⟩
    have hk : k ≤ K := by omega
    exact Nat.findGreatest_is_greatest (P := fun n : ℕ => f.eval (β + n) = 0)
      (show n₁ < k by omega) hk (by simpa using h0)
  have hsurj : ∀ m ≥ (n₁ : ℤ) + 1, Function.Surjective (lowC (scalN β) P s m) := by
    intro m hm v
    refine ⟨(f.eval (β + m))⁻¹ * v, ?_⟩
    rw [lowC_scalN, ← mul_assoc, mul_inv_cancel₀ (hnot m hm), one_mul]
  let v := sgl (n₁ : ℤ) (1 : ℂ)
  have hv : Ge ((n₁ : ℤ) + 1 + s) (act (scalN β) P v) := by
    intro p hp
    rcases lt_or_eq_of_le (show p ≤ n₁ + s by omega) with h1 | h1
    · exact ge_act _ (HasLowestShift.lowerBd hlow) (ge_sgl _ _) p h1
    · rw [h1, cf_act_low _ (HasLowestShift.lowerBd hlow) (ge_sgl _ _), cf_sgl, if_pos rfl]
      exact (lowC_scalN β P s n₁ 1).trans (by
        rw [Int.cast_natCast, show eval (β + n₁) (shiftPoly P s) = 0 from hn₁, zero_mul])
  obtain ⟨x, hx, hPx⟩ := upward (scalN β) hlow ((n₁ : ℤ) + 1) hsurj (-act (scalN β) P v)
    (fun p hp => by rw [cf_neg, hv p hp, neg_zero])
  refine ⟨v + x, fun h0 => ?_, by rw [map_add, hPx, add_neg_cancel]⟩
  have := congrArg (fun u => cf u n₁) h0
  simp only [cf_add, cf_sgl, if_pos rfl, cf_zero, v] at this
  rw [hx n₁ (by omega), add_zero] at this
  exact one_ne_zero this

end DC1.Indicial
