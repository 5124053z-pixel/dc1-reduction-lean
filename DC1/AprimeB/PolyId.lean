import DC1.Aprime.Model

/-!
# Polynomial identities in `s` (for Lemma 5, `lem:5`)

A polynomial over a field of characteristic zero that vanishes at every natural number is zero;
the same holds coefficientwise for `τ`-Laurent series with polynomial coefficients. This is the
"polynomial vanishing at all `N ≥ 0`" step of the proof of Lemma 5.
-/

noncomputable section

namespace DC1.AprimeB

open Polynomial HahnSeries

variable {K : Type*} [Field K] [CharZero K]

theorem poly_eq_zero_of_eval_nat {p : K[X]} (h : ∀ N : ℕ, p.eval (N : K) = 0) : p = 0 := by
  by_contra hp
  classical
  have hfin := p.roots.toFinset.finite_toSet
  refine ((Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono ?_).not_finite hfin
  rintro _ ⟨N, rfl⟩
  simp only [Multiset.mem_toFinset, Finset.mem_coe, mem_roots hp, IsRoot.def]
  exact h N

theorem poly_eq_of_eval_nat {p p' : K[X]} (h : ∀ N : ℕ, p.eval (N : K) = p'.eval (N : K)) :
    p = p' :=
  sub_eq_zero.1 (poly_eq_zero_of_eval_nat fun N => by rw [eval_sub, h, sub_self])

/-- Coefficientwise: a `τ`-series over `K[s]` all of whose specialisations `s = N` vanish. -/
theorem series_eq_zero_of_eval_nat {x : LaurentSeries K[X]}
    (h : ∀ N : ℕ, x.map (Polynomial.evalRingHom (N : K)) = 0) : x = 0 := by
  refine HahnSeries.ext (funext fun k => ?_)
  apply poly_eq_zero_of_eval_nat
  intro N
  have := congrArg (fun y : LaurentSeries K => y.coeff k) (h N)
  simpa using this

theorem series_eq_of_eval_nat {x y : LaurentSeries K[X]}
    (h : ∀ N : ℕ, x.map (Polynomial.evalRingHom (N : K)) =
      y.map (Polynomial.evalRingHom (N : K))) : x = y := by
  refine HahnSeries.ext (funext fun k => ?_)
  apply poly_eq_of_eval_nat
  intro N
  have := congrArg (fun z : LaurentSeries K => z.coeff k) (h N)
  simpa using this

end DC1.AprimeB
