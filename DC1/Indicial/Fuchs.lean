import DC1.Indicial.Kernel
import DC1.Indicial.DPoly

/-!
# Lemma `lem:fuchs`: counting formal solutions (formal Frobenius method)

Model of `t^β ℂ((t))[log t]`: `TV ℂ[X]` with `N = β + d/dL` (`logN β`), the polynomial variable
being `L = log t`. `KM β L` is the space of formal solutions of `L u = 0`.

The count holds class by class for every operator with a lowest shift (no full-degree
hypothesis, no convergence): `dim K_β = Σ_n m_f(β + n)`, `f` the lowest shift polynomial.
-/

noncomputable section

namespace DC1.Indicial

open DC1 Polynomial

/-- `θ` on `ℂ[L]` at position `0`: `β + d/dL`. -/
def logN (β : ℂ) : Module.End ℂ ℂ[X] := β • 1 + Polynomial.derivative

/-- Formal solutions of `L u = 0` in `t^β ℂ((t))[log t]`. -/
def KM (β : ℂ) (L : Rt) : Submodule ℂ (TV ℂ[X]) := LinearMap.ker (act (logN β) L)

theorem logN_eq (β : ℂ) : logN β = aeval Dop (X + C β) := by
  rw [logN, map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, add_comm]

theorem lowC_logN (β : ℂ) (L : Rt) (s n : ℤ) :
    lowC (logN β) L s n = aeval Dop ((shiftPoly L s).comp (X + C (β + n))) := by
  rw [lowC, logN_eq, ← aeval_comp, comp_assoc, shX]
  congr 2
  simp only [add_comp, X_comp, C_comp]
  rw [C_add]; ring

theorem comp_shift_ne_zero {f : ℂ[X]} (hf : f ≠ 0) (a : ℂ) : f.comp (X + C a) ≠ 0 := by
  intro h
  have := congrArg (fun q => q.comp (X - C a)) h
  simp only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, zero_comp] at this
  exact hf this

/-- Roots of `f ≠ 0` in a class `β + ℤ` lie in a window `[i, M)`. -/
theorem exists_window {f : ℂ[X]} (hf : f ≠ 0) (β : ℂ) :
    ∃ i M : ℤ, i ≤ M ∧ ∀ n : ℤ, f.eval (β + n) = 0 → i ≤ n ∧ n < M := by
  have hfin : {n : ℤ | f.eval (β + n) = 0}.Finite := by
    have h1 : {n : ℤ | f.eval (β + n) = 0} = (fun n : ℤ => β + n) ⁻¹' (f.roots.toFinset : Set ℂ) := by
      ext n; simp [mem_roots hf]
    rw [h1]
    exact Set.Finite.preimage (fun a _ b _ h => by exact_mod_cast add_left_cancel h)
      (f.roots.toFinset.finite_toSet)
  obtain ⟨i, hi⟩ := hfin.bddBelow
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨min i (M + 1), M + 1, min_le_right _ _, fun n hn => ⟨?_, ?_⟩⟩
  · exact le_trans (min_le_left _ _) (hi hn)
  · have := hM hn; omega

open Classical in
/-- **Lemma `lem:fuchs`** (formal, class by class): if `L` has lowest shift `s` with lowest
coefficient `f = shiftPoly L s`, the formal solutions in the class `β + ℤ` form a
finite-dimensional space of dimension the number of roots of `f` in `β + ℤ`, with multiplicity. -/
theorem fuchs_class (β : ℂ) (L : Rt) (s : ℤ) (hL : HasLowestShift L s) :
    FiniteDimensional ℂ (KM β L) ∧
      Module.finrank ℂ (KM β L) =
        Multiset.card ((shiftPoly L s).roots.filter (fun z => ∃ n : ℤ, z = β + n)) := by
  set f := shiftPoly L s with hfdef
  have hf : f ≠ 0 := hL.1
  obtain ⟨i, M, hiM, hwin⟩ := exists_window hf β
  have hq : ∀ n : ℤ, f.comp (X + C (β + n)) ≠ 0 := fun n => comp_shift_ne_zero hf _
  have hrank := rank_ker_eq_sum (logN β) hL i M hiM
    (fun m => by rw [lowC_logN]; exact (aeval_Dop_props (hq m)).1)
    (fun m hm => by
      rw [lowC_logN, aeval_Dop_injective_iff (hq m), eval_comp]
      simp only [eval_add, eval_X, eval_C, zero_add]
      intro h0
      have := hwin m h0
      omega)
  have hk : ∀ n : ℤ, Module.rank ℂ (LinearMap.ker (lowC (logN β) L s n)) =
      (f.rootMultiplicity (β + n) : Cardinal) := by
    intro n
    obtain ⟨-, h2, h3⟩ := aeval_Dop_props (hq n)
    rw [lowC_logN, ← Module.finrank_eq_rank, h2, ← rootMultiplicity_eq_rootMultiplicity]
  simp only [hk] at hrank
  rw [← Nat.cast_sum] at hrank
  have hfd : FiniteDimensional ℂ (KM β L) := by
    apply Module.rank_lt_aleph0_iff.mp
    show Module.rank ℂ (LinearMap.ker (act (logN β) L)) < _
    rw [hrank]; exact Cardinal.natCast_lt_aleph0
  refine ⟨hfd, ?_⟩
  have h1 : Module.finrank ℂ (KM β L) = ∑ n ∈ Finset.Ico i M, f.rootMultiplicity (β + n) := by
    have := (Module.finrank_eq_rank ℂ (KM β L)).trans hrank
    exact_mod_cast this
  rw [h1]
  -- counting the roots in the class
  set m := f.roots.filter (fun z => ∃ n : ℤ, z = β + n)
  have hinj : Set.InjOn (fun n : ℤ => β + n) (Finset.Ico i M : Set ℤ) :=
    fun a _ b _ h => by exact_mod_cast add_left_cancel h
  rw [← Multiset.toFinset_sum_count_eq m]
  rw [show ∑ n ∈ Finset.Ico i M, f.rootMultiplicity (β + n) =
      ∑ z ∈ (Finset.Ico i M).image (fun n : ℤ => β + n), m.count z from ?_]
  · symm
    apply Finset.sum_subset
    · intro z hz
      rw [Multiset.mem_toFinset, Multiset.mem_filter, mem_roots hf] at hz
      obtain ⟨hr, n, rfl⟩ := hz
      exact Finset.mem_image.mpr ⟨n, Finset.mem_Ico.mpr (hwin n hr), rfl⟩
    · intro z _ hz
      exact Multiset.count_eq_zero.mpr (fun h => hz (Multiset.mem_toFinset.mpr h))
  · rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Multiset.count_filter_of_pos ⟨n, rfl⟩, count_roots]

end DC1.Indicial
