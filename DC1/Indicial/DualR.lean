import Mathlib

/-!
# Modules over `R = ℂ[ε]/ε²`

A finite `R`-module `Y` with `ker ε = εY` is free (Step 6 of `prop:log`): a `ℂ`-basis of a
complement of `εY` is an `R`-basis.
-/

namespace DC1.Indicial

open DualNumber TrivSqZeroExt

local notation "R" => DualNumber ℂ

theorem dual_eq (r : R) : r = algebraMap ℂ R (fst r) + snd r • ε := by
  ext <;> simp [algebraMap_eq_inl]

variable {M : Type*} [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]

theorem smul_dual (r : R) (m : M) : r • m = fst r • m + snd r • ((ε : R) • m) := by
  conv_lhs => rw [dual_eq r]
  rw [add_smul, algebraMap_smul, smul_assoc]

theorem eps_smul_eps (m : M) : (ε : R) • ((ε : R) • m) = 0 := by
  rw [smul_smul, eps_mul_eps]; exact zero_smul R m

/-- `m ↦ ε m` as a `ℂ`-linear map. -/
def epsL : M →ₗ[ℂ] M where
  toFun m := (ε : R) • m
  map_add' := smul_add _
  map_smul' c m := by
    simp only [RingHom.id_apply]
    rw [← algebraMap_smul R c m, smul_smul, ← Algebra.commutes, ← smul_smul, algebraMap_smul]

theorem free_of_ker_eps [Module.Finite ℂ M]
    (h : ∀ y : M, (ε : R) • y = 0 → ∃ y', y = (ε : R) • y') : Module.Free R M := by
  classical
  let E : Submodule ℂ M := LinearMap.range (epsL (M := M))
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl E
  let b := Module.finBasis ℂ C
  let v : Fin (Module.finrank ℂ C) → M := fun j => (b j : M)
  have hEz : ∀ m ∈ E, (ε : R) • m = 0 := by
    rintro _ ⟨m', rfl⟩; exact eps_smul_eps m'
  have hEC : ∀ m, m ∈ E → m ∈ C → m = 0 := fun m h1 h2 => by
    have := hC.inf_eq_bot ▸ (Submodule.mem_inf.mpr ⟨h1, h2⟩)
    simpa using this
  have hcoef : ∀ g : Fin (Module.finrank ℂ C) → ℂ, ∑ i, g i • v i = 0 → ∀ i, g i = 0 := by
    intro g hg
    have : ∑ i, g i • b i = 0 := by
      apply Subtype.ext; simpa [v] using hg
    exact Fintype.linearIndependent_iff.mp b.linearIndependent g this
  have hsumC : ∀ g : Fin (Module.finrank ℂ C) → ℂ, ∑ i, g i • v i ∈ C := fun g =>
    C.sum_mem fun i _ => C.smul_mem _ (b i).2
  have hli : LinearIndependent R v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsplit : ∑ i, g i • v i = (∑ i, fst (g i) • v i) + (ε : R) • ∑ i, snd (g i) • v i := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_dual, smul_comm (ε : R) (snd (g i))]
    rw [hg] at hsplit
    have hA : ∑ i, fst (g i) • v i = 0 := by
      apply hEC _ _ (hsumC _)
      rw [eq_neg_of_add_eq_zero_left hsplit.symm]
      exact E.neg_mem ⟨_, rfl⟩
    have hfst := hcoef _ hA
    rw [hA, zero_add] at hsplit
    obtain ⟨y', hy'⟩ := h _ hsplit.symm
    have hB : ∑ i, snd (g i) • v i = 0 := hEC _ ⟨y', hy'.symm⟩ (hsumC _)
    have hsnd := hcoef _ hB
    intro i
    ext
    · exact hfst i
    · exact hsnd i
  have hsp : ⊤ ≤ Submodule.span R (Set.range v) := by
    have hCsp : ∀ c ∈ C, c ∈ Submodule.span R (Set.range v) := by
      intro c hc
      have := b.sum_repr ⟨c, hc⟩
      have hc' : c = ∑ i, (b.repr ⟨c, hc⟩ i) • v i := by
        have h2 := congrArg Subtype.val this
        rw [Submodule.coe_sum] at h2
        simp only [Submodule.coe_smul] at h2
        exact h2.symm
      rw [hc']
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [← algebraMap_smul R]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    intro m _
    have hm : m ∈ C ⊔ E := by rw [sup_comm, hC.sup_eq_top]; trivial
    obtain ⟨c, hc, e, he, rfl⟩ := Submodule.mem_sup.mp hm
    obtain ⟨m', rfl⟩ := he
    have hm' : m' ∈ C ⊔ E := by rw [sup_comm, hC.sup_eq_top]; trivial
    obtain ⟨c', hc', e', he', rfl⟩ := Submodule.mem_sup.mp hm'
    show c + (ε : R) • (c' + e') ∈ _
    rw [smul_add, hEz e' he', add_zero]
    exact Submodule.add_mem _ (hCsp c hc) (Submodule.smul_mem _ _ (hCsp c' hc'))
  exact Module.Free.of_basis (Module.Basis.mk hli hsp)

end DC1.Indicial
