import DC1.Found.API
import DC1.Common.WeylHom
import AlgebraicAnalysis.Weyl.Domain
import AlgebraicAnalysis.Filtration.SymbolDomain

/-!
# The Bernstein filtration of `A`: what the count of Lemma `C:lem:finite` uses

* `BF_mem_of_mul_mem`: `u ≠ 0`, `u a ∈ F_M` ⇒ `a ∈ F_M` (the symbol ring is a domain);
* `BF_le_span`: `F_M` is spanned by `(M+1)^2` PBW monomials;
* `linIndep_tpow_dpow`: the monomials `t^i ∂^j` are linearly independent.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.Weyl

/-- The Bernstein filtration of `A`. -/
abbrev BF : RingFiltration ℂ A := BernsteinSymbol.filtration ℂ 1

theorem BF_mem_of_mul_mem {u a : A} {M : ℕ} (hu : u ≠ 0) (h : u * a ∈ BF.F M) :
    a ∈ BF.F M := by
  by_cases ha : a = 0
  · rw [ha]; exact zero_mem _
  by_contra hM
  have hi := BF.mem_order ha
  have hj := BF.mem_order hu
  have hlt : M < BF.order ha := by
    by_contra hle
    exact hM (BF.mono (not_lt.mp hle) hi)
  have hne : (BernsteinSymbol.symbol ℂ 1).grAt (BF.order hu + BF.order ha) (u * a) ≠ 0 := by
    rw [(BernsteinSymbol.symbol ℂ 1).grAt_mul hj hi]
    exact mul_ne_zero ((BernsteinSymbol.symbol ℂ 1).grAt_order_ne_zero hu)
      ((BernsteinSymbol.symbol ℂ 1).grAt_order_ne_zero ha)
  apply hne
  rw [(BernsteinSymbol.symbol ℂ 1).grAt_eq_zero_iff (BF.mul_mem_add hj hi)]
  obtain ⟨k, hk⟩ : ∃ k, BF.order hu + BF.order ha = k + 1 :=
    ⟨BF.order hu + BF.order ha - 1, by omega⟩
  rw [hk, RingFiltration.below_succ]
  exact BF.mono (by omega) h

/-- The exponent vector of `t^i ∂^j`. -/
def monoExp (i j : ℕ) : PhaseVar 1 →₀ ℕ :=
  Finsupp.single (Sum.inl 0) i + Finsupp.single (Sum.inr 0) j

theorem pbw_monoExp (i j : ℕ) : PBW.presentedPBWBasis ℂ 1 (monoExp i j) = tA ^ i * dA ^ j := by
  rw [PBW.presentedPBWBasis_apply]
  simp [PBW.presentedOrderedMonomial, monoExp, tA, dA, IteratedEquivalence.presentedCoordinate,
    IteratedEquivalence.presentedMomentum]

theorem linIndep_tpow_dpow (n : ℕ) :
    LinearIndependent ℂ (fun p : Fin (n + 1) × Fin (n + 1) => tA ^ (p.1 : ℕ) * dA ^ (p.2 : ℕ)) := by
  have hinj : Function.Injective (fun p : Fin (n + 1) × Fin (n + 1) => monoExp p.1 p.2) := by
    intro p q hpq
    have h1 := congrArg (fun m => m (Sum.inl 0)) hpq
    have h2 := congrArg (fun m => m (Sum.inr 0)) hpq
    simp [monoExp] at h1 h2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have h := (PBW.presentedPBWBasis ℂ 1).linearIndependent.comp _ hinj
  convert h using 1
  funext p
  exact (pbw_monoExp _ _).symm

theorem le_bernsteinWeight (m : PhaseVar 1 →₀ ℕ) (i : PhaseVar 1) :
    m i ≤ Filtration.monomialWeight Filtration.bernsteinWeight m := by
  unfold Filtration.monomialWeight Finsupp.sum
  by_cases hi : m i = 0
  · rw [hi]; exact Nat.zero_le _
  · calc m i = m i * Filtration.bernsteinWeight i := by simp [Filtration.bernsteinWeight]
      _ ≤ _ := Finset.single_le_sum (f := fun i => m i * Filtration.bernsteinWeight i)
          (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)

/-- The PBW monomials with all exponents `≤ M`. -/
def gBF (M : ℕ) : (PhaseVar 1 → Fin (M + 1)) → A := fun f =>
  PBW.presentedPBWBasis ℂ 1 (Finsupp.equivFunOnFinite.symm (fun i => (f i : ℕ)))

theorem BF_le_span (M : ℕ) : BF.F M ≤ Submodule.span ℂ (Set.range (gBF M)) := by
  change Filtration.bernsteinPiece ℂ 1 M ≤ _
  rw [Filtration.bernsteinPiece, Filtration.presentedWeightPiece_eq_span]
  apply Submodule.span_mono
  rintro _ ⟨m, hm, rfl⟩
  refine ⟨fun i => ⟨m i, ?_⟩, ?_⟩
  · have := le_bernsteinWeight m i
    omega
  · simp only [gBF]
    congr 1
    ext i
    simp

theorem card_gBF (M : ℕ) : Fintype.card (PhaseVar 1 → Fin (M + 1)) = (M + 1) ^ 2 := by
  simp

end DC1
