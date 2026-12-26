import DC1.Indicial.LogBridge
import DC1.Indicial.Rational
import DC1.HalfInt.LogDer

/-!
# §5 results in the interface model of `DC1/HalfInt/Formal.lean`

The nine statements of `DC1/HalfInt/IndicialExt.lean` (same names, namespace `DC1.Indicial`), and
proved from the engine of `Model.lean`.
-/

noncomputable section

namespace DC1.Indicial

open DC1 DC1.HalfInt AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity Polynomial

set_option synthInstance.maxHeartbeats 200000

/-! ## Bridge: `T_β` of `Formal.lean` is `TV ℂ` with `θ = β` -/

theorem toLS_thetaT (β : ℂ) (u : TV ℂ) : toLS (thetaT (scalN β) u) = thetaL β (toLS u) := by
  ext n
  show (scalN β) (cf u n) + (n : ℂ) • cf u n = (β + n) * (toLS u).coeff n
  simp [scalN, smul_eq_mul, add_mul]; rfl

/-- `actM β L (Cl u) = Cl (L u)`: the log-free part of `Formal.lean`'s action is the engine. -/
theorem actM_Cl (β : ℂ) (L : Rt) (u : TV ℂ) :
    actM β L (Cl (toLS u)) = Cl (toLS (act (scalN β) L u)) := by
  let S : Subring Rt :=
    { carrier := {L | ∀ u : TV ℂ, actM β L (Cl (toLS u)) = Cl (toLS (act (scalN β) L u))}
      mul_mem' := fun {L M} hL hM u => by
        simp only [Set.mem_setOf_eq] at hL hM ⊢
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hM, hL]
      one_mem' := fun u => by simp only [map_one, Module.End.one_apply]
      add_mem' := fun {L M} hL hM u => by
        simp only [Set.mem_setOf_eq] at hL hM ⊢
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hL, hM]
        exact (map_add Cl _ _).symm
      zero_mem' := fun u => by
        simp only [map_zero, LinearMap.zero_apply]; exact (map_zero Cl).symm
      neg_mem' := fun {L} hL u => by
        simp only [Set.mem_setOf_eq] at hL ⊢
        rw [map_neg, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, hL]
        exact (map_neg Cl _).symm }
  have hc : ∀ c : Kt, normalCoefficient oreD c ∈ S := by
    intro c u
    show actM β (normalCoefficient oreD c) (Cl (toLS u)) =
      Cl (toLS (act (scalN β) (normalCoefficient oreD c) u))
    rw [act_coefficient, mulT_apply, toLS_smul]
    simp only [actM, oreLift_coefficient]
    funext j
    by_cases hj : j = 0
    · subst hj; rfl
    · show HalfInt.lser c * (Cl (toLS u)) j = (Cl _) j
      simp [Cl, Pi.single_apply, hj]
  have hv : normalVariable oreD ∈ S := by
    intro u
    show actM β (normalVariable oreD) (Cl (toLS u)) =
      Cl (toLS (act (scalN β) (normalVariable oreD) u))
    rw [act_variable]
    simp only [actM, oreLift_variable]
    funext j
    show HalfInt.tinv * (thetaL β ((Cl (toLS u)) j) + ((j : ℂ) + 1) • (Cl (toLS u)) (j + 1)) =
      (Cl (toLS (dT (scalN β) u))) j
    by_cases hj : j = 0
    · subst hj
      simp only [Cl, LinearMap.coe_single, Pi.single_eq_same, Pi.single_apply,
        Nat.succ_ne_zero, if_false, smul_zero, add_zero]
      rw [dT, Module.End.mul_apply, mulT_apply, toLS_smul, toLS_thetaT]; rfl
    · simp [Cl, Pi.single_apply, hj]
  have hall : ∀ L, L ∈ S := by
    intro L
    obtain ⟨p, rfl⟩ := normalForm_surjective oreD L
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [normalForm_add]; exact S.add_mem hp hq
    | monomial n b =>
      rw [normalForm_monomial]
      exact S.mul_mem (hc b) (S.pow_mem hv n)
  exact hall L u

theorem mem_kerT_iff (β : ℂ) (P : Rt) (u : TV ℂ) :
    toLS u ∈ kerT β P ↔ act (scalN β) P u = 0 := by
  show actM β P (Cl (toLS u)) = 0 ↔ _
  rw [actM_Cl]
  constructor
  · intro h
    have h0 : toLS (act (scalN β) P u) = 0 := by simpa [Cl] using congrFun h 0
    exact congrArg ofLS h0
  · intro h; rw [h]; simp [Cl]; rfl

/-- Splitting a multiset along a family of pairwise disjoint predicates covering it. -/
theorem card_eq_sum_filter {α ι : Type*} [DecidableEq α] (m : Multiset α) (s : Finset ι)
    (p : ι → α → Prop) [∀ i, DecidablePred (p i)]
    (hdisj : ∀ a ∈ m, ∀ i ∈ s, ∀ i' ∈ s, p i a → p i' a → i = i')
    (hcov : ∀ a ∈ m, ∃ i ∈ s, p i a) :
    ∑ i ∈ s, Multiset.card (m.filter (p i)) = Multiset.card m := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have ih' := ih (fun b hb => hdisj b (Multiset.mem_cons_of_mem hb))
      (fun b hb => hcov b (Multiset.mem_cons_of_mem hb))
    obtain ⟨i₀, hi₀, hpi₀⟩ := hcov a (Multiset.mem_cons_self a m)
    simp only [Multiset.filter_cons, Multiset.card_add, Finset.sum_add_distrib, ih',
      Multiset.card_cons]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single i₀]
    · simp [hpi₀]
    · intro i hi hne
      have : ¬ p i a := fun h => hne (hdisj a (Multiset.mem_cons_self a m) i hi i₀ hi₀ h hpi₀)
      simp [this]
    · intro h; exact absurd hi₀ h

/-! ## The statements of `HalfInt/IndicialExt.lean` -/

variable {x : CElt} {Pt Qt : Rt} {w e : ℕ}

/-- Proof of Corollary `cor:rational` (solving `Pu = 0` upwards from the highest root of `f` in
`β + ℤ`): a root `β` of the indicial polynomial gives `U_1(β) ≠ 0`. -/
theorem U1_ne_bot_of_root (h : At0 x Pt Qt w e) (β : ℂ) (hβ : (indic Pt w).eval β = 0) :
    U1 β Pt ≠ ⊥ := by
  obtain ⟨u, hu0, hu⟩ := exists_ker_of_root β Pt _ h.low hβ
  intro hbot
  have hk : toLS u ∈ kerT β Pt := (mem_kerT_iff β Pt u).mpr hu
  have := kerT_le_U1 β Pt hk
  rw [hbot, Submodule.mem_bot] at this
  exact hu0 (congrArg ofLS this)

/-- Lemma `lem:fuchs`(2) (Fuchs' theorem): at a regular singular point of full degree, the formal
solutions in the classes `β + ℤ` (`β` running over representatives of all classes that contain a
root of the indicial polynomial) form a space of dimension `ord L`. -/
theorem fuchs_full (L : Rt) (w : ℤ) (hL : RegSingFull L w) (s : Finset ℂ)
    (hs : ∀ β ∈ s, ∀ β' ∈ s, ∀ n : ℤ, β - β' = n → β = β')
    (hcov : ∀ z : ℂ, (shiftPoly L (-w)).eval z = 0 → ∃ β ∈ s, ∃ n : ℤ, z = β + n) :
    ∑ β ∈ s, Module.finrank ℂ (kerM β L) = ordR L := by
  classical
  have hlow := hL.1
  rw [Finset.sum_congr rfl (fun β _ => (finrank_kerM (-w) hlow).trans (fuchs_class β L _ hlow).2),
    card_eq_sum_filter _ s _ ?_ ?_, ← hL.2]
  · exact IsAlgClosed.card_roots_eq_natDegree
  · rintro z - β hβ β' hβ' ⟨n, hn⟩ ⟨n', hn'⟩
    exact hs β hβ β' hβ' (n' - n) (by push_cast; linear_combination hn' - hn)
  · intro z hz
    exact hcov z ((mem_roots hlow.1).mp hz)

end DC1.Indicial
