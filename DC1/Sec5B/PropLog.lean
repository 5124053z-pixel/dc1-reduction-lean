import DC1.Sec5B.LogLattice
import DC1.Sec5B.Spec0

/-!
# Proposition `prop:log`: the cases consumed by Lemma `C:lem:halfint`

(A) `card_classSet_U2_lt_full'`: if `U_1(β)` has all classes, the class set of `U_2(β) ≠ 0` is
smaller (any `e`). In fact `U_2(β)` never has all classes (`LogLat.no_full`, the lattice case,
`C = 1`). The hypotheses on `U_1(β)` and `U_2(β) ≠ 0` are not used.
-/

noncomputable section

namespace DC1.Sec5B

open DC1 DC1.HalfInt

variable {x : CElt} {Pt Qt : Rt} {w e : ℕ}

/-- Proposition `prop:log`, case `I₁ = ℤ/e`. -/
theorem card_classSet_U2_lt_full' (h : At0 x Pt Qt w e) (β : ℂ) (hU : U2 β Pt ≠ ⊥) (I : Finset ℕ)
    (h₁ : IsClassSet (U1 β Pt) e (Finset.range e)) (h₂ : IsClassSet (U2 β Pt) e I) :
    I.card < e := by
  by_contra hlt
  push_neg at hlt
  have hI : I = Finset.range e :=
    Finset.eq_of_subset_of_card_le h₂.1 (by rw [Finset.card_range]; exact hlt)
  obtain ⟨N, hN⟩ := h₂.2
  have he : (0 : ℤ) < e := by exact_mod_cast h.epos
  refine Indicial.LogLat.no_full (comm_of_ιR x h.hP h.hQ) w h.wpos h.low β N (fun n hn => ?_)
  rw [hN n hn, hI, Finset.mem_range]
  have h1 := Int.emod_nonneg n he.ne'
  have h2 := Int.emod_lt_of_pos n he
  omega

end DC1.Sec5B
