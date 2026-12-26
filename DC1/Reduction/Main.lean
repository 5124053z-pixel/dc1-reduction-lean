import DC1.Reduction.Assembly

noncomputable section

namespace DC1

/-- Theorem `C:thm:reduction`: a minimal element has a type-(F) form with the same `N`. -/
theorem reduction (x : CElt) (hx : x.IsMinimal) :
    ∃ (y : CElt) (a b a' b' e : ℕ), y.IsFormOf x ∧ y.IsTypeF a b a' b' e ∧ y.N = x.N :=
  reduction_aux x hx

end DC1
