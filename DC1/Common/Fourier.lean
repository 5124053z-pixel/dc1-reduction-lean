import DC1.Found.API
import DC1.Common.WeylHom

/-!
# The Fourier automorphism of `A` and translations (Lemmas `lem:fourier`, `C:lem:ops`(2))

Statements fixed by the coordinator (shared by several parts).
-/

noncomputable section

namespace DC1

private theorem fourier_h₁ : (-tA) * dA - dA * (-tA) = (1 : A) := by
  rw [neg_mul tA dA, mul_neg dA tA, ← dA_mul_tA_sub]; abel

private theorem fourier_h₂ : tA * (-dA) - (-dA) * tA = (1 : A) := by
  rw [neg_mul dA tA, mul_neg tA dA, ← dA_mul_tA_sub]; abel

/-- The Fourier automorphism `t ↦ ∂, ∂ ↦ -t` (Lemma `lem:fourier`). -/
def fourier : A ≃ₐ[ℂ] A :=
  AlgEquiv.ofAlgHom (weylHom dA (-tA) fourier_h₁) (weylHom (-dA) tA fourier_h₂)
    (algHom_ext_A _ _ (by simp) (by simp))
    (algHom_ext_A _ _ (by simp) (by simp))

theorem fourier_tA : fourier tA = dA := by
  simp [fourier]

theorem fourier_dA : fourier dA = -tA := by
  simp [fourier]

private theorem translate_h (c : ℂ) :
    dA * (tA + algebraMap ℂ A c) - (tA + algebraMap ℂ A c) * dA = 1 := by
  rw [mul_add, add_mul, Algebra.commutes, ← dA_mul_tA_sub]; abel

/-- The translation `t ↦ t + c, ∂ ↦ ∂`. -/
def translate (c : ℂ) : A ≃ₐ[ℂ] A :=
  AlgEquiv.ofAlgHom (weylHom (tA + algebraMap ℂ A c) dA (translate_h c))
    (weylHom (tA + algebraMap ℂ A (-c)) dA (translate_h (-c)))
    (algHom_ext_A _ _ (by simp) (by simp))
    (algHom_ext_A _ _ (by simp) (by simp))

theorem translate_tA (c : ℂ) : translate c tA = tA + algebraMap ℂ A c := by
  simp [translate]

theorem translate_dA (c : ℂ) : translate c dA = dA := by
  simp [translate]

end DC1
