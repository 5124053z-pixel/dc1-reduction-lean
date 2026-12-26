import DC1.Found.API
import AlgebraicAnalysis.Weyl.Universal

/-!
# Algebra maps out of `A = A₁(ℂ)` from a pair `(x, p)` with `p x - x p = 1`
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.Weyl

/-- `[dA, tA] = 1` in `A` (the presentation uses `Matrix.J`, `J (inr 0) (inl 0) = 1`). -/
theorem dA_mul_tA_sub : dA * tA - tA * dA = 1 := by
  have h := Weyl.freeWeylGenerator_commutator (Matrix.J (Fin 1) ℂ)
    (Sum.inr (0 : Fin 1)) (Sum.inl (0 : Fin 1))
  simp only [ringCommutator, Matrix.J, Matrix.fromBlocks_apply₂₁, Matrix.one_apply_eq] at h
  exact h

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The generator family `inl 0 ↦ x`, `inr 0 ↦ p`. -/
def weylGen (x p : R) : PhaseVar 1 → R := Sum.elim (fun _ => x) (fun _ => p)

theorem weylGen_comm (x p : R) (h : p * x - x * p = 1) (i j : PhaseVar 1) :
    ringCommutator (weylGen x p i) (weylGen x p j) =
      algebraMap ℂ R (Matrix.J (Fin 1) ℂ i j) := by
  have h' : x * p - p * x = -1 := by rw [← h]; abel
  rcases i with a | a <;> rcases j with b | b <;>
    simp [weylGen, ringCommutator, Matrix.J, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b, h, h']

/-- The algebra map `A → R`, `tA ↦ x`, `dA ↦ p`, for `p x - x p = 1`. -/
def weylHom (x p : R) (h : p * x - x * p = 1) : A →ₐ[ℂ] R :=
  Universal.freeWeylLift (Matrix.J (Fin 1) ℂ) (weylGen x p) (weylGen_comm x p h)

@[simp] theorem weylHom_tA (x p : R) (h : p * x - x * p = 1) : weylHom x p h tA = x :=
  Universal.freeWeylLift_generator _ _ _ _

@[simp] theorem weylHom_dA (x p : R) (h : p * x - x * p = 1) : weylHom x p h dA = p :=
  Universal.freeWeylLift_generator _ _ _ _

/-- Algebra maps out of `A` agreeing on `tA` and `dA` are equal. -/
theorem algHom_ext_A (f g : A →ₐ[ℂ] R) (ht : f tA = g tA) (hd : f dA = g dA) : f = g := by
  apply Universal.freeWeyl_algHom_ext
  rintro (a | a)
  · rw [Fin.fin_one_eq_zero a]; exact ht
  · rw [Fin.fin_one_eq_zero a]; exact hd

end DC1
