import DC1.Found.API
import AlgebraicAnalysis.Weyl.Transposition

/-!
# Common denominators in `𝒟 = Frac A`

Left fractions come from the Ore localisation; right fractions from the right Ore condition,
obtained from the left one (`A_ore`) by the transposition anti-automorphism of `A`.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis OreLocalization
open scoped nonZeroDivisors

theorem ιA_ne_zero {a : A} (ha : a ≠ 0) : ιA a ≠ 0 := fun h =>
  ha (ιA_injective (by rw [h, map_zero]))

/-- Every `x ∈ 𝒟` is a left fraction `s⁻¹ r`. -/
theorem exists_left_frac (x : 𝒟) : ∃ r s : A, s ≠ 0 ∧ ιA s * x = ιA r := by
  induction x using OreLocalization.ind with
  | _ r s =>
    refine ⟨r, s, nonZeroDivisors.ne_zero s.2, ?_⟩
    show (s : A) /ₒ (1 : A⁰) * (r /ₒ s) = r /ₒ (1 : A⁰)
    exact OreLocalization.mul_cancel

/-- The right Ore condition for `A`. -/
theorem right_ore (r s : A) (hs : s ≠ 0) : ∃ x y : A, x ≠ 0 ∧ r * x = s * y := by
  let τ : A → A := Weyl.Transposition.transpose ℂ 1
  have hτ0 : τ 0 = 0 := by simp [τ, Weyl.Transposition.transpose]
  have hττ : ∀ a, τ (τ a) = a := Weyl.Transposition.transpose_transpose ℂ 1
  have hτm : ∀ a b, τ (a * b) = τ b * τ a := Weyl.Transposition.transpose_mul ℂ 1
  have hτne : ∀ a, a ≠ 0 → τ a ≠ 0 := fun a ha h => ha (by rw [← hττ a, h, hτ0])
  obtain ⟨r', s', h⟩ := A_ore (τ r) ⟨τ s, mem_nonZeroDivisors_of_ne_zero (hτne s hs)⟩
  refine ⟨τ s', τ r', hτne _ (nonZeroDivisors.ne_zero s'.2), ?_⟩
  have := congrArg τ h
  simp only [hτm, hττ] at this
  exact this

/-- Every `x ∈ 𝒟` becomes an element of `A` after right multiplication by some `s ≠ 0`. -/
theorem exists_right_frac (x : 𝒟) : ∃ s : A, s ≠ 0 ∧ ∃ a : A, x * ιA s = ιA a := by
  obtain ⟨r, s, hs, h⟩ := exists_left_frac x
  obtain ⟨x', y', hx', hxy⟩ := right_ore r s hs
  refine ⟨x', hx', y', mul_left_cancel₀ (ιA_ne_zero hs) ?_⟩
  rw [← mul_assoc, h, ← map_mul, hxy, map_mul]

/-- A common right denominator of finitely many elements. -/
theorem exists_right_denom (T : Finset 𝒟) :
    ∃ s : A, s ≠ 0 ∧ ∀ e ∈ T, ∃ a : A, e * ιA s = ιA a := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert x T _ ih =>
    obtain ⟨s, hs, hT⟩ := ih
    obtain ⟨s', hs', a', ha'⟩ := exists_right_frac (x * ιA s)
    refine ⟨s * s', mul_ne_zero hs hs', ?_⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ⟨a', by rw [map_mul, ← mul_assoc, ha']⟩
    · obtain ⟨a, ha⟩ := hT e he
      exact ⟨a * s', by rw [map_mul, ← mul_assoc, ha, map_mul]⟩

/-- A common left denominator of finitely many elements. -/
theorem exists_left_denom (T : Finset 𝒟) :
    ∃ d : A, d ≠ 0 ∧ ∀ e ∈ T, ∃ a : A, ιA d * e = ιA a := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert x T _ ih =>
    obtain ⟨d, hd, hT⟩ := ih
    obtain ⟨r, s, hs, h⟩ := exists_left_frac (ιA d * x)
    refine ⟨s * d, mul_ne_zero hs hd, ?_⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ⟨r, by rw [map_mul, mul_assoc, h]⟩
    · obtain ⟨a, ha⟩ := hT e he
      exact ⟨s * a, by rw [map_mul, mul_assoc, ha, map_mul]⟩

/-- A finitely generated right `A`-submodule of `𝒟` has a common left denominator. -/
theorem exists_left_denom_of_fg (I : Submodule Aᵐᵒᵖ 𝒟) (hI : I.FG) :
    ∃ d : A, d ≠ 0 ∧ ∀ x ∈ I, ∃ a : A, ιA d * x = ιA a := by
  obtain ⟨T, rfl⟩ := hI
  obtain ⟨d, hd, hT⟩ := exists_left_denom T
  refine ⟨d, hd, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [mul_add, ha, hb, map_add]⟩
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨a * c.unop, ?_⟩
    rw [← MulOpposite.op_unop c, op_smul_def, ← mul_assoc, ha, ← map_mul, MulOpposite.unop_op]

end DC1
