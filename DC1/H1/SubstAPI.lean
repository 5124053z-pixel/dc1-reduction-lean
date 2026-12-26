import DC1.H1.W1

/-!
# Substitution calculus in `𝒮_x` (statements handed to `DC1/H1D`)

For `Π = subst m h = m χ̃*` (`χ̃ = x + h(x⁻¹)`, `m, h ∈ ℂ[[y]]`, `y = x⁻¹`):

* (S0) Leibniz rule `∂^n f = Σ_j C(n,j) f^{(j)} ∂^{n-j}` for every `f ∈ ℂ((y))`, and summation of
  shift-convergent families (`sumS`);
* (S1) Taylor: `Π f = (f ∘ χ̃) Π`, `f ∘ χ̃ := Σ_j h^j f^{(j)} / j!` (`compLS`);
* (S2) `Π ∂ = (1/χ̃') (∂ - m'/m) Π`;
* (S3) `Π · Ord_{≤a} ⊆ Ord_{≤a} · Π`.

Here `f^{(j)} = Dinf^[j] f` (`d/dx = -y² d/dy`). The statements marked `sorry` are proved in
`DC1/H1D` with identical types (primed names).
-/

noncomputable section

namespace DC1.H1Skew

open Polynomial
open DC1.HalfInt (Ψ Dinf)

/-! ## Order-one relation (proved) -/

/-- `∂ f = f ∂ + f'` for every `f ∈ ℂ((y))`. -/
theorem dX_mul_ofLS (f : LaurentSeries ℂ) : dX * ofLS f = ofLS f * dX + ofLS (Dinf f) := by
  ext m
  rw [cf_add, dX, cf_mono_mul, cf_mul_mono]
  simp only [cf_ofLS]
  rw [τ_algebraMap, τ_X, HalfInt.Dinf_coeff]
  simp only [map_neg, map_mul, map_intCast]
  push_cast
  ring

/-! ## (S0) Summation of shift-convergent families -/

/-- `Σ_n F n` for a family with `F n` of shifts `≥ n + s`. -/
def sumS (F : ℕ → SX) (s : ℤ) (_hF : ∀ n, Low (F n) (n + s)) : SX :=
  mk (fun k => ∑ n ∈ Finset.range ((k - s).toNat + 1), cf (F n) k) ⟨s, fun k hk => by
    by_contra h
    simp only [Set.mem_setOf_eq, not_le] at h
    apply hk
    show ∑ n ∈ Finset.range ((k - s).toNat + 1), cf (F n) k = 0
    exact Finset.sum_eq_zero fun n _ => _hF n k (by omega)⟩

theorem cf_sumS (F : ℕ → SX) (s : ℤ) (hF : ∀ n, Low (F n) (n + s)) (k : ℤ) :
    cf (sumS F s hF) k = ∑ n ∈ Finset.range ((k - s).toNat + 1), cf (F n) k := rfl

/-! ## (S0) Leibniz rule -/

/-! ## (S1) Taylor -/

/-- `f ∘ χ̃ = Σ_j h^j f^{(j)} / j!` (`χ̃ = x + h(x⁻¹)`). -/
def compLS (f : LaurentSeries ℂ) (h : PowerSeries ℂ) : LaurentSeries ℂ :=
  HahnSeries.ofSuppBddBelow
    (fun k => ∑ j ∈ Finset.range ((k - f.order).toNat + 1),
      (((j.factorial : ℂ)⁻¹) • (psLS h ^ j * Dinf^[j] f)).coeff k)
    ⟨f.order, fun k hk => by
      by_contra hlt
      simp only [Set.mem_setOf_eq, not_le] at hlt
      apply hk
      show ∑ j ∈ Finset.range ((k - f.order).toNat + 1),
        (((j.factorial : ℂ)⁻¹) • (psLS h ^ j * Dinf^[j] f)).coeff k = 0
      rw [show (k - f.order).toNat = 0 by omega, Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, one_mul,
        Function.iterate_zero, id_eq]
      exact HahnSeries.coeff_eq_zero_of_lt_order hlt⟩

/-! ## (S2) The derivative -/

/-! ## (S3) Operators of order `≤ a` -/

/-- `Z = Σ_{j ≤ a} c_j(y) ∂^j` with `c_j ∈ ℂ((y))`. -/
def OrdLe (a : ℕ) (Z : SX) : Prop :=
  ∃ c : ℕ → LaurentSeries ℂ, Z = ∑ j ∈ Finset.range (a + 1), ofLS (c j) * dX ^ j

end DC1.H1Skew
