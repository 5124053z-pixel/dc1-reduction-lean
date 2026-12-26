import DC1.H1D.Deriv

/-!
# H1D: (S3) `Π · Ord_{≤a} ⊆ Ord_{≤a} · Π`

`Π ∂^j = L^j Π` with `L = (1/χ̃')(∂ - m'/m)` (S2), `L^j` of order `≤ j`, and
`Π f = (f ∘ χ̃) Π` (S1).
-/

set_option maxHeartbeats 400000

noncomputable section

namespace DC1.H1Skew

open Polynomial
open DC1.HalfInt (Ψ Dinf)

theorem OrdLe.zero (a : ℕ) : OrdLe a 0 :=
  ⟨fun _ => 0, by simp⟩

theorem OrdLe.single {a j : ℕ} (hj : j ≤ a) (u : LaurentSeries ℂ) : OrdLe a (ofLS u * dX ^ j) := by
  refine ⟨fun i => if i = j then u else 0, ?_⟩
  simp only [apply_ite ofLS, map_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' (Finset.range (a + 1)) j, ite_cond_eq_true _ _ (eq_true (Finset.mem_range.mpr (by omega)))]

theorem OrdLe.add {a : ℕ} {Z W : SX} (hZ : OrdLe a Z) (hW : OrdLe a W) : OrdLe a (Z + W) := by
  obtain ⟨c, rfl⟩ := hZ
  obtain ⟨d, rfl⟩ := hW
  exact ⟨fun j => c j + d j, by simp only [map_add, add_mul, Finset.sum_add_distrib]⟩

theorem OrdLe.neg {a : ℕ} {Z : SX} (hZ : OrdLe a Z) : OrdLe a (-Z) := by
  obtain ⟨c, rfl⟩ := hZ
  exact ⟨fun j => -c j, by simp only [map_neg, neg_mul, Finset.sum_neg_distrib]⟩

theorem OrdLe.sub {a : ℕ} {Z W : SX} (hZ : OrdLe a Z) (hW : OrdLe a W) : OrdLe a (Z - W) := by
  rw [sub_eq_add_neg]; exact hZ.add hW.neg

theorem OrdLe.sum {a : ℕ} {ι : Type*} (S : Finset ι) {F : ι → SX} (h : ∀ i ∈ S, OrdLe a (F i)) :
    OrdLe a (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact OrdLe.zero a
  | insert x S hx ih =>
    rw [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem OrdLe.mono {a b : ℕ} (hab : a ≤ b) {Z : SX} (hZ : OrdLe a Z) : OrdLe b Z := by
  obtain ⟨c, rfl⟩ := hZ
  exact OrdLe.sum _ fun j hj => OrdLe.single (by rw [Finset.mem_range] at hj; omega) _

theorem OrdLe.ofLS_mul {a : ℕ} {Z : SX} (hZ : OrdLe a Z) (u : LaurentSeries ℂ) :
    OrdLe a (ofLS u * Z) := by
  obtain ⟨c, rfl⟩ := hZ
  exact ⟨fun j => u * c j, by simp only [Finset.mul_sum, ← mul_assoc, map_mul]⟩

theorem OrdLe.dX_mul {a : ℕ} {Z : SX} (hZ : OrdLe a Z) : OrdLe (a + 1) (dX * Z) := by
  obtain ⟨c, rfl⟩ := hZ
  rw [Finset.mul_sum]
  refine OrdLe.sum _ fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [← mul_assoc, dX_mul_ofLS, add_mul, mul_assoc, ← pow_succ']
  exact (OrdLe.single (by omega) _).add (OrdLe.single (by omega) _)

/-- `L = (1/χ̃')(∂ - m'/m)`. -/
def Lop (m h : PowerSeries ℂ) : SX :=
  ofLS (1 + Dinf (psLS h))⁻¹ * (dX - ofLS (Dinf (psLS m) * (psLS m)⁻¹))

theorem OrdLe.Lop_mul {a : ℕ} {Z : SX} (hZ : OrdLe a Z) (m h : PowerSeries ℂ) :
    OrdLe (a + 1) (Lop m h * Z) := by
  rw [Lop, mul_assoc, sub_mul]
  exact (hZ.dX_mul.sub ((hZ.ofLS_mul _).mono (by omega))).ofLS_mul _

theorem subst_mul_dX_pow (m h : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1) (j : ℕ) :
    ∃ P : SX, OrdLe j P ∧ subst m h * dX ^ j = P * subst m h := by
  induction j with
  | zero => exact ⟨1, ⟨fun _ => 1, by simp⟩, by simp⟩
  | succ j ih =>
    obtain ⟨P, hP, e⟩ := ih
    refine ⟨Lop m h * P, hP.Lop_mul m h, ?_⟩
    rw [pow_succ', ← mul_assoc, subst_mul_dX' m h hm, mul_assoc, e, ← mul_assoc, Lop]

theorem subst_conj_ordLe' (m h : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1) {a : ℕ}
    {Z : SX} (hZ : OrdLe a Z) : ∃ Z' : SX, OrdLe a Z' ∧ subst m h * Z = Z' * subst m h := by
  classical
  obtain ⟨c, rfl⟩ := hZ
  choose P hP e using subst_mul_dX_pow m h hm
  refine ⟨∑ j ∈ Finset.range (a + 1), ofLS (compLS (c j) h) * P j,
    OrdLe.sum _ fun j hj => ((hP j).mono (by rw [Finset.mem_range] at hj; omega)).ofLS_mul _, ?_⟩
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, subst_mul_ofLS', mul_assoc, e, ← mul_assoc]

end DC1.H1Skew
