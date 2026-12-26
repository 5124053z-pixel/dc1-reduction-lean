import DC1.H1B.Descent

/-!
# N7 `zfun_finite_unramified'`: `z' = ℓ z / G` is a unit where `z` is

Locally at `x₀`: `u = z`, `D = z' = dLS u ∈ ℂ[[t]]` and `D · G = ℓ u`. The constant term of the
right side is nonzero, so `G(x₀) ≠ 0`, and `D = ℓ u G⁻¹` is a unit.
-/

noncomputable section

namespace DC1.H1F

open DC1 DC1.HalfInt DC1.H1Band DC1.H1B DC1.H1Poly Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

theorem isU0_C {c : ℂ} (hc : c ≠ 0) : IsU0 (HahnSeries.C c) := by
  refine ⟨?_, by rw [HahnSeries.C_apply, HahnSeries.coeff_single_same]; exact hc⟩
  rw [HahnSeries.C_apply]; exact single_mem_ballLS le_rfl c

theorem zfun_finite_unramified' {σ G : ℂ[X]} {a : ℕ} (ha : a ≠ 0) (hσ : σ ≠ 0)
    (hG : LemGEq σ G a) (x₀ : ℂ) (h : IsU0 (lser (transK x₀ (zfun G σ a)))) :
    IsU0 (lser (transK x₀ (dKt (zfun G σ a)))) := by
  have ha' : 0 < a := Nat.pos_of_ne_zero ha
  set u := lser (transK x₀ (zfun G σ a)) with hu
  set v := lser (transK x₀ (ι G)) with hv
  set D := lser (transK x₀ (dKt (zfun G σ a))) with hD
  have hG0 : ι G ≠ 0 := Found.algebraMap_ne_zero (G_ne_zero' ha' hσ hG)
  have hv0 : v ≠ 0 := by
    rw [hv]; exact (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr hG0)
  have hvB : v ∈ ballLS 0 := by rw [hv, transK_ι]; exact lser_ι_mem _
  have hDB : D ∈ ballLS 0 := by
    rw [hD, ← dKt_transK, lser_dKt]; exact dLS_mem_ballLS_zero h.1
  have hℓ : (ell σ a : ℂ) ≠ 0 := by exact_mod_cast (ell_pos (σ := σ) ha').ne'
  have hrel : D * v = u * HahnSeries.C (ell σ a : ℂ) := by
    rw [hD, hu, hv, dKt_zfun ha' hσ hG, ← lser_natCast, ← map_mul, ← map_mul, ← map_mul,
      div_mul_cancel₀ _ hG0, map_mul, map_natCast]
  have hv00 : v.coeff 0 ≠ 0 := by
    intro h0
    have := congrArg (fun w : LS => w.coeff 0) hrel
    rw [IsU0.coeff_mul hDB hvB, h0, mul_zero, IsU0.coeff_mul h.1 (isU0_C hℓ).1,
      HahnSeries.C_apply, HahnSeries.coeff_single_same] at this
    exact mul_ne_zero h.2 hℓ this.symm
  have hvU : IsU0 v := ⟨hvB, hv00⟩
  have : D = u * HahnSeries.C (ell σ a : ℂ) * v⁻¹ := by
    rw [← hrel, mul_assoc, mul_inv_cancel₀ hv0, mul_one]
  rw [this]
  exact (h.mul (isU0_C hℓ)).mul hvU.inv

end DC1.H1F
