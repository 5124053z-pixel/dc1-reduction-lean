import DC1.Indicial.StarCal
import DC1.Sec5B.StarBridge

/-!
# Proposition `prop:star` for `U_1(β)` and `U_2(β)`

`star_formula` (trace formula + calibration) applied to the `T`-models of `U_1(β)`, `U_2(β)`
(`Sec5B.bridge_U1`, `Sec5B.bridge_U2`).
-/

noncomputable section

namespace DC1.Indicial

open DC1 DC1.HalfInt Polynomial DC1.Sec5B

attribute [-instance] Indicial.instModuleK

variable {x : CElt} {Pt Qt : Rt} {w e : ℕ}

theorem star_of (h : At0 x Pt Qt w e) (β : ℂ) (U : Submodule ℂ LS) (I : Finset ℕ)
    (hI : IsClassSet U e I)
    (hbr : ∃ W : Submodule ℂ (TV ℂ),
      (∀ u ∈ W, act (scalN β) Pt u ∈ W) ∧ (∀ u ∈ W, act (scalN β) Qt u ∈ W) ∧
      (∃ i₀, ∀ u ∈ W, Ge i₀ u) ∧ ∃ N₁ : ℤ, ∀ n ≥ N₁, PosT W n ↔ n ∈ positions U) :
    ∃ m : ℤ, (I.card : ℂ) * β + (∑ i ∈ I, (i : ℂ)) - (I.card : ℂ) * ((e : ℂ) - 1) / 2 =
      (e : ℂ) * m := by
  have he : 0 < e := h.epos
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  obtain ⟨W, hWP, hWQ, ⟨i₀, hi₀⟩, N₁, hN₁⟩ := hbr
  obtain ⟨hsub, N', hN'⟩ := hI
  obtain ⟨N₂, hN₂⟩ := star_formula h β W hWP hWQ i₀ hi₀ I hsub (max N₁ N')
    (fun n hn => (hN₁ n (le_trans (le_max_left _ _) hn)).trans
      (hN' n (le_trans (le_max_right _ _) hn)))
  set A : ℤ := |N₂|
  set N : ℤ := e * A with hN
  have hNge : N₂ ≤ N := by
    have : (1 : ℤ) ≤ e := by exact_mod_cast he
    have := le_abs_self N₂; have := abs_nonneg N₂
    nlinarith
  have hD := hN₂ N hNge ⟨A, hN⟩
  set D := Module.finrank ℂ (Uq W N)
  have hNc : (N : ℂ) = e * A := by rw [hN]; push_cast; ring
  have hsum : (e : ℂ) * ∑ i ∈ I, ((β + N + i) / e - ((e : ℂ) - 1) / (2 * e)) =
      I.card * β + I.card * N + (∑ i ∈ I, (i : ℂ)) - I.card * ((e : ℂ) - 1) / 2 := by
    rw [Finset.mul_sum]
    have : ∀ i : ℕ, (e : ℂ) * ((β + N + i) / e - ((e : ℂ) - 1) / (2 * e)) =
        (β + N - ((e : ℂ) - 1) / 2) + i := fun i => by field_simp; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  refine ⟨(D : ℤ) - I.card * A, ?_⟩
  push_cast
  linear_combination (-(e : ℂ)) * hD - hsum - (I.card : ℂ) * hNc

/-- Proposition `prop:star` for `U = U_1(β)`. -/
theorem star_U1' (h : At0 x Pt Qt w e) (β : ℂ) (I : Finset ℕ) (hI : IsClassSet (U1 β Pt) e I) :
    ∃ m : ℤ, (I.card : ℂ) * β + (∑ i ∈ I, (i : ℂ)) - (I.card : ℂ) * ((e : ℂ) - 1) / 2 =
      (e : ℂ) * m :=
  star_of h β _ I hI (bridge_U1 h β)

/-- Proposition `prop:star` for `U = U_2(β)`. -/
theorem star_U2' (h : At0 x Pt Qt w e) (β : ℂ) (I : Finset ℕ) (hI : IsClassSet (U2 β Pt) e I) :
    ∃ m : ℤ, (I.card : ℂ) * β + (∑ i ∈ I, (i : ℂ)) - (I.card : ℂ) * ((e : ℂ) - 1) / 2 =
      (e : ℂ) * m :=
  star_of h β _ I hI (bridge_U2 h β)

end DC1.Indicial
