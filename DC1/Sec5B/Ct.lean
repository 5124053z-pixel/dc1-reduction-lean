import DC1.Indicial.Skew0
import DC1.Indicial.Orbit
import DC1.Common.Finite
import DC1.Sec5B.Spec0

/-!
# `ϑ` and the conjugation `C` at `t = 0` (Lemmas `lem:Lfield`, `lem:C`, §`ssec:Lfield`)

In `𝒮 = SX` (the shift-series skew field of `DC1/H1/`, read on the `t`-side through `Indicial.ι0`,
`Indicial.ι0D`), for `x ∈ 𝒞` at `t = 0` (`At0`):

* `exists_Ct`: there are `a, b ∈ B_t = ⟨P_t, Q_t, ℂ⟩` (`b ≠ 0`) such that `ϑ = ι(b)⁻¹ ι(a)` lies in
  `ι0D(E)` and `ϑ - θ` has shifts `≥ 1`. `C := 1 + Dser (ϑ - θ)` satisfies `ϑ C = C θ` and
  `C - 1` has shifts `≥ 1`. All shifts of `C⁻¹ ι0D(E) C` lie in `eℤ`.

Inputs: `𝒟` is finite-dimensional over `E` (`CElt.finiteDimensional`), `P` has lowest shift
`-w ≠ 0`, and the value group is `eℤ`. Then the generic results `H1Skew.exists_vartheta`,
`H1Skew.lemC_solve` and `H1Skew.lemC` apply. `E = Frac B` consists of quotients `b⁻¹ a`
(`Sec5B.fracB`, Ore), lifted to `B_t` by `bsub_lift`.

(Recall that the `θ` of `SX` is `-θ_t`; see `DC1/Indicial/Skew0.lean`.)
-/

noncomputable section

namespace DC1.Sec5B

open DC1 Polynomial

attribute [local instance 10000] Found.ringD

/-- `ι0D(E) ⊂ 𝒮`. -/
def Et0 (x : CElt) : Subfield H1Skew.SX := x.E.map Indicial.ι0D

theorem scal_mem_Et0 (x : CElt) (c : ℂ) : H1Skew.scal c ∈ Et0 x :=
  ⟨_, Subfield.subset_closure ((Bsub x.P x.Q).algebraMap_mem c), Indicial.ι0D_algebraMap c⟩

theorem ι0D_injective : Function.Injective Indicial.ι0D := Indicial.ι0D.injective

/-- The powers of `θ` are left dependent over `ι0D(E)`. -/
theorem theta0_dep (x : CElt) :
    ∃ (r : ℕ) (u : ℕ → H1Skew.SX), (∀ i, u i ∈ Et0 x) ∧ (∃ i ∈ Finset.range (r + 1), u i ≠ 0) ∧
      ∑ i ∈ Finset.range (r + 1), u i * H1Skew.θX ^ i = 0 := by
  classical
  have hfin := x.finiteDimensional
  have hnot := Module.Finite.not_linearIndependent_of_infinite (R := x.E) (M := 𝒟)
    (fun i : ℕ => Indicial.θD0 ^ i)
  rw [not_linearIndependent_iff] at hnot
  obtain ⟨s, g, hsum, i0, hi0s, hi0⟩ := hnot
  set r := s.sup id
  have hsr : ∀ i ∈ s, i ∈ Finset.range (r + 1) := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  refine ⟨r, fun i => if i ∈ s then Indicial.ι0D (g i) else 0, fun i => ?_, ⟨i0, hsr i0 hi0s, ?_⟩, ?_⟩
  · beta_reduce
    split_ifs
    · exact ⟨g i, (g i).2, rfl⟩
    · exact (Et0 x).zero_mem
  · beta_reduce
    rw [if_pos hi0s]
    intro h
    apply hi0
    apply Subtype.ext
    exact ι0D_injective (by rw [h, ZeroMemClass.coe_zero, map_zero])
  · beta_reduce
    rw [← Finset.sum_subset (fun i hi => hsr i hi) (fun i _ hi => by rw [if_neg hi, zero_mul])]
    rw [Finset.sum_congr rfl (fun i hi => by rw [if_pos hi])]
    have := congrArg Indicial.ι0D hsum
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Subfield.smul_def, smul_eq_mul, map_mul, map_pow, Indicial.ι0D_θD0]

open DC1.HalfInt (At0)

variable {x : CElt} {Pt Qt : Rt} {w e : ℕ}

theorem Pt_ne_zero (h : At0 x Pt Qt w e) : Pt ≠ 0 := by
  rintro rfl; apply h.low.1; unfold shiftPoly coeffs; simp

/-- Lowest shifts of `ι0D(E) ∖ 0` lie in `eℤ` (value group). -/
theorem Et0_dvd (h : At0 x Pt Qt w e) : ∀ v ∈ Et0 x, v ≠ 0 → (e : ℤ) ∣ H1Skew.ord v := by
  rintro _ ⟨u, hu, rfl⟩ hv0
  have hu0 : u ≠ 0 := by rintro rfl; exact hv0 (map_zero _)
  rw [Indicial.ord_ι0D hu0]
  have hmem : ν0D u ∈ x.valueGroup := AddSubgroup.subset_closure ⟨u, ⟨hu, hu0⟩, rfl⟩
  rw [h.vg, AddSubgroup.mem_zmultiples_iff] at hmem
  obtain ⟨k, hk⟩ := hmem
  exact ⟨k, by rw [← hk]; ring⟩

/-- `ϑ = ι(b)⁻¹ ι(a)`. -/
def varth (a b : Rt) : H1Skew.SX := (Indicial.ι0 b)⁻¹ * Indicial.ι0 a

/-- `C = 1 + Dser (ϑ - θ)` (Lemma `lem:C`). -/
def Ct (a b : Rt) : H1Skew.SX := 1 + H1Skew.Dser (varth a b - H1Skew.θX)

/-- **`ϑ` and `C` at `t = 0`.** -/
theorem exists_Ct (h : At0 x Pt Qt w e) :
    ∃ a ∈ Indicial.Bt Pt Qt, ∃ b ∈ Indicial.Bt Pt Qt, b ≠ 0 ∧
      varth a b ∈ Et0 x ∧ H1Skew.Low (varth a b - H1Skew.θX) 1 ∧
      varth a b * Ct a b = Ct a b * H1Skew.θX ∧ H1Skew.Low (Ct a b - 1) 1 ∧
      ∀ z ∈ Et0 x, H1Skew.ShiftsIn (e : ℤ) ((Ct a b)⁻¹ * z * Ct a b) := by
  obtain ⟨r, u, hu, hne, hrel⟩ := theta0_dep x
  have hP0 := Pt_ne_zero h
  have hxP : x.P ≠ 0 := by rw [← h.hP]; exact (map_ne_zero_iff _ ιR_injective).2 hP0
  have hord : H1Skew.ord (Indicial.ι0D x.P) = -(w : ℤ) := by
    rw [Indicial.ord_ι0D hxP, ← h.hP, ν0D_ιR hP0, lowShift_of_has h.low]
  have hw0 : Indicial.ι0D x.P ≠ 0 := (map_ne_zero_iff _ ι0D_injective).2 hxP
  have hwpos : (0 : ℤ) < w := by exact_mod_cast h.wpos
  obtain ⟨ϑ, hϑE, hϑ⟩ := H1Skew.exists_vartheta (Et0 x) (scal_mem_Et0 x) hu hne hrel
    ⟨x.P, Subfield.subset_closure (Algebra.subset_adjoin (Set.mem_insert _ _)), rfl⟩ hw0
    (by rw [hord]; omega)
  obtain ⟨z, hz, rfl⟩ := hϑE
  obtain ⟨a', ha', b', hb', hb'0, rfl⟩ := E_le_fracB x hz
  have hS : ∀ c : ℂ, cR c ∈ Indicial.Bt Pt Qt := fun c => Indicial.cst_mem_Bt Pt Qt c
  obtain ⟨A, hA, rfl⟩ := bsub_lift x h.hP h.hQ (Indicial.Bt Pt Qt) (Indicial.P_mem_Bt Pt Qt)
    (Indicial.Q_mem_Bt Pt Qt) hS a' ha'
  obtain ⟨B, hB, rfl⟩ := bsub_lift x h.hP h.hQ (Indicial.Bt Pt Qt) (Indicial.P_mem_Bt Pt Qt)
    (Indicial.Q_mem_Bt Pt Qt) hS b' hb'
  have hB0 : B ≠ 0 := by rintro rfl; exact hb'0 (map_zero _)
  have hvar : Indicial.ι0D ((ιR B)⁻¹ * ιR A) = varth A B := by
    rw [map_mul, map_inv₀, Indicial.ι0D_ιR, Indicial.ι0D_ιR]; rfl
  rw [hvar] at hϑ
  refine ⟨A, hA, B, hB, hB0, ⟨_, hz, hvar⟩, hϑ, H1Skew.lemC_solve hϑ, ?_, ?_⟩
  · show H1Skew.Low (1 + H1Skew.Dser _ - 1) 1
    rw [add_sub_cancel_left]; exact H1Skew.low_Dser _
  · intro v hv
    exact H1Skew.lemC (Et0 x).toSubring (scal_mem_Et0 x) (⟨_, hz, hvar⟩ : varth A B ∈ Et0 x) hϑ e
      (Et0_dvd h) v hv

end DC1.Sec5B
