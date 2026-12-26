import DC1.H1.Lfield
import DC1.Reduction.Forms
import DC1.Common.WeylHom
import DC1.Common.Finite

/-!
# `C_x` on the `x`-side (before Proposition `C:prop:W1`)

`E' = ιD(Ê)` with `Ê = Frac B_T = X.z.E`. Inputs:
* scalars and `θ_x` lie in the right places (`ιD_algebraMap`, `ιS_theta`);
* the powers of `θ_x` are left dependent over `Ê` (`CElt.finiteDimensional`);
* `T ∈ Ê` has order `-w ≠ 0` at `y = 0`;
* all lowest shifts of `ιD(Ê)` lie in `eℤ` (value group, transported from `t = 0` by
  `HalfInt.extendD_fourierX` and `HalfInt.ext_conj`).
-/

noncomputable section

namespace DC1.H1Skew

open Polynomial AlgebraicAnalysis.OreAssociativity

attribute [local instance 10000] Found.ringD

theorem xside_psi' {y : CElt} {a b a' b' : ℕ} (X : XSide y a b a' b') : X.ψ = HalfInt.fourierX := by
  apply AlgEquiv.coe_algHom_injective
  apply algHom_ext_A
  · show X.ψ tA = HalfInt.fourierX tA; rw [X.ψ_t, HalfInt.fourierX_tA]
  · show X.ψ dA = HalfInt.fourierX dA; rw [X.ψ_d, HalfInt.fourierX_dA]

theorem ofLS_C (c : ℂ) : ofLS (HahnSeries.C c) = scal c := by
  ext k
  rw [cf_ofLS, scal, cf_mono, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem ιD_algebraMap (c : ℂ) : ιD (algebraMap ℂ 𝒟 c) = scal c := by
  rw [show algebraMap ℂ 𝒟 c = ιA (algebraMap ℂ A c) from rfl, ιD_ιA, ιAS, RingHom.comp_apply,
    Found.jA_algebraMap, ιS_coeff, IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, HalfInt.Ψ_poly,
    Polynomial.algebraMap_eq]
  rw [show HalfInt.φinf (C c) = HahnSeries.C c by simp [HalfInt.φinf]]
  exact ofLS_C c

/-- `θ_x = x ∂_x` in `𝒟`. -/
def θD : 𝒟 := ιR (tR * dR)

theorem ιD_θD : ιD θD = θX := by
  rw [θD, ιD_ιR, map_mul]
  show ιS (normalCoefficient oreD (algebraMap ℂ[X] Kt X)) * ιS (normalVariable oreD) = θX
  rw [ιS_coeff, ιS_var, ← pow_one (X : ℂ[X]), HalfInt.Ψ_X_pow 1]
  have : ofLS (HahnSeries.single (-((1 : ℕ) : ℤ)) (1 : ℂ)) = mono (-1) 1 := by
    ext k
    rw [cf_ofLS, cf_mono, HahnSeries.coeff_single]
    split_ifs <;> simp_all
  rw [this, dX, mono_mul_mono, θX, map_one, one_mul]
  simp

/-! ## Inputs from `Ê = X.z.E` -/

variable {y : CElt} {a b a' b' e : ℕ}

/-- `E' = ιD(Ê)`. -/
def Ehat (X : XSide y a b a' b') : Subfield SX := X.z.E.map ιD

theorem algebraMap_mem_E (x : CElt) (c : ℂ) : algebraMap ℂ 𝒟 c ∈ x.E :=
  Subfield.subset_closure ((Bsub x.P x.Q).algebraMap_mem c)

theorem P_mem_E (x : CElt) : x.P ∈ x.E :=
  Subfield.subset_closure (Algebra.subset_adjoin (Set.mem_insert _ _))

theorem scal_mem_Ehat (X : XSide y a b a' b') (c : ℂ) : scal c ∈ Ehat X :=
  ⟨_, algebraMap_mem_E X.z c, ιD_algebraMap c⟩

/-- `Ê ⊂ formAlg(E)`. -/
theorem zE_le (X : XSide y a b a' b') :
    X.z.E ≤ y.E.map (formAlg X.ψ X.κ).toRingHom := by
  have hP : X.z.P = formAlg X.ψ X.κ y.P := X.hP
  have hQ : X.z.Q = formAlg X.ψ X.κ y.Q := X.hQ
  show Subfield.closure (Bsub X.z.P X.z.Q : Set 𝒟) ≤ _
  rw [Subfield.closure_le, hP, hQ, bsub_map]
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨c, Subfield.subset_closure hc, rfl⟩

/-- **Value group at `y = 0`**: lowest shifts of nonzero elements of `ιD(Ê)` lie in `eℤ`. -/
theorem Ehat_dvd (hy : y.IsTypeF a b a' b' e) (X : XSide y a b a' b') :
    ∀ v ∈ Ehat X, v ≠ 0 → (e : ℤ) ∣ ord v := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hvg, -⟩ := id hy
  rintro _ ⟨u, hu, rfl⟩ hv0
  have hu0 : u ≠ 0 := by rintro rfl; exact hv0 (map_zero _)
  obtain ⟨c, hc, rfl⟩ := zE_le X hu
  have hc0 : c ≠ 0 := by rintro rfl; exact hu0 (map_zero _)
  have hψc0 : extAut X.ψ c ≠ 0 := fun h =>
    hc0 ((extAut_bijective X.ψ).1 (by rw [h, map_zero]))
  rw [ord_ιD hu0]
  have hval : extendD HalfInt.lowShiftInf ((formAlg X.ψ X.κ).toRingHom c) = ν0D c := by
    show extendD HalfInt.lowShiftInf (formAlg X.ψ X.κ c) = _
    rw [formAlg_apply, HalfInt.ext_conj HalfInt.lowShiftInf HalfInt.lowShiftInf_mul X.κ hψc0,
      xside_psi' X, HalfInt.extendD_fourierX hc0]
    rfl
  rw [hval]
  have hmem : ν0D c ∈ y.valueGroup := AddSubgroup.subset_closure ⟨c, ⟨hc, hc0⟩, rfl⟩
  rw [hvg, AddSubgroup.mem_zmultiples_iff] at hmem
  obtain ⟨k, hk⟩ := hmem
  exact ⟨k, by rw [← hk]; ring⟩

/-- `ιD(P_z) = ιS T` has order `-(b - a) ≠ 0`. -/
theorem ord_T (X : XSide y a b a' b') (hab : a < b) :
    ord (ιD X.z.P) = -((b : ℤ) - a) := by
  rw [← X.hT, ιD_ιR]
  have hT0 : X.T ≠ 0 := by
    intro h; apply X.lowT.1.1
    rw [h]; unfold shiftPolyInf
    rw [show coeffs (0 : Rt) = 0 from map_zero (normalFormAddEquiv oreD).symm, support_zero,
      Finset.sum_empty]
  rw [ord_ιS hT0, HalfInt.lowShiftInf_eq X.lowT.1]

/-- The powers of `θ_x` are left dependent over `ιD(Ê)`. -/
theorem theta_dep (X : XSide y a b a' b') :
    ∃ (r : ℕ) (u : ℕ → SX), (∀ i, u i ∈ Ehat X) ∧ (∃ i ∈ Finset.range (r + 1), u i ≠ 0) ∧
      ∑ i ∈ Finset.range (r + 1), u i * θX ^ i = 0 := by
  classical
  have hfin := X.z.finiteDimensional
  have hnot := Module.Finite.not_linearIndependent_of_infinite (R := X.z.E) (M := 𝒟)
    (fun i : ℕ => θD ^ i)
  rw [not_linearIndependent_iff] at hnot
  obtain ⟨s, g, hsum, i0, hi0s, hi0⟩ := hnot
  set r := s.sup id
  have hsr : ∀ i ∈ s, i ∈ Finset.range (r + 1) := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  refine ⟨r, fun i => if i ∈ s then ιD (g i) else 0, fun i => ?_, ⟨i0, hsr i0 hi0s, ?_⟩, ?_⟩
  · beta_reduce
    split_ifs
    · exact ⟨g i, (g i).2, rfl⟩
    · exact (Ehat X).zero_mem
  · beta_reduce
    rw [if_pos hi0s]
    intro h
    apply hi0
    apply Subtype.ext
    exact ιD_eq_zero h
  · beta_reduce
    rw [← Finset.sum_subset (fun i hi => hsr i hi) (fun i _ hi => by rw [if_neg hi, zero_mul])]
    rw [Finset.sum_congr rfl (fun i hi => by rw [if_pos hi])]
    have := congrArg ιD hsum
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Subfield.smul_def, smul_eq_mul, map_mul, map_pow, ιD_θD]

/-- **`C_x`** (Lemmas `lem:Lfield`, `lem:C`, `rot:lem:Cchoice` at `y = 0`): there is
`C_x = 1 + Σ_{k > 0, e ∤ k} x^{-k} c_k(θ_x)` with all shifts of `C_x⁻¹ Ê C_x` in `eℤ`. -/
theorem Cx_exists (hy : y.IsTypeF a b a' b' e) (X : XSide y a b a' b') :
    ∃ C : SX, Low (C - 1) 1 ∧ (∀ k, (e : ℤ) ∣ k → k ≠ 0 → cf C k = 0) ∧
      ∀ u ∈ X.z.E, ShiftsIn e (C⁻¹ * ιD u * C) := by
  obtain ⟨-, Pt, Qt, -, -, hPt, -, -, hab, -⟩ := id hy
  obtain ⟨r, u, hu, hne, hrel⟩ := theta_dep X
  have hw0 : ιD X.z.P ≠ 0 := by
    intro h; have := ord_T X hab
    rw [h, show ord (0 : SX) = 0 from HahnSeries.order_zero] at this; omega
  obtain ⟨ϑ, hϑE, hϑ⟩ := exists_vartheta (Ehat X) (scal_mem_Ehat X) hu hne hrel
    ⟨X.z.P, P_mem_E X.z, rfl⟩ hw0 (by rw [ord_T X hab]; omega)
  obtain ⟨C, h1, h2, h3⟩ := Cx_of_inputs (Ehat X).toSubring (scal_mem_Ehat X) hϑE hϑ e
    (Ehat_dvd hy X)
  exact ⟨C, h1, h2, fun v hv => h3 _ ⟨v, hv, rfl⟩⟩

end DC1.H1Skew
