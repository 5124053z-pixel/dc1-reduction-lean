import DC1.HalfInt.XSideAux
import DC1.Common.Bernstein
import DC1.Found.Final
import DC1.HalfInt.LowInf

/-!
# F1: the Fourier isomorphism exchanges `v_{ρ,σ}` and `v_{σ,ρ}` (Lemma `lem:fourier`)

`𝓕 : t ↦ -∂, ∂ ↦ t` (`fourierX = fourier.symm`). On `A`, expand `a = Σ c_{ij} t^i ∂^j` in the
PBW basis. Then `v_{ρ,σ}(a) ≥ ρ i + σ j` for every monomial of the expansion (the coefficient of
`∂^j` in `ℂ(t)[∂]` is the polynomial `Σ_i c_{ij} t^i`), and `𝓕(a) = Σ c_{ij} (-∂)^i t^j` is a sum
of terms of value `ρ i + σ j` for `v_{σ,ρ}`; hence `v_{σ,ρ}(𝓕 a) ≤ v_{ρ,σ}(a)`. As `𝓕⁴ = id`,
the four inequalities around the cycle give equality. Then extend to `𝒟 = Frac A`.
-/

noncomputable section

namespace DC1.HalfInt

open DC1 AlgebraicAnalysis AlgebraicAnalysis.Weyl AlgebraicAnalysis.OreAssociativity
  OreLocalization Polynomial
open scoped nonZeroDivisors

/-- The paper's Fourier isomorphism `𝓕 : t ↦ -∂, ∂ ↦ t`. -/
def fourierX : A ≃ₐ[ℂ] A := fourier.symm

theorem fourierX_tA : fourierX tA = -dA := by
  rw [fourierX, AlgEquiv.symm_apply_eq, map_neg, fourier_dA, neg_neg]

theorem fourierX_dA : fourierX dA = tA := by
  rw [fourierX, AlgEquiv.symm_apply_eq, fourier_tA]

theorem fourierX_four (a : A) : fourierX (fourierX (fourierX (fourierX a))) = a := by
  have h : ((fourierX : A →ₐ[ℂ] A).comp ((fourierX : A →ₐ[ℂ] A).comp
      ((fourierX : A →ₐ[ℂ] A).comp (fourierX : A →ₐ[ℂ] A)))) = AlgHom.id ℂ A :=
    algHom_ext_A _ _ (by simp [fourierX_tA, fourierX_dA])
      (by simp [fourierX_tA, fourierX_dA])
  exact congrArg (fun f : A →ₐ[ℂ] A => f a) h

/-! ## `v_{ρ,σ}` on `ℂ(t)[∂]`: monomials and an upper bound -/

theorem vR_le_of_bnd {ρ σ : ℕ} {L : Rt} (hL : L ≠ 0) {K : ℤ}
    (h : Found.Bnd (ρ := ρ) (σ := σ) K (coeffs L)) : vR ρ σ L ≤ K := by
  have hle : ∀ j ∈ (coeffs L).support,
      (ρ : ℤ) * intDeg ((coeffs L).coeff j) + (σ : ℤ) * j ≤ K := by
    intro j hj
    rcases h j with h0 | h1
    · exact absurd h0 (mem_support_iff.1 hj)
    · exact h1
  unfold vR
  have hne : (coeffs L).support.Nonempty :=
    Polynomial.support_nonempty.mpr (Found.coeffs_ne_zero' hL)
  have h1 := Finset.sup_le (f := fun j =>
    (((ρ : ℤ) * intDeg ((coeffs L).coeff j) + (σ : ℤ) * j : ℤ) : WithBot ℤ))
    (a := (K : WithBot ℤ)) (fun j hj => WithBot.coe_le_coe.mpr (hle j hj))
  obtain ⟨j0, hj0⟩ := hne
  have h2 := Finset.le_sup (f := fun j =>
    (((ρ : ℤ) * intDeg ((coeffs L).coeff j) + (σ : ℤ) * j : ℤ) : WithBot ℤ)) hj0
  revert h1 h2
  generalize ((coeffs L).support.sup fun j =>
    (((ρ : ℤ) * intDeg ((coeffs L).coeff j) + (σ : ℤ) * j : ℤ) : WithBot ℤ)) = s
  intro h1 h2
  cases s with
  | bot => exact absurd h2 (WithBot.not_coe_le_bot _)
  | coe b => exact WithBot.coe_le_coe.mp h1

theorem vR_mono (ρ σ : ℕ) {f : Kt} (hf : f ≠ 0) (n : ℕ) :
    vR ρ σ (normalCoefficient oreD f * dR ^ n) = ρ * intDeg f + σ * n := by
  apply Found.vR_eq_of
  · intro j hj
    rw [coeffs_mono] at hj ⊢
    rw [support_monomial n hf, Finset.mem_singleton] at hj
    subst hj
    rw [coeff_monomial, if_pos (Eq.refl _)]
  · refine ⟨n, ?_, ?_⟩
    · rw [coeffs_mono, support_monomial n hf]; exact Finset.mem_singleton_self n
    · rw [coeffs_mono, coeff_monomial, if_pos (Eq.refl _)]

theorem mono_ne_zero {f : Kt} (hf : f ≠ 0) (n : ℕ) : normalCoefficient oreD f * dR ^ n ≠ 0 :=
  ne_zero_of_coeffs (j := n) (by rw [coeffs_mono, coeff_monomial, if_pos (Eq.refl _)]; exact hf)

/-! ## The PBW expansion -/

/-- The PBW basis `t^i ∂^j` of `A`. -/
abbrev pbw : Module.Basis (PhaseVar 1 →₀ ℕ) ℂ A := PBW.presentedPBWBasis ℂ 1

/-- The `t`-exponent. -/
def ie (m : PhaseVar 1 →₀ ℕ) : ℕ := m (Sum.inl 0)

/-- The `∂`-exponent. -/
def je (m : PhaseVar 1 →₀ ℕ) : ℕ := m (Sum.inr 0)

theorem pbw_eq (m : PhaseVar 1 →₀ ℕ) : pbw m = tA ^ ie m * dA ^ je m := by
  rw [← pbw_monoExp]
  congr 1
  ext x
  rcases x with x | x <;> fin_cases x <;> simp [monoExp, ie, je]

theorem mono_inj {m m' : PhaseVar 1 →₀ ℕ} (h1 : ie m = ie m') (h2 : je m = je m') : m = m' := by
  ext x
  rcases x with x | x <;> fin_cases x
  · exact h1
  · exact h2

theorem expand (a : A) :
    a = ∑ m ∈ (pbw.repr a).support, pbw.repr a m • (tA ^ ie m * dA ^ je m) := by
  conv_lhs => rw [← pbw.linearCombination_repr a]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun m _ => by rw [pbw_eq]

theorem jA_term (c : ℂ) (i j : ℕ) :
    Found.jA (c • (tA ^ i * dA ^ j)) =
      normalCoefficient oreD (algebraMap ℂ[X] Kt (monomial i c)) * dR ^ j := by
  rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow, Found.jA_algebraMap, Found.jA_tA,
    Found.jA_dA, tR, ← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
    IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt c, mul_assoc, Polynomial.algebraMap_eq]

theorem jA_Fterm (c : ℂ) (i j : ℕ) :
    Found.jA (c • ((-dA) ^ i * tA ^ j)) =
      (normalCoefficient oreD (algebraMap ℂ[X] Kt (C (c * (-1) ^ i))) * dR ^ i) *
        (normalCoefficient oreD (algebraMap ℂ[X] Kt (X ^ j)) * dR ^ 0) := by
  rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow, map_neg, Found.jA_algebraMap,
    Found.jA_tA, Found.jA_dA, tR, pow_zero, mul_one, neg_pow, map_mul, map_pow (C : ℂ →+* ℂ[X]),
    map_neg, map_one, map_mul, map_mul, map_pow, map_pow, map_pow, map_neg, map_neg, map_one,
    map_one, IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt c]
  simp only [mul_assoc, map_pow, Polynomial.algebraMap_eq]

theorem intDeg_C {c : ℂ} : intDeg (algebraMap ℂ[X] Kt (C c)) = 0 := by
  rw [intDeg_algebraMap', natDegree_C, Nat.cast_zero]

/-! ## The two bounds -/

theorem coeffs_jA_coeff (a : A) {m₀ : PhaseVar 1 →₀ ℕ} (hm₀ : m₀ ∈ (pbw.repr a).support) :
    ∃ q : ℂ[X], (coeffs (Found.jA a)).coeff (je m₀) = algebraMap ℂ[X] Kt q ∧
      q.coeff (ie m₀) = pbw.repr a m₀ := by
  classical
  set S := (pbw.repr a).support
  set c := pbw.repr a
  set q : ℂ[X] := ∑ m ∈ S, if je m = je m₀ then monomial (ie m) (c m) else 0 with hq_def
  have hjA : Found.jA a =
      ∑ m ∈ S, normalCoefficient oreD (algebraMap ℂ[X] Kt (monomial (ie m) (c m))) * dR ^ je m := by
    conv_lhs => rw [expand a]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => jA_term _ _ _
  have hco : (coeffs (Found.jA a)).coeff (je m₀) = algebraMap ℂ[X] Kt q := by
    rw [hjA, show coeffs (∑ m ∈ S, normalCoefficient oreD
        (algebraMap ℂ[X] Kt (monomial (ie m) (c m))) * dR ^ je m) =
        ∑ m ∈ S, coeffs (normalCoefficient oreD
        (algebraMap ℂ[X] Kt (monomial (ie m) (c m))) * dR ^ je m) from
        map_sum (normalFormAddEquiv oreD).symm _ _, finsetSum_coeff, hq_def, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeffs_mono, coeff_monomial]
    split_ifs <;> simp
  have hqc : q.coeff (ie m₀) = c m₀ := by
    rw [hq_def, finsetSum_coeff, Finset.sum_eq_single m₀]
    · simp
    · intro m _ hm
      split_ifs with h
      · rw [coeff_monomial, if_neg]
        intro h'
        exact hm (mono_inj h' h)
      · simp
    · intro h; exact absurd hm₀ h
  exact ⟨q, hco, hqc⟩

theorem le_vR_jA (ρ σ : ℕ) (a : A) {m₀ : PhaseVar 1 →₀ ℕ} (hm₀ : m₀ ∈ (pbw.repr a).support) :
    (ρ : ℤ) * ie m₀ + σ * je m₀ ≤ vR ρ σ (Found.jA a) := by
  obtain ⟨q, hco, hqc⟩ := coeffs_jA_coeff a hm₀
  have hc0 : pbw.repr a m₀ ≠ 0 := Finsupp.mem_support_iff.1 hm₀
  have hq0 : q ≠ 0 := by
    intro h; rw [h, coeff_zero] at hqc; exact hc0 hqc.symm
  have hdeg : ie m₀ ≤ q.natDegree := le_natDegree_of_ne_zero (by rw [hqc]; exact hc0)
  have hmem : je m₀ ∈ (coeffs (Found.jA a)).support := by
    rw [mem_support_iff, hco]; exact Found.algebraMap_ne_zero hq0
  have h := Found.le_vR' (ρ := ρ) (σ := σ) hmem
  rw [hco, intDeg_algebraMap'] at h
  have : (ρ : ℤ) * ie m₀ ≤ ρ * q.natDegree :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hdeg) (Int.natCast_nonneg ρ)
  linarith

theorem vR_fourierX_le (ρ σ : ℕ) {a : A} (ha : a ≠ 0) :
    vR σ ρ (Found.jA (fourierX a)) ≤ vR ρ σ (Found.jA a) := by
  classical
  set S := (pbw.repr a).support
  set c := pbw.repr a
  have hFa : fourierX a ≠ 0 := (map_ne_zero_iff _ fourierX.injective).2 ha
  have hF : Found.jA (fourierX a) = ∑ m ∈ S, Found.jA (c m • ((-dA) ^ ie m * tA ^ je m)) := by
    conv_lhs => rw [expand a]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, map_mul, map_pow, map_pow, fourierX_tA, fourierX_dA]
  apply vR_le_of_bnd (Found.jA_ne_zero hFa)
  rw [hF, show coeffs (∑ m ∈ S, Found.jA (c m • ((-dA) ^ ie m * tA ^ je m))) =
      ∑ m ∈ S, coeffs (Found.jA (c m • ((-dA) ^ ie m * tA ^ je m))) from
      map_sum (normalFormAddEquiv oreD).symm _ _]
  refine Found.bnd_sum _ _ fun m hm => Found.bnd_mono (Found.bnd_vR _) ?_
  have hc0 : c m ≠ 0 := Finsupp.mem_support_iff.1 hm
  have hc1 : algebraMap ℂ[X] Kt (C (c m * (-1) ^ ie m)) ≠ 0 :=
    Found.algebraMap_ne_zero (C_ne_zero.2 (mul_ne_zero hc0 (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))))
  have hc2 : algebraMap ℂ[X] Kt (X ^ je m) ≠ 0 :=
    Found.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
  rw [jA_Fterm, vR_mul' σ ρ _ _ (mono_ne_zero hc1 _) (mono_ne_zero hc2 _), vR_mono σ ρ hc1,
    vR_mono σ ρ hc2, intDeg_C, intDeg_algebraMap', natDegree_X_pow]
  have := le_vR_jA ρ σ a hm
  push_cast
  linarith

theorem vR_fourierX (ρ σ : ℕ) {a : A} (ha : a ≠ 0) :
    vR σ ρ (Found.jA (fourierX a)) = vR ρ σ (Found.jA a) := by
  have ne : ∀ {b : A}, b ≠ 0 → fourierX b ≠ 0 := fun hb => (map_ne_zero_iff _ fourierX.injective).2 hb
  have h1 := vR_fourierX_le ρ σ ha
  have h2 := vR_fourierX_le σ ρ (ne ha)
  have h3 := vR_fourierX_le ρ σ (ne (ne ha))
  have h4 := vR_fourierX_le σ ρ (ne (ne (ne ha)))
  rw [fourierX_four] at h4
  linarith

/-! ## Extension to `𝒟` -/

theorem exists_frac' (z : 𝒟) : ∃ u w : A, u ≠ 0 ∧ z = (ιA u)⁻¹ * ιA w := by
  induction z using OreLocalization.ind with
  | _ r s =>
    refine ⟨s, r, nonZeroDivisors.ne_zero s.2, ?_⟩
    have h1 : ((s : A) /ₒ (1 : A⁰)) * ((1 : A) /ₒ s) = 1 := OreLocalization.mul_inv s 1
    have h2 : ((1 : A) /ₒ s) = (ιA s)⁻¹ := (eq_inv_of_mul_eq_one_right h1)
    have h3 : (r /ₒ s : 𝒟) = ((1 : A) /ₒ s) * (r /ₒ (1 : A⁰)) := by
      rw [OreLocalization.one_div_mul, one_mul]
    rw [h3, h2]; rfl

theorem vD_one' (ρ σ : ℕ) : vD ρ σ (1 : 𝒟) = 0 := by
  rw [← map_one ιR, vD_ιR' ρ σ Found.Rt_one_ne_zero, Found.vR_one]

theorem vD_inv_mul (ρ σ : ℕ) {x y : 𝒟} (hx : x ≠ 0) (hy : y ≠ 0) :
    vD ρ σ (x⁻¹ * y) = vD ρ σ y - vD ρ σ x := by
  have h := vD_mul' ρ σ (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx, vD_one'] at h
  rw [vD_mul' ρ σ (inv_ne_zero hx) hy]
  linarith

theorem vD_ιA (ρ σ : ℕ) {a : A} (ha : a ≠ 0) : vD ρ σ (ιA a) = vR ρ σ (Found.jA a) := by
  rw [← Found.ιR_jA, vD_ιR' ρ σ (Found.jA_ne_zero ha)]

/-- **F1** (Lemma `lem:fourier`): `𝓕` exchanges `v_{ρ,σ}` and `v_{σ,ρ}` on `𝒟 \ {0}`.
(At `z = 0` the convention `vD _ _ 0 = -vR(M₀)` for a chosen `M₀` makes the statement
meaningless, hence the hypothesis `z ≠ 0`.) -/
theorem vD_fourierX (ρ σ : ℕ) {z : 𝒟} (hz : z ≠ 0) :
    vD σ ρ (extAut fourierX z) = vD ρ σ z := by
  obtain ⟨u, w, hu, rfl⟩ := exists_frac' z
  have hw : w ≠ 0 := by
    rintro rfl; rw [map_zero, mul_zero] at hz; exact hz rfl
  have hFu : fourierX u ≠ 0 := (map_ne_zero_iff _ fourierX.injective).2 hu
  have hFw : fourierX w ≠ 0 := (map_ne_zero_iff _ fourierX.injective).2 hw
  rw [map_mul, map_inv₀, extAut_ιA, extAut_ιA,
    vD_inv_mul σ ρ (Found.ιA_ne_zero hFu) (Found.ιA_ne_zero hFw),
    vD_inv_mul ρ σ (Found.ιA_ne_zero hu) (Found.ιA_ne_zero hw),
    vD_ιA σ ρ hFu, vD_ιA σ ρ hFw, vD_ιA ρ σ hu, vD_ιA ρ σ hw, vR_fourierX ρ σ hu,
    vR_fourierX ρ σ hw]

end DC1.HalfInt
