import DC1.GGV.Inst
import DC1.Reduction.Ore
import DC1.Reduction.Normalise

/-!
# The degenerate case (`C:lem:degen`), B-4 and non-degeneracy (GGV 6.2(2))

* `lead_poly`: for a realised element, the leading coefficient (in `∂`) of `L ∈ End(I)` is a
  polynomial (K3 at `(0,1)`).
* `degen_ord`: `ord P ≥ 1` for a realised element. Proof: if `P = p ∈ ℂ(t)`, the coefficient of
  `∂^{m−1}` of `[P,Q]` forces `m = 1`, `p = αt+β`, `Q = c∂ + q₀` with `c ∈ ℂ^×`; then every
  `L ∈ End(I)` lies in `B` (induction on the order, subtracting `(ℓ_m/c^m) Q^m`), so
  `B = End(I)`: contradiction. (This replaces the paper's `W = hℂ[t]`, `D(W) = hAh⁻¹` argument.)
-/

noncomputable section

namespace DC1.GGV

open Polynomial DC1.Found AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity

attribute [local instance 10000] DC1.Found.ringD

/-- `u f^n ∈ ℂ[t]` for all `n` forces `f ∈ ℂ[t]`. -/
theorem mem_range_of_pow {u : ℂ[X]} (hu : u ≠ 0) {f : Kt}
    (h : ∀ n : ℕ, algebraMap ℂ[X] Kt u * f ^ n ∈ Set.range (algebraMap ℂ[X] Kt)) :
    f ∈ Set.range (algebraMap ℂ[X] Kt) := by
  obtain ⟨F, hF⟩ : ∃ F, toRat f = F := ⟨_, rfl⟩
  have hden : ∀ n : ℕ, F.denom ^ n ∣ u := by
    intro n
    obtain ⟨r, hr⟩ := h n
    have e := congrArg toRat hr
    rw [toRat_algebraMap, map_mul, map_pow, toRat_algebraMap, hF, ← RatFunc.num_div_denom F,
      div_pow, ← map_pow, ← map_pow, mul_div_assoc', eq_div_iff (by
        rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))]
        exact pow_ne_zero _ (RatFunc.denom_ne_zero F)), ← map_mul, ← map_mul] at e
    have e' := IsFractionRing.injective ℂ[X] (RatFunc ℂ) e
    have hc : IsCoprime (F.denom ^ n) (F.num ^ n) :=
      (RatFunc.isCoprime_num_denom F).symm.pow
    exact hc.dvd_of_dvd_mul_right ⟨r, by rw [← e']; ring⟩
  have hd : F.denom.natDegree = 0 := by
    by_contra hne
    have := natDegree_le_of_dvd (hden (u.natDegree + 1)) hu
    rw [natDegree_pow] at this
    have : (u.natDegree + 1) * 1 ≤ (u.natDegree + 1) * F.denom.natDegree :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have h1 : F.denom = 1 := by
    exact eq_one_of_monic_natDegree_zero (RatFunc.monic_denom F) hd
  refine ⟨F.num, toRat.injective ?_⟩
  rw [toRat_algebraMap, hF]
  conv_rhs => rw [← RatFunc.num_div_denom F, h1, map_one, div_one]

theorem lead_one' : lead (1 : Rt) = 1 := by
  rw [← map_one ncR, lead_ncR one_ne_zero]

theorem lead_pow' {L : Rt} (hL : L ≠ 0) (n : ℕ) : lead (L ^ n) = lead L ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, lead_one']
  | succ n ih => rw [pow_succ, pow_succ, lead_mul (Rt_pow_ne_zero hL n) hL, ih]

theorem ordR_pow' {L : Rt} (hL : L ≠ 0) (n : ℕ) : ordR (L ^ n) = n * ordR L := by
  induction n with
  | zero => rw [pow_zero, zero_mul, ← map_one ncR, ordR_ncR]
  | succ n ih => rw [pow_succ, ordR_mul (Rt_pow_ne_zero hL n) hL, ih]; ring

/-- K3 at `(0,1)`: leading coefficients of elements of `End(I)` are polynomials. -/
theorem lead_poly {x : CElt} (hx : x.Realised) {L : Rt} (hL : ιR L ∈ EndI x.I) (hL0 : L ≠ 0) :
    lead L ∈ Set.range (algebraMap ℂ[X] Kt) := by
  obtain ⟨q, hq, hbd⟩ := exists_bd_I hx
  obtain ⟨-, p, hp, hpI⟩ := hx
  set P := ncR (algebraMap ℂ[X] Kt p)
  set Qn := ncR (algebraMap ℂ[X] Kt q)
  have hp' : algebraMap ℂ[X] Kt p ≠ 0 := algebraMap_ne_zero hp
  have hq' : algebraMap ℂ[X] Kt q ≠ 0 := algebraMap_ne_zero hq
  have hP0 : P ≠ 0 := fun h => hp' (ncR_injective (by rw [map_zero]; exact h))
  have hQ0 : Qn ≠ 0 := fun h => hq' (ncR_injective (by rw [map_zero]; exact h))
  have hmem : ∀ n : ℕ, ιR (L ^ n * P) ∈ x.I := by
    intro n
    induction n with
    | zero => rwa [pow_zero, one_mul]
    | succ n ih => rw [pow_succ', mul_assoc, map_mul]; exact hL _ ih
  refine mem_range_of_pow (u := q * p) (mul_ne_zero hq hp) fun n => ?_
  obtain ⟨Z, hZ, hb⟩ := hbd _ (hmem n)
  rw [ιR_injective hZ] at hb
  have hne : Qn * (L ^ n * P) ≠ 0 := Rt_mul_ne_zero hQ0 (Rt_mul_ne_zero (Rt_pow_ne_zero hL0 n) hP0)
  have e : lead (Qn * (L ^ n * P)) = algebraMap ℂ[X] Kt (q * p) * lead L ^ n := by
    rw [lead_mul hQ0 (Rt_mul_ne_zero (Rt_pow_ne_zero hL0 n) hP0), lead_mul (Rt_pow_ne_zero hL0 n) hP0,
      lead_pow' hL0, lead_ncR hq', lead_ncR hp', map_mul]; ring
  rw [← e, lead, Polynomial.leadingCoeff, coeffs_ncR_mul, coeff_C_mul]
  exact mem_Mq_iff (hb _)

theorem eq_ncR_of_ord_zero {L : Rt} (h : ordR L = 0) : L = ncR (lead L) := by
  have e : coeffs L = Polynomial.C (lead L) := by
    rw [lead, Polynomial.leadingCoeff, show (coeffs L).natDegree = 0 from h]
    exact eq_C_of_natDegree_eq_zero h
  conv_lhs => rw [← normalForm_coeffs L, e, ← coeffs_ncR, normalForm_coeffs]

/-- Order drops when leading terms cancel. -/
theorem ord_sub_lt {L M : Rt} {m : ℕ} (hL : ordR L = m) (hM : ordR M = m) (h : lead L = lead M) :
    L - M = 0 ∨ ordR (L - M) < m := by
  by_cases h0 : L - M = 0
  · exact Or.inl h0
  right
  have hL' : (coeffs L).natDegree = m := hL
  have hM' : (coeffs M).natDegree = m := hM
  have hdeg : (coeffs (L - M)).degree < m := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro n hn
    rw [coeffs_sub, Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rw [lead, Polynomial.leadingCoeff, hL'] at h
      rw [lead, Polynomial.leadingCoeff, hM'] at h
      rw [h, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hL']; exact hlt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hM']; exact hlt), sub_zero]
  have hc : coeffs (L - M) ≠ 0 := coeffs_ne_zero' h0
  exact (Polynomial.natDegree_lt_iff_degree_lt hc).mpr hdeg

theorem ιA_poly_mem (S : Subalgebra ℂ 𝒟) (hτ : ιA tA ∈ S) (g : ℂ[X]) : ιA (aeval tA g) ∈ S := by
  induction g using Polynomial.induction_on with
  | C a => rw [aeval_C, ← algebraMap_D_eq]; exact S.algebraMap_mem a
  | add p q hp hq => rw [map_add, map_add]; exact S.add_mem hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, map_mul]; exact S.mul_mem h hτ

/-- **Lemma `C:lem:degen`**, order part: `ord P ≥ 1` for a realised element. -/
theorem degen_ord {x : CElt} (hx : x.Realised) {Pt Qt : Rt} (hP : ιR Pt = x.P) (hQ : ιR Qt = x.Q) :
    1 ≤ ordR Pt := by
  by_contra hlt
  have h0 : ordR Pt = 0 := by omega
  have hPt0 : Pt ≠ 0 := by rintro rfl; rw [map_zero] at hP; exact x.P_ne_zero hP.symm
  have hQt0 : Qt ≠ 0 := by rintro rfl; rw [map_zero] at hQ; exact x.Q_ne_zero hQ.symm
  have hcomm : Pt * Qt - Qt * Pt = 1 := by
    apply ιR_injective; rw [map_sub, map_mul, map_mul, hP, hQ, x.comm, map_one]
  obtain ⟨p0, hp0⟩ := lead_poly hx (hP ▸ x.P_mem) hPt0
  have hPe := eq_ncR_of_ord_zero h0
  -- m = 0 is impossible
  have hm1 : 1 ≤ ordR Qt := by
    by_contra h'
    have hQe := eq_ncR_of_ord_zero (show ordR Qt = 0 by omega)
    rw [hPe, hQe, ← map_mul, ← map_mul, mul_comm, sub_self] at hcomm
    exact Rt_one_ne_zero hcomm.symm
  have htop := coeff_commutator_top Pt Qt hPt0 hQt0 (by omega)
  rw [hcomm, h0, zero_add, coeffs_one', Polynomial.coeff_C, Nat.cast_zero, zero_mul, zero_mul,
    zero_sub, oreD_apply, ← hp0, dKt_algMap] at htop
  have hlq : lead Qt ≠ 0 := lead_ne_zero hQt0
  by_cases hm2 : ordR Qt = 1
  · -- `−q₁ p' = 1`
    rw [hm2, if_pos rfl, Nat.cast_one, one_mul] at htop
    obtain ⟨g1, hg1⟩ := lead_poly hx (hQ ▸ x.Q_mem) hQt0
    rw [← hg1, ← map_mul] at htop
    have hu : g1 * derivative p0 = -1 := by
      apply IsFractionRing.injective ℂ[X] Kt; rw [map_neg, map_one, htop]; ring
    have hunit : IsUnit g1 := IsUnit.of_mul_eq_one (-derivative p0) (by rw [mul_neg, hu, neg_neg])
    obtain ⟨c1, hc1, hg1c⟩ := Polynomial.isUnit_iff.mp hunit
    have hc10 : c1 ≠ 0 := hc1.ne_zero
    -- `p₀ = β + α t`
    have hder : derivative p0 = Polynomial.C (-c1⁻¹) := by
      rw [← hg1c] at hu
      have : Polynomial.C c1⁻¹ * (Polynomial.C c1 * derivative p0) = Polynomial.C c1⁻¹ * (-1) := by
        rw [hu]
      rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc10, Polynomial.C_1, one_mul] at this
      rw [this, Polynomial.C_neg, mul_neg, mul_one]
    set α := -c1⁻¹
    have hα : α ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hc10)
    have hp0e : p0 = Polynomial.C (p0.coeff 0) + Polynomial.C α * X := by
      ext n
      rcases n with _ | _ | n
      · simp
      · have := congrArg (fun g => g.coeff 0) hder
        simp only [coeff_derivative, Polynomial.coeff_C_zero] at this
        simpa using this
      · have := congrArg (fun g => g.coeff (n + 1)) hder
        simp only [coeff_derivative, Polynomial.coeff_C] at this
        simp only [if_neg (Nat.succ_ne_zero n)] at this
        have h2 : p0.coeff (n + 2) = 0 := by
          rcases mul_eq_zero.mp this with h | h
          · exact h
          · exfalso; norm_cast at h
        simp [h2, Polynomial.coeff_X, Polynomial.coeff_C]
    set B := Bsub x.P x.Q
    have hPB : x.P ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
    have hQB : x.Q ∈ B := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
    have hPτ : x.P = algebraMap ℂ 𝒟 (p0.coeff 0) + algebraMap ℂ 𝒟 α * ιA tA := by
      rw [← hP, hPe, ← hp0, ιR_ncR_poly]
      conv_lhs => rw [hp0e]
      rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, map_add, map_mul, ← algebraMap_D_eq,
        ← algebraMap_D_eq]
    have hτ : ιA tA ∈ B := by
      have e : ιA tA = algebraMap ℂ 𝒟 α⁻¹ * (x.P - algebraMap ℂ 𝒟 (p0.coeff 0)) := by
        rw [hPτ, add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hα, map_one, one_mul]
      rw [e]
      exact B.mul_mem (B.algebraMap_mem _) (B.sub_mem hPB (B.algebraMap_mem _))
    have hpolyB : ∀ g : ℂ[X], ιR (ncR (algebraMap ℂ[X] Kt g)) ∈ B := fun g => by
      rw [ιR_ncR_poly]; exact ιA_poly_mem B hτ g
    -- every element of `End(I)` lies in `B`
    have hlQ : lead Qt = algebraMap ℂ[X] Kt (Polynomial.C c1) := by rw [hg1c, hg1]
    have key : ∀ n : ℕ, ∀ L : Rt, ordR L = n → ιR L ∈ EndI x.I → ιR L ∈ B := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro L hLn hLE
      by_cases hL0 : L = 0
      · rw [hL0, map_zero]; exact B.zero_mem
      obtain ⟨g, hg⟩ := lead_poly hx hLE hL0
      set M := ncR (algebraMap ℂ[X] Kt (Polynomial.C (c1 ^ n)⁻¹ * g)) * Qt ^ n
      have hMB : ιR M ∈ B := by
        rw [map_mul, map_pow, hQ]; exact B.mul_mem (hpolyB _) (B.pow_mem hQB n)
      have hgg : algebraMap ℂ[X] Kt (Polynomial.C (c1 ^ n)⁻¹ * g) ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective ℂ[X] Kt)]
        refine mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hc10))) ?_
        rintro rfl; rw [map_zero] at hg; exact lead_ne_zero hL0 hg.symm
      have hncR : ncR (algebraMap ℂ[X] Kt (Polynomial.C (c1 ^ n)⁻¹ * g)) ≠ 0 := fun h =>
        hgg (ncR_injective (by rw [h, map_zero]))
      have hMo : ordR M = n := by
        rw [ordR_mul hncR (Rt_pow_ne_zero hQt0 n), ordR_ncR, ordR_pow' hQt0, hm2, mul_one, zero_add]
      have hMl : lead M = lead L := by
        rw [lead_mul hncR (Rt_pow_ne_zero hQt0 n), lead_ncR hgg, lead_pow' hQt0, hlQ, ← map_pow,
          ← map_mul, ← hg, mul_comm, ← mul_assoc, ← Polynomial.C_pow, ← Polynomial.C_mul,
          mul_inv_cancel₀ (pow_ne_zero _ hc10), Polynomial.C_1, one_mul]
      have hdiff : ιR (L - M) ∈ B := by
        rcases ord_sub_lt hLn hMo hMl.symm with h | h
        · rw [h, map_zero]; exact B.zero_mem
        · refine ih _ h _ rfl ?_
          rw [map_sub, sub_eq_add_neg]
          exact endI_add hLE (neg_mem_endI (bsub_endI x hMB))
      have : ιR L = ιR (L - M) + ιR M := by rw [map_sub, sub_add_cancel]
      rw [this]; exact B.add_mem hdiff hMB
    apply x.ne
    apply Set.Subset.antisymm (fun z hz => bsub_endI x hz)
    intro z hz
    obtain ⟨L, rfl⟩ := endI_mem_range hx hz
    exact key _ L rfl hz
  · rw [if_neg (by omega)] at htop
    have hd : dKt (algebraMap ℂ[X] Kt p0) = 0 := by
      have hm0 : (ordR Qt : Kt) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [dKt_algMap]
      have := htop.symm
      rw [neg_eq_zero] at this
      rcases mul_eq_zero.mp this with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact absurd h2 hm0
        · exact absurd h2 hlq
      · exact h1
    obtain ⟨c, hc⟩ := dKt_eq_zero hd
    have hPc : x.P = algebraMap ℂ 𝒟 c := by
      rw [← hP, hPe, ← hp0, hc, algebraMap_C_eq, ιR_ncR_poly, aeval_C, algebraMap_D_eq]
    have := x.comm
    rw [hPc, Algebra.commutes, sub_self] at this
    exact zero_ne_one this

/-! ## Realisation helper and `C:lem:degen` on `𝒟` -/

theorem realise (x : CElt) : ∃ (κ : 𝒟ˣ) (Pt Qt : Rt), (x.form AlgEquiv.refl κ).Realised ∧
    ιR Pt = (x.form AlgEquiv.refl κ).P ∧ ιR Qt = (x.form AlgEquiv.refl κ).Q ∧
    (x.form AlgEquiv.refl κ).P = (κ : 𝒟) * x.P * (κ⁻¹ : 𝒟ˣ) ∧
    (x.form AlgEquiv.refl κ).Q = (κ : 𝒟) * x.Q * (κ⁻¹ : 𝒟ˣ) := by
  obtain ⟨κ, hκ⟩ := exists_realised x
  obtain ⟨Pt, hPt⟩ := endI_mem_range hκ (x.form AlgEquiv.refl κ).P_mem
  obtain ⟨Qt, hQt⟩ := endI_mem_range hκ (x.form AlgEquiv.refl κ).Q_mem
  refine ⟨κ, Pt, Qt, hκ, hPt, hQt, ?_, ?_⟩ <;> simp [extAut_refl]

theorem degen01 (x : CElt) : 1 ≤ vD 0 1 x.P := by
  obtain ⟨κ, Pt, Qt, hy, hP, hQ, eP, -⟩ := realise x
  have hPt0 : Pt ≠ 0 := by
    rintro rfl; rw [map_zero] at hP; exact (x.form AlgEquiv.refl κ).P_ne_zero hP.symm
  have h := degen_ord hy hP hQ
  rw [← vD_conj 0 1 κ x.P_ne_zero, ← eP, ← hP, vD_ιR 0 1 hPt0, vR01 hPt0]
  exact_mod_cast h

theorem degen10 (x : CElt) : 1 ≤ vD 1 0 x.P := by
  have h := degen01 (x.form HalfInt.fourierX 1)
  simp only [CElt.form_P, Units.val_one, one_mul, inv_one, mul_one] at h
  rwa [HalfInt.vD_fourierX 1 0 x.P_ne_zero] at h

theorem degen01Q (x : CElt) : 1 ≤ vD 0 1 x.Q := degen01 x.swap
theorem degen10Q (x : CElt) : 1 ≤ vD 1 0 x.Q := degen10 x.swap

/-! ## B-4 and non-degeneracy -/

theorem bsub_shift (P Q : 𝒟) (μ : ℂ) : Bsub P (Q - algebraMap ℂ 𝒟 μ * P) = Bsub P Q := by
  have hP1 : P ∈ Bsub P Q := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hQ1 : Q ∈ Bsub P Q := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have hP2 : P ∈ Bsub P (Q - algebraMap ℂ 𝒟 μ * P) := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hQ2 : Q - algebraMap ℂ 𝒟 μ * P ∈ Bsub P (Q - algebraMap ℂ 𝒟 μ * P) :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  apply le_antisymm
  · rw [Bsub, Algebra.adjoin_le_iff]
    intro z hz
    rcases hz with h | h
    · rw [h]; exact hP1
    · rw [Set.mem_singleton_iff] at h; rw [h]
      exact Subalgebra.sub_mem _ hQ1 (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hP1)
  · rw [Bsub, Algebra.adjoin_le_iff]
    intro z hz
    rcases hz with h | h
    · rw [h]; exact hP2
    · rw [Set.mem_singleton_iff] at h; rw [h]
      have := Subalgebra.add_mem _ hQ2 (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ μ) hP2)
      rwa [sub_add_cancel] at this

/-- The element with generators `(P, Q − μP)`. -/
def shiftQ (x : CElt) (μ : ℂ) : CElt where
  I := x.I
  P := x.P
  Q := x.Q - algebraMap ℂ 𝒟 μ * x.P
  frac := x.frac
  comm := by
    have := x.comm
    have e : x.P * (algebraMap ℂ 𝒟 μ * x.P) = algebraMap ℂ 𝒟 μ * x.P * x.P := by
      rw [← mul_assoc, ← Algebra.commutes μ x.P]
    rw [mul_sub, sub_mul, e, sub_sub_sub_cancel_right]
    exact this
  P_mem := x.P_mem
  Q_mem := by
    rw [sub_eq_add_neg]
    exact endI_add x.Q_mem (neg_mem_endI (endI_mul (endI_algebraMap μ) x.P_mem))
  ne := by rw [bsub_shift]; exact x.ne

theorem ιR_ncR_C (μ : ℂ) : ιR (ncR (algebraMap ℂ Kt μ)) = algebraMap ℂ 𝒟 μ := by
  rw [algebraMap_C_eq, ιR_ncR_poly, aeval_C, algebraMap_D_eq]

/-- **Lemma B-4** (`C:lem:B4`). -/
theorem B4 {x : CElt} (hx : x.Realised) {Pt Qt : Rt} (hP : ιR Pt = x.P) (hQ : ιR Qt = x.Q)
    (h1 : ordR Pt = 1) (h2 : ordR Qt = 1) : False := by
  have hPt0 : Pt ≠ 0 := by rintro rfl; rw [map_zero] at hP; exact x.P_ne_zero hP.symm
  have hQt0 : Qt ≠ 0 := by rintro rfl; rw [map_zero] at hQ; exact x.Q_ne_zero hQ.symm
  have hcomm : Pt * Qt - Qt * Pt = 1 := by
    apply ιR_injective; rw [map_sub, map_mul, map_mul, hP, hQ, x.comm, map_one]
  have htop := coeff_commutator_top Pt Qt hPt0 hQt0 (by omega)
  rw [hcomm, h1, h2, coeffs_one', Polynomial.coeff_C, if_neg (by norm_num), Nat.cast_one,
    one_mul, one_mul, oreD_apply, oreD_apply] at htop
  have hp := lead_ne_zero hPt0
  have hd : dKt (lead Qt / lead Pt) = 0 := by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [show lead Pt * dKt (lead Qt) - lead Qt * dKt (lead Pt) = 0 from htop.symm, mul_zero]
  obtain ⟨μ, hμ⟩ := dKt_eq_zero hd
  have hq : lead Qt = algebraMap ℂ Kt μ * lead Pt := by rw [← hμ, div_mul_cancel₀ _ hp]
  have hμ0 : algebraMap ℂ Kt μ ≠ 0 := by
    intro h; rw [h, zero_mul] at hq; exact lead_ne_zero hQt0 hq
  have hn : ncR (algebraMap ℂ Kt μ) ≠ 0 := fun h => hμ0 (ncR_injective (by rw [h, map_zero]))
  set M := ncR (algebraMap ℂ Kt μ) * Pt
  have hMo : ordR M = 1 := by rw [ordR_mul hn hPt0, ordR_ncR, h1]
  have hMl : lead M = lead Qt := by rw [lead_mul hn hPt0, lead_ncR hμ0, hq]
  have hιM : ιR (Qt - M) = (shiftQ x μ).Q := by
    rw [map_sub, map_mul, ιR_ncR_C, hQ, hP]; rfl
  have hdeg := degen01Q (shiftQ x μ)
  rcases ord_sub_lt h2 hMo hMl.symm with h0 | hlt
  · exact (shiftQ x μ).Q_ne_zero (by rw [← hιM, h0, map_zero])
  · have hne : Qt - M ≠ 0 := by
      intro h0; exact (shiftQ x μ).Q_ne_zero (by rw [← hιM, h0, map_zero])
    rw [← hιM, vD_ιR 0 1 hne, vR01 hne] at hdeg
    omega

theorem intDeg_lead_nonneg {x : CElt} (hx : x.Realised) {L : Rt} (hL : ιR L ∈ EndI x.I)
    (hL0 : L ≠ 0) : 0 ≤ intDeg (lead L) := by
  obtain ⟨g, hg⟩ := lead_poly hx hL hL0
  rw [← hg, intDeg, toRat_algebraMap, RatFunc.intDegree_polynomial]; omega

theorem vR_ge_ord {x : CElt} (hx : x.Realised) {L : Rt} (hL : ιR L ∈ EndI x.I) (hL0 : L ≠ 0)
    (ρ σ : ℕ) : (σ : ℤ) * ordR L ≤ vR ρ σ L := by
  have hmem : ordR L ∈ (coeffs L).support :=
    Polynomial.natDegree_mem_support_of_nonzero (coeffs_ne_zero' hL0)
  have h := le_vR' (ρ := ρ) (σ := σ) hmem
  have h0 := intDeg_lead_nonneg hx hL hL0
  rw [lead, Polynomial.leadingCoeff] at h0
  have : (0 : ℤ) ≤ ρ * intDeg ((coeffs L).coeff (ordR L)) := by positivity
  linarith

theorem vR_ge_10 {L : Rt} (hL0 : L ≠ 0) (ρ σ : ℕ) : (ρ : ℤ) * vR 1 0 L ≤ vR ρ σ L := by
  obtain ⟨n, hn, hv, -⟩ := exists_top (ρ := 1) (σ := 0) hL0
  have h := le_vR' (ρ := ρ) (σ := σ) hn
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero] at hv
  rw [← hv]
  have : (0 : ℤ) ≤ σ * n := by positivity
  linarith

/-- **GGV Lemma 6.2(2)** in `𝒞` (`ρ, σ ≥ 1`). -/
theorem nondeg {x : CElt} (hx : x.Realised) {Pt Qt : Rt} (hP : ιR Pt = x.P) (hQ : ιR Qt = x.Q)
    {ρ σ : ℕ} (hρ : 1 ≤ ρ) (hσ : 1 ≤ σ) : vR ρ σ Pt + vR ρ σ Qt ≠ ρ + σ := by
  have hPt0 : Pt ≠ 0 := by rintro rfl; rw [map_zero] at hP; exact x.P_ne_zero hP.symm
  have hQt0 : Qt ≠ 0 := by rintro rfl; rw [map_zero] at hQ; exact x.Q_ne_zero hQ.symm
  have oP : 1 ≤ ordR Pt := degen_ord hx hP hQ
  have oQ : 1 ≤ ordR Qt := by
    have := degen01Q x; rw [← hQ, vD_ιR 0 1 hQt0, vR01 hQt0] at this; exact_mod_cast this
  have tP' : 1 ≤ vR 1 0 Pt := by have := degen10 x; rwa [← hP, vD_ιR 1 0 hPt0] at this
  have tQ' : 1 ≤ vR 1 0 Qt := by have := degen10Q x; rwa [← hQ, vD_ιR 1 0 hQt0] at this
  have a1 := vR_ge_ord hx (hP ▸ x.P_mem) hPt0 ρ σ
  have a2 := vR_ge_ord hx (hQ ▸ x.Q_mem) hQt0 ρ σ
  have b1 := vR_ge_10 hPt0 ρ σ
  have b2 := vR_ge_10 hQt0 ρ σ
  intro hsum
  have hoP : (1 : ℤ) ≤ ordR Pt := by exact_mod_cast oP
  have hoQ : (1 : ℤ) ≤ ordR Qt := by exact_mod_cast oQ
  rcases lt_trichotomy ρ σ with hlt | heq | hgt
  · have : (σ : ℤ) ≤ σ * ordR Pt := by nlinarith
    have : (σ : ℤ) ≤ σ * ordR Qt := by nlinarith
    have : (ρ : ℤ) < σ := by exact_mod_cast hlt
    linarith
  · subst heq
    have e1 : (ρ : ℤ) * ordR Pt ≤ ρ := by nlinarith
    have e2 : (ρ : ℤ) * ordR Qt ≤ ρ := by nlinarith
    have hρ' : (0 : ℤ) < ρ := by exact_mod_cast hρ
    have f1 : ordR Pt = 1 := by
      have : (ordR Pt : ℤ) ≤ 1 := by nlinarith
      omega
    have f2 : ordR Qt = 1 := by
      have : (ordR Qt : ℤ) ≤ 1 := by nlinarith
      omega
    exact B4 hx hP hQ f1 f2
  · have : (ρ : ℤ) ≤ ρ * vR 1 0 Pt := by nlinarith
    have : (ρ : ℤ) ≤ ρ * vR 1 0 Qt := by nlinarith
    have : (σ : ℤ) < ρ := by exact_mod_cast hgt
    linarith

end DC1.GGV
