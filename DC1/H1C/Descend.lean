import DC1.H1C.Index
import DC1.GGV.Degen

/-!
# Rotation-invariant operators are pull-backs along `z = (x - c)^{-e}`

The paragraph before Theorem `C:thm:onerootdesc` (l. 3740): "The `R`-invariant elements of
`ℂ(x)[∂_x]` are `ℂ(x^e)[θ_x]`, the image of the pull-back". Proof here: an invariant `L` gives
`ιR L ∈ K₀` (average over the rotation group, `𝒟 = ⊕ K₀ u^j`), so `z^*M · L = z^*L'` for some
`M ≠ 0`, `L'`; left division by `z^*M` (descending induction on the order) gives `L ∈ z^*(ℂ(z)[∂])`.
-/

noncomputable section

namespace DC1.H1C

open DC1 AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open DC1.H1B DC1.Found
open scoped nonZeroDivisors

attribute [local instance 10000] Found.ringD

local notation "ι" => algebraMap ℂ[X] Kt

/-! ## Order and leading coefficient of a pull-back -/

section Pull

variable {z : Kt} (hz : dKt z ≠ 0)

theorem zPull_ord_lead {L : Rt} (hL : L ≠ 0) :
    ordR (zPull z hz L) = ordR L ∧
      lead (zPull z hz L) = compK z hz (lead L) * (dKt z)⁻¹ ^ ordR L := by
  set n := ordR L
  set u := (dKt z)⁻¹
  have hu : u ≠ 0 := inv_ne_zero hz
  set term : ℕ → Rt := fun j => ncR (compK z hz ((coeffs L).coeff j)) * (ncR u * dR) ^ j
  have hsum : zPull z hz L = ∑ j ∈ (coeffs L).support, term j := by
    conv_lhs => rw [Rt_sum L]
    rw [map_sum]
    simp only [map_mul, map_pow, zPull_ncR, zPull_dR, term]
    rfl
  have hdeg : ∀ j, (coeffs (term j)).natDegree ≤ j ∧
      (coeffs (term j)).coeff j = compK z hz ((coeffs L).coeff j) * u ^ j := by
    intro j
    by_cases hf : (coeffs L).coeff j = 0
    · simp only [term, hf, map_zero, zero_mul, coeffs_zero', natDegree_zero, coeff_zero]
      exact ⟨Nat.zero_le _, trivial⟩
    have hf' : compK z hz ((coeffs L).coeff j) ≠ 0 := (_root_.map_ne_zero _).2 hf
    have hf'' : ncR (compK z hz ((coeffs L).coeff j)) ≠ 0 :=
      fun e => hf' (ncR_injective (by rw [e, map_zero]))
    obtain ⟨h1, h2, h3⟩ := pow_W hu j
    have ho := ordR_mul hf'' h1
    rw [ordR_ncR, h2, zero_add] at ho
    have hl := lead_mul hf'' h1
    rw [lead_ncR hf', h3] at hl
    refine ⟨le_of_eq ho, ?_⟩
    rw [← hl, lead, Polynomial.leadingCoeff]
    congr 1
    exact ho.symm
  have hn : n ∈ (coeffs L).support :=
    Polynomial.natDegree_mem_support_of_nonzero (coeffs_ne_zero hL)
  have hcoeff : ∀ k, n ≤ k → (coeffs (zPull z hz L)).coeff k =
      if k = n then compK z hz (lead L) * u ^ n else 0 := by
    intro k hk
    rw [hsum, coeffs_sum, Polynomial.finsetSum_coeff]
    split_ifs with hkn
    · subst hkn
      rw [Finset.sum_eq_single n]
      · rw [(hdeg n).2]; rfl
      · intro j hj hjn
        have hjle : j ≤ n := Polynomial.le_natDegree_of_mem_supp j hj
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg j).1
          (lt_of_le_of_ne hjle hjn))
      · intro h; exact absurd hn h
    · refine Finset.sum_eq_zero fun j hj => ?_
      have hjle : j ≤ n := Polynomial.le_natDegree_of_mem_supp j hj
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg j).1
        (lt_of_le_of_lt hjle (lt_of_le_of_ne hk (Ne.symm hkn))))
  have hlead0 : compK z hz (lead L) * u ^ n ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).2 (lead_ne_zero hL)) (pow_ne_zero _ hu)
  have hnat : (coeffs (zPull z hz L)).natDegree = n := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      have hk' : n < k := by exact_mod_cast hk
      rw [hcoeff k hk'.le, if_neg hk'.ne']
    · rw [hcoeff n le_rfl, if_pos rfl]; exact hlead0
  refine ⟨hnat, ?_⟩
  rw [lead, Polynomial.leadingCoeff, hnat, hcoeff n le_rfl, if_pos rfl]

theorem zPull_ne_zero {L : Rt} (hL : L ≠ 0) : zPull z hz L ≠ 0 := fun h =>
  hL (zPull_injective hz (by rw [h, map_zero]))

theorem dR_pow (n : ℕ) : dR ^ n ≠ 0 ∧ ordR (dR ^ n) = n ∧ lead (dR ^ n) = 1 := by
  induction n with
  | zero =>
    refine ⟨one_ne_zero, ?_, ?_⟩
    · rw [pow_zero, ← map_one ncR, ordR_ncR]
    · rw [pow_zero, ← map_one ncR, lead_ncR one_ne_zero]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨by rw [pow_succ]; exact mulR_ne_zero h1 dR_ne_zero, ?_, ?_⟩
    · rw [pow_succ, ordR_mul h1 dR_ne_zero, h2, ordR_dR]
    · rw [pow_succ, lead_mul h1 dR_ne_zero, h3, lead_dR, mul_one]

/-- Left division by a pull-back. -/
theorem mem_range_of_mul {M : Rt} (hM : M ≠ 0) :
    ∀ (n : ℕ) (L L' : Rt), ordR L = n → zPull z hz M * L = zPull z hz L' →
      ∃ Q, L = zPull z hz Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L L' hLn h
  by_cases hL : L = 0
  · exact ⟨0, by rw [hL, map_zero]⟩
  have hPM := zPull_ne_zero hz hM
  have hL' : L' ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h
    exact mulR_ne_zero hPM hL h
  obtain ⟨oM, lM⟩ := zPull_ord_lead hz hM
  obtain ⟨oL', lL'⟩ := zPull_ord_lead hz hL'
  have hord := ordR_mul hPM hL
  have hlead := lead_mul hPM hL
  rw [h, oL', oM] at hord
  rw [h, lL', lM] at hlead
  set u := (dKt z)⁻¹
  have hu : u ≠ 0 := inv_ne_zero hz
  set c := lead L' / lead M
  have hm : compK z hz (lead M) ≠ 0 := (_root_.map_ne_zero _).2 (lead_ne_zero hM)
  have hc : lead L = compK z hz c * u ^ n := by
    have hum : u ^ ordR M ≠ 0 := pow_ne_zero _ hu
    have h1 : compK z hz (lead M) * lead L = compK z hz (lead L') * u ^ n :=
      mul_left_cancel₀ hum (by rw [← hLn, hord, pow_add] at *; linear_combination -hlead)
    rw [map_div₀]
    field_simp
    linear_combination h1
  set Q1 := ncR c * dR ^ n
  have hc0 : c ≠ 0 := div_ne_zero (lead_ne_zero hL') (lead_ne_zero hM)
  have hncR : ncR c ≠ 0 := fun e => hc0 (ncR_injective (by rw [e, map_zero]))
  obtain ⟨hdn, odn, ldn⟩ := dR_pow n
  have hQ1 : Q1 ≠ 0 := mulR_ne_zero hncR hdn
  have oQ1 : ordR Q1 = n := by rw [ordR_mul hncR hdn, ordR_ncR, zero_add, odn]
  have lQ1 : lead Q1 = c := by rw [lead_mul hncR hdn, lead_ncR hc0, ldn, mul_one]
  obtain ⟨oP1, lP1⟩ := zPull_ord_lead hz hQ1
  rw [oQ1] at oP1
  rw [oQ1, lQ1] at lP1
  rcases GGV.ord_sub_lt hLn oP1 (by rw [lP1, hc]) with h0 | hlt
  · exact ⟨Q1, sub_eq_zero.1 h0⟩
  · obtain ⟨Q2, hQ2⟩ := ih _ hlt (L - zPull z hz Q1) (L' - M * Q1) rfl (by
      rw [mul_sub, h, map_sub, map_mul (zPull z hz) M Q1])
    exact ⟨Q1 + Q2, by rw [map_add, ← hQ2, add_sub_cancel]⟩

end Pull

/-! ## Invariants of the rotation in `𝒟` -/

variable (c : ℂ) {e : ℕ} (he : 0 < e) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ e)

theorem rotD_pow_sum (m : ℕ) (g : Fin e → K0 c he) :
    (rotD c he hζ)^[m] (∑ i, (g i : 𝒟) * uD c ^ (i : ℕ)) =
      ∑ i : Fin e, (ζ ^ ((i : ℕ) * m)) • ((g i : 𝒟) * uD c ^ (i : ℕ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_mul, map_pow, rotD_K0 c he hζ (g i).2, rotD_u, _root_.smul_pow, mul_smul_comm,
      smul_smul, ← pow_add]
    ring_nf

theorem mem_K0_of_rot {d : 𝒟} (hd : rotD c he hζ d = d) : d ∈ K0 c he := by
  have hmem : d ∈ Sspan c he := by rw [S_eq_top]; trivial
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun (K0 c he)).1 hmem
  have hg' : ∑ i, (g i : 𝒟) * uD c ^ (i : ℕ) = d := hg
  have hiter : ∀ m, (rotD c he hζ)^[m] d = d := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hd]
  have hsum : (e : ℂ) • d = ∑ m ∈ Finset.range e,
      ∑ i : Fin e, (ζ ^ ((i : ℕ) * m)) • ((g i : 𝒟) * uD c ^ (i : ℕ)) := by
    rw [← Finset.sum_congr rfl fun m _ => rotD_pow_sum c he hζ m g, hg']
    simp only [hiter, Finset.sum_const, Finset.card_range]
    rw [Nat.cast_smul_eq_nsmul]
  rw [Finset.sum_comm] at hsum
  simp only [← Finset.sum_smul] at hsum
  have h0 : 0 < e := he
  rw [Finset.sum_eq_single (⟨0, h0⟩ : Fin e)] at hsum
  · simp only [zero_mul, pow_zero, Finset.sum_const, Finset.card_range] at hsum
    rw [nsmul_eq_mul, mul_one, Nat.cast_smul_eq_nsmul] at hsum
    rw [← Nat.cast_smul_eq_nsmul ℂ, mul_one] at hsum
    have he0 : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
    have := congrArg (fun x : 𝒟 => (e : ℂ)⁻¹ • x) hsum
    simp only [smul_smul, inv_mul_cancel₀ he0, one_smul] at this
    rw [this]
    exact (g ⟨0, h0⟩).2
  · intro i _ hi
    have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    have hgeo := geom_zeta hζ i.2 h0
    simp only [Nat.sub_zero, pow_mul, hζ.pow_eq_one, one_pow, one_mul, if_neg hi0] at hgeo
    simp only [← pow_mul] at hgeo
    rw [show (∑ m ∈ Finset.range e, ζ ^ ((i : ℕ) * m)) = 0 from hgeo, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Descent of operators**: an operator invariant under the rotation `x - c ↦ ζ(x - c)` is a
pull-back along `z = (x - c)^{-e}`. -/
theorem descend (hζ : IsPrimitiveRoot ζ e) {L : Rt} (hζ0 : ζ ≠ 0) (hL : RotInvAt ζ c hζ0 L) :
    ∃ Lz : Rt, zPull (zK c e) (dKt_zK_ne_zero c he) Lz = L := by
  set hz := dKt_zK_ne_zero c he
  have hrot : rotC ζ c (zeta_ne_zero he hζ) L = L := rotC_eq_of_rotInv _ hL
  have hd : rotD c he hζ (ιR L) = ιR L := by rw [rotD_ιR, hrot]
  obtain ⟨d, _, hd'⟩ := Subfield.mem_map.1 (mem_K0_of_rot c he hζ hd)
  obtain ⟨L', M, hM, rfl⟩ := exists_rep d
  have hPM : ιR (zPull (zK c e) hz M) ≠ 0 := ιR_ne_zero' (zPull_ne_zero hz hM)
  change pullD (zK c e) hz ((ιR M)⁻¹ * ιR L') = ιR L at hd'
  rw [map_mul, map_inv₀, pullD_ιR, pullD_ιR] at hd'
  have h2 : ιR (zPull (zK c e) hz M * L) = ιR (zPull (zK c e) hz L') := by
    rw [map_mul, ← hd', ← mul_assoc, mul_inv_cancel₀ hPM, one_mul]
  obtain ⟨Q, hQ⟩ := mem_range_of_mul hz hM _ L L' rfl (ιR_injective h2)
  exact ⟨Q, hQ.symm⟩

end DC1.H1C
