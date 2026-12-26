import DC1.Reduction.Ore

/-!
# Symbol calculus for the order filtration on `𝒟`

`𝒟 ⊃ ℂ(t)[∂]` is filtered by the order in `∂` (`ordD = v_{0,1}`), with principal symbol
`leadD : 𝒟 →*₀ ℂ(t)` (the leading coefficient, extended by `M⁻¹L ↦ ℓ(L)/ℓ(M)`), so that
`gr 𝒟 = ℂ(t)[ξ, ξ⁻¹]`. `Le d x` means `x = 0 ∨ ordD x ≤ d`; `cf d x` is the coefficient of `ξ^d`
of the symbol (`leadD x` if `ordD x = d`, else `0`). This replaces formal pseudo-differential
operators `ℂ(t)((∂⁻¹))` in the proof of Lemma `lem:G`: all ring axioms are those of `𝒟`, and every
computation needs only finitely many orders.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial

attribute [local instance 10000] Found.ringD

theorem vR01 {L : Rt} (hL : L ≠ 0) : vR 0 1 L = ordR L := by
  rw [vR_eq_sup' 0 1 hL]
  apply le_antisymm
  · apply Finset.sup'_le; intro j hj; simpa [ordR] using Polynomial.le_natDegree_of_mem_supp j hj
  · exact Finset.le_sup'_of_le _
      (Polynomial.natDegree_mem_support_of_nonzero (coeffs_ne_zero' hL)) (by simp [ordR])

/-- The order in `∂` on `𝒟`. -/
def ordD (x : 𝒟) : ℤ := vD 0 1 x

theorem ordD_ιR {L : Rt} (hL : L ≠ 0) : ordD (ιR L) = ordR L := by
  rw [ordD, vD_ιR _ _ hL, vR01 hL]

theorem ordD_rep {x : 𝒟} {L M : Rt} (h : IsRep x L M) (hL : L ≠ 0) :
    ordD x = ordR L - ordR M := by
  rw [ordD, vD_eq 0 1 h hL, vR01 hL, vR01 h.1]

theorem ordD_mul {x y : 𝒟} (hx : x ≠ 0) (hy : y ≠ 0) : ordD (x * y) = ordD x + ordD y :=
  vD_mul 0 1 hx hy

theorem ordD_one : ordD 1 = 0 := by
  rw [← map_one ιR, ordD_ιR one_ne_zero, ← map_one ncR, ordR_ncR]; rfl

theorem ordD_inv {x : 𝒟} (hx : x ≠ 0) : ordD x⁻¹ = -ordD x := by
  have := ordD_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, ordD_one] at this
  omega

theorem ordD_zpow {x : 𝒟} (hx : x ≠ 0) (k : ℤ) : ordD (x ^ k) = k * ordD x := by
  have hn : ∀ n : ℕ, ordD (x ^ n) = n * ordD x := by
    intro n
    induction n with
    | zero => simp [ordD_one]
    | succ n ih => rw [pow_succ, ordD_mul (pow_ne_zero _ hx) hx, ih]; push_cast; ring
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, hn]
  · rw [zpow_neg, zpow_natCast, ordD_inv (pow_ne_zero _ hx), hn]; ring

theorem rep_ne_zero {x : 𝒟} {L M : Rt} (h : IsRep x L M) (hx : x ≠ 0) : L ≠ 0 := by
  rintro rfl; apply hx; rw [h.2, map_zero, mul_zero]

/-! ## The principal symbol -/

open Classical in
/-- The leading coefficient, extended to `𝒟`. -/
def leadF (x : 𝒟) : Kt :=
  if h : ∃ L M, IsRep x L M then
    lead (Classical.choose h) / lead (Classical.choose (Classical.choose_spec h))
  else 0

theorem lead_rep_indep {x : 𝒟} {L M L0 M0 : Rt} (h : IsRep x L M) (hL : L ≠ 0)
    (h0 : IsRep x L0 M0) : lead L0 / lead M0 = lead L / lead M := by
  have hx : x ≠ 0 := by
    rw [h.2]; exact mul_ne_zero (inv_ne_zero (ιR_ne_zero h.1)) (ιR_ne_zero hL)
  have hL0 : L0 ≠ 0 := rep_ne_zero h0 hx
  obtain ⟨U, V, hU, hV, hUV⟩ := Found.Rt_ore h.1 h0.1
  have key : V * L0 = U * L := by
    apply ιR_injective
    rw [map_mul, map_mul, ← h0.mul_eqF, ← h.mul_eqF, ← mul_assoc, ← mul_assoc, ← map_mul,
      ← map_mul, hUV]
  have e1 := congrArg lead key
  have e2 := congrArg lead hUV
  rw [lead_mul hV hL0, lead_mul hU hL] at e1
  rw [lead_mul hU h.1, lead_mul hV h0.1] at e2
  have hM := lead_ne_zero h.1
  have hM0 := lead_ne_zero h0.1
  rw [div_eq_div_iff hM0 hM]
  apply mul_left_cancel₀ (mul_ne_zero (lead_ne_zero hU) (lead_ne_zero hV))
  linear_combination (lead U * lead M) * e1 + (lead U * lead L) * e2

theorem leadF_eq {x : 𝒟} {L M : Rt} (h : IsRep x L M) (hL : L ≠ 0) :
    leadF x = lead L / lead M := by
  have hex : ∃ L M, IsRep x L M := ⟨L, M, h⟩
  unfold leadF
  rw [dif_pos hex]
  exact lead_rep_indep h hL (Classical.choose_spec (Classical.choose_spec hex))

theorem leadF_zero : leadF 0 = 0 := by
  obtain ⟨L, M, h⟩ := exists_rep (0 : 𝒟)
  have hex : ∃ L M, IsRep (0 : 𝒟) L M := ⟨L, M, h⟩
  unfold leadF
  rw [dif_pos hex]
  have h0 := Classical.choose_spec (Classical.choose_spec hex)
  have : Classical.choose hex = 0 := by
    apply ιR_injective
    rw [← h0.mul_eqF, mul_zero, map_zero]
  have l0 : lead (Classical.choose hex) = 0 := by
    rw [this, lead, show coeffs 0 = 0 from map_zero (normalFormAddEquiv oreD).symm,
      Polynomial.leadingCoeff_zero]
  rw [l0, zero_div]

theorem isRep_ιR (L : Rt) : IsRep (ιR L) L 1 := ⟨one_ne_zero, by rw [map_one, inv_one, one_mul]⟩

theorem lead_one : lead (1 : Rt) = 1 := by
  rw [← map_one ncR, lead_ncR one_ne_zero]

theorem leadF_ιR (L : Rt) : leadF (ιR L) = lead L := by
  by_cases hL : L = 0
  · rw [hL, map_zero, leadF_zero, lead, show coeffs 0 = 0 from map_zero (normalFormAddEquiv oreD).symm,
      Polynomial.leadingCoeff_zero]
  rw [leadF_eq (isRep_ιR L) hL, lead_one, div_one]

theorem leadF_mul (x y : 𝒟) : leadF (x * y) = leadF x * leadF y := by
  by_cases hx : x = 0
  · rw [hx, zero_mul, leadF_zero, zero_mul]
  by_cases hy : y = 0
  · rw [hy, mul_zero, leadF_zero, mul_zero]
  obtain ⟨L, M, hxr⟩ := exists_rep x
  obtain ⟨K, N, hyr⟩ := exists_rep y
  have hL := rep_ne_zero hxr hx
  have hK := rep_ne_zero hyr hy
  obtain ⟨U, V, hU, hV, hUV⟩ := Found.Rt_ore hL hyr.1
  have hrep : IsRep (x * y) (V * K) (U * M) := by
    refine ⟨Found.Rt_mul_ne_zero hU hxr.1, ?_⟩
    rw [eq_inv_mul_iff_mul_eq₀ (ιR_ne_zero (Found.Rt_mul_ne_zero hU hxr.1)), map_mul, map_mul,
      mul_assoc, ← mul_assoc (ιR M), hxr.mul_eqF, ← mul_assoc, ← map_mul, hUV, map_mul,
      mul_assoc, hyr.mul_eqF]
  rw [leadF_eq hrep (Found.Rt_mul_ne_zero hV hK), leadF_eq hxr hL, leadF_eq hyr hK,
    lead_mul hV hK, lead_mul hU hxr.1]
  have e := congrArg lead hUV
  rw [lead_mul hU hL, lead_mul hV hyr.1] at e
  have := lead_ne_zero hU
  have := lead_ne_zero hxr.1
  have := lead_ne_zero hyr.1
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (lead_ne_zero hU) (lead_ne_zero hxr.1))
    (mul_ne_zero (lead_ne_zero hxr.1) (lead_ne_zero hyr.1))]
  linear_combination (-(lead K * lead M)) * e

/-- The principal symbol as a monoid-with-zero hom. -/
def leadD : 𝒟 →*₀ Kt where
  toFun := leadF
  map_zero' := leadF_zero
  map_one' := by rw [← map_one ιR, leadF_ιR, lead_one]
  map_mul' := leadF_mul

theorem leadD_ιR (L : Rt) : leadD (ιR L) = lead L := leadF_ιR L

theorem leadD_rep {x : 𝒟} {L M : Rt} (h : IsRep x L M) (hL : L ≠ 0) :
    leadD x = lead L / lead M := leadF_eq h hL

theorem leadD_ne_zero {x : 𝒟} (hx : x ≠ 0) : leadD x ≠ 0 := by
  obtain ⟨L, M, h⟩ := exists_rep x
  rw [leadD_rep h (rep_ne_zero h hx)]
  exact div_ne_zero (lead_ne_zero (rep_ne_zero h hx)) (lead_ne_zero h.1)

/-! ## Filtration levels and symbol coefficients -/

/-- `x = 0 ∨ ord x ≤ d`. -/
def Le (d : ℤ) (x : 𝒟) : Prop := x = 0 ∨ ordD x ≤ d

open Classical in
/-- The coefficient of `ξ^d` in the symbol of `x` (meaningful when `Le d x`). -/
def cf (d : ℤ) (x : 𝒟) : Kt := if x ≠ 0 ∧ ordD x = d then leadD x else 0

theorem cf_zero (d : ℤ) : cf d 0 = 0 := by simp [cf]

theorem cf_of_lt {d : ℤ} {x : 𝒟} (h : ordD x < d) : cf d x = 0 := by
  simp only [cf]; rw [if_neg]; omega

theorem cf_self {x : 𝒟} (hx : x ≠ 0) : cf (ordD x) x = leadD x := by
  simp only [cf]; rw [if_pos ⟨hx, rfl⟩]

theorem Le_self (x : 𝒟) : Le (ordD x) x := Or.inr le_rfl

theorem Le.mono {d d' : ℤ} {x : 𝒟} (h : Le d x) (hd : d ≤ d') : Le d' x := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans hd)

theorem Le.pred {d : ℤ} {x : 𝒟} (h : Le d x) (hc : cf d x = 0) : Le (d - 1) x := by
  rcases h with h | h
  · exact Or.inl h
  · by_cases hx : x = 0
    · exact Or.inl hx
    rcases lt_or_eq_of_le h with h | rfl
    · exact Or.inr (by omega)
    · rw [cf_self hx] at hc; exact absurd hc (leadD_ne_zero hx)

theorem cf_le_lt {d : ℤ} {x : 𝒟} (h : Le (d - 1) x) : cf d x = 0 := by
  rcases h with rfl | h
  · exact cf_zero d
  · exact cf_of_lt (by omega)

/-- The coefficient of `∂^e`, `e ∈ ℤ`. -/
def coeffZ (L : Rt) (e : ℤ) : Kt := if 0 ≤ e then (coeffs L).coeff e.toNat else 0

/-- `L = 0 ∨ ord L ≤ e`. -/
def LeR (e : ℤ) (L : Rt) : Prop := L = 0 ∨ (ordR L : ℤ) ≤ e

theorem coeffs_zero' : coeffs 0 = 0 := map_zero (normalFormAddEquiv oreD).symm

theorem coeffs_neg (L : Rt) : coeffs (-L) = -coeffs L := map_neg (normalFormAddEquiv oreD).symm L

theorem coeffs_add' (L K : Rt) : coeffs (L + K) = coeffs L + coeffs K :=
  map_add (normalFormAddEquiv oreD).symm L K

theorem coeffZ_add (L K : Rt) (e : ℤ) : coeffZ (L + K) e = coeffZ L e + coeffZ K e := by
  simp only [coeffZ, coeffs_add', Polynomial.coeff_add]; split_ifs <;> simp

theorem coeffZ_neg (L : Rt) (e : ℤ) : coeffZ (-L) e = -coeffZ L e := by
  simp only [coeffZ, coeffs_neg, Polynomial.coeff_neg]; split_ifs <;> simp

theorem LeR.add {e : ℤ} {L K : Rt} (hL : LeR e L) (hK : LeR e K) : LeR e (L + K) := by
  rcases hL with rfl | hL
  · rwa [zero_add]
  rcases hK with rfl | hK
  · rw [add_zero]; exact Or.inr hL
  by_cases h0 : L + K = 0
  · exact Or.inl h0
  right
  have : ordR (L + K) ≤ max (ordR L) (ordR K) := by
    rw [ordR, coeffs_add']; exact Polynomial.natDegree_add_le _ _
  omega

theorem LeR.neg {e : ℤ} {L : Rt} (hL : LeR e L) : LeR e (-L) := by
  rcases hL with rfl | hL
  · left; rw [neg_zero]
  · right; rwa [ordR, coeffs_neg, Polynomial.natDegree_neg]

theorem rep_Le {x : 𝒟} {L M : Rt} (hM : M ≠ 0) (hx : x = (ιR M)⁻¹ * ιR L) (d : ℤ) :
    Le d x ↔ LeR (d + ordR M) L := by
  have h : IsRep x L M := ⟨hM, hx⟩
  by_cases hL : L = 0
  · subst hL; simp only [map_zero, mul_zero] at hx
    exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl hx⟩
  have hx0 : x ≠ 0 := by
    rw [hx]; exact mul_ne_zero (inv_ne_zero (ιR_ne_zero hM)) (ιR_ne_zero hL)
  simp only [Le, LeR, hx0, hL, false_or, ordD_rep h hL]
  omega

theorem rep_cf {x : 𝒟} {L M : Rt} (hM : M ≠ 0) (hx : x = (ιR M)⁻¹ * ιR L) {d : ℤ}
    (hle : LeR (d + ordR M) L) : cf d x = coeffZ L (d + ordR M) / lead M := by
  have h : IsRep x L M := ⟨hM, hx⟩
  by_cases hL : L = 0
  · subst hL; simp only [map_zero, mul_zero] at hx
    subst hx; simp [cf_zero, coeffZ, coeffs_zero']
  have hx0 : x ≠ 0 := by
    rw [hx]; exact mul_ne_zero (inv_ne_zero (ιR_ne_zero hM)) (ιR_ne_zero hL)
  have hle' : (ordR L : ℤ) ≤ d + ordR M := hle.resolve_left hL
  rcases lt_or_eq_of_le hle' with hlt | heq
  · rw [cf_of_lt (by rw [ordD_rep h hL]; omega), coeffZ, if_pos (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by show ordR L < _; omega), zero_div]
  · have : ordD x = d := by rw [ordD_rep h hL]; omega
    have hcf : cf d x = leadD x := by rw [← this]; exact cf_self hx0
    rw [hcf, leadD_rep h hL, coeffZ, if_pos (by omega), ← heq]
    rfl

/-- Two elements of `𝒟` have a common left denominator in `ℂ(t)[∂]`. -/
theorem common_denom (x y : 𝒟) : ∃ D L K : Rt, D ≠ 0 ∧ x = (ιR D)⁻¹ * ιR L ∧
    y = (ιR D)⁻¹ * ιR K := by
  obtain ⟨L, M, hx⟩ := exists_rep x
  obtain ⟨K, N, hy⟩ := exists_rep y
  obtain ⟨U, V, hU, hV, hUV⟩ := Found.Rt_ore hx.1 hy.1
  refine ⟨U * M, U * L, V * K, Found.Rt_mul_ne_zero hU hx.1, ?_, ?_⟩
  · rw [hx.2, map_mul, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (ιR_ne_zero hU)]
  · rw [hy.2, hUV, map_mul, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (ιR_ne_zero hV)]

theorem Le_add {d : ℤ} {x y : 𝒟} (hx : Le d x) (hy : Le d y) :
    Le d (x + y) ∧ cf d (x + y) = cf d x + cf d y := by
  obtain ⟨D, L, K, hD, rfl, rfl⟩ := common_denom x y
  have hs : (ιR D)⁻¹ * ιR L + (ιR D)⁻¹ * ιR K = (ιR D)⁻¹ * ιR (L + K) := by
    rw [map_add, mul_add]
  rw [rep_Le hD rfl] at hx hy
  refine ⟨(rep_Le hD hs d).2 (hx.add hy), ?_⟩
  rw [rep_cf hD hs (hx.add hy), rep_cf hD rfl hx, rep_cf hD rfl hy, coeffZ_add, add_div]

theorem Le_neg {d : ℤ} {x : 𝒟} (hx : Le d x) : Le d (-x) ∧ cf d (-x) = -cf d x := by
  obtain ⟨L, M, h⟩ := exists_rep x
  have hn : -x = (ιR M)⁻¹ * ιR (-L) := by rw [h.2, map_neg, mul_neg]
  rw [rep_Le h.1 h.2] at hx
  refine ⟨(rep_Le h.1 hn d).2 hx.neg, ?_⟩
  rw [rep_cf h.1 hn hx.neg, rep_cf h.1 h.2 hx, coeffZ_neg]; ring

theorem Le_sub {d : ℤ} {x y : 𝒟} (hx : Le d x) (hy : Le d y) :
    Le d (x - y) ∧ cf d (x - y) = cf d x - cf d y := by
  have h := Le_add hx (Le_neg hy).1
  rw [← sub_eq_add_neg, (Le_neg hy).2, ← sub_eq_add_neg] at h
  exact h

theorem Le_mul {d₁ d₂ : ℤ} {x y : 𝒟} (hx : Le d₁ x) (hy : Le d₂ y) :
    Le (d₁ + d₂) (x * y) ∧ cf (d₁ + d₂) (x * y) = cf d₁ x * cf d₂ y := by
  rcases hx with rfl | hx
  · simp [Le, cf_zero]
  rcases hy with rfl | hy
  · simp [Le, cf_zero]
  by_cases hx0 : x = 0
  · subst hx0; simp [Le, cf_zero]
  by_cases hy0 : y = 0
  · subst hy0; simp [Le, cf_zero]
  have ho := ordD_mul hx0 hy0
  refine ⟨Or.inr (by omega), ?_⟩
  rcases lt_or_eq_of_le hx with h1 | h1
  · rw [cf_of_lt (by omega), cf_of_lt h1, zero_mul]
  rcases lt_or_eq_of_le hy with h2 | h2
  · rw [cf_of_lt (by omega), cf_of_lt h2, mul_zero]
  rw [← h1, ← h2, ← ho, cf_self (mul_ne_zero hx0 hy0), cf_self hx0, cf_self hy0, map_mul]

theorem Le_ιR {e : ℤ} {L : Rt} (h : LeR e L) : Le e (ιR L) ∧ cf e (ιR L) = coeffZ L e := by
  have hx : ιR L = (ιR 1)⁻¹ * ιR L := by rw [map_one, inv_one, one_mul]
  have h' : LeR (e + ordR (1 : Rt)) L := by rwa [← map_one ncR, ordR_ncR, Nat.cast_zero, add_zero]
  refine ⟨(rep_Le one_ne_zero hx e).2 h', ?_⟩
  rw [rep_cf one_ne_zero hx h', ← map_one ncR, ordR_ncR, Nat.cast_zero, add_zero, map_one, lead_one,
    div_one]

/-- The commutator `[T, L]` in `ℂ(t)[∂]`: order `≤ n + l - 1`, coefficient `n a ℓ' - l a' ℓ`. -/
theorem commR {T L : Rt} (hT : T ≠ 0) (hL : L ≠ 0) (hn : 1 ≤ ordR T) :
    LeR ((ordR T : ℤ) + ordR L - 1) (T * L - L * T) ∧
      coeffZ (T * L - L * T) ((ordR T : ℤ) + ordR L - 1) =
        (ordR T : Kt) * lead T * dKt (lead L) - (ordR L : Kt) * lead L * dKt (lead T) := by
  have hsub : coeffs (T * L - L * T) = coeffs (T * L) - coeffs (L * T) := map_sub _ _ _
  have hdeg : (coeffs (T * L - L * T)).natDegree ≤ ordR T + ordR L - 1 := by
    apply Polynomial.natDegree_le_pred
    · rw [hsub]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [← ordR, ordR_mul hT hL]
      · rw [← ordR, ordR_mul hL hT, add_comm]
    · rw [hsub, Polynomial.coeff_sub]
      have h1 : (coeffs (T * L)).coeff (ordR T + ordR L) = lead T * lead L := by
        rw [← lead_mul hT hL, lead, Polynomial.leadingCoeff, ← ordR, ordR_mul hT hL]
      have h2 : (coeffs (L * T)).coeff (ordR T + ordR L) = lead L * lead T := by
        rw [← lead_mul hL hT, lead, Polynomial.leadingCoeff, ← ordR, ordR_mul hL hT, add_comm]
      rw [h1, h2, mul_comm, sub_self]
  refine ⟨?_, ?_⟩
  · by_cases h0 : T * L - L * T = 0
    · exact Or.inl h0
    · right; have : ordR (T * L - L * T) ≤ ordR T + ordR L - 1 := hdeg
      omega
  · rw [coeffZ, if_pos (by omega), show ((ordR T : ℤ) + ordR L - 1).toNat = ordR T + ordR L - 1 by
      omega, coeff_commutator_top T L hT hL (by omega)]
    rfl

theorem leadD_inv (x : 𝒟) : leadD x⁻¹ = (leadD x)⁻¹ := map_inv₀ leadD x

/-- The symbol of a commutator `[T, Z]`, `T ∈ ℂ(t)[∂]` of order `n ≥ 1`, `Z ∈ 𝒟`. -/
theorem comm_symbol {T : Rt} (hT : T ≠ 0) (hn : 1 ≤ ordR T) {Z : 𝒟} (hZ : Z ≠ 0) :
    Le ((ordR T : ℤ) + ordD Z - 1) (ιR T * Z - Z * ιR T) ∧
      cf ((ordR T : ℤ) + ordD Z - 1) (ιR T * Z - Z * ιR T) =
        (ordR T : Kt) * lead T * dKt (leadD Z) - (ordD Z : Kt) * dKt (lead T) * leadD Z := by
  obtain ⟨L, M, h⟩ := exists_rep Z
  have hL := rep_ne_zero h hZ
  have hM := h.1
  have hM' : ιR M ≠ 0 := ιR_ne_zero hM
  have hj : ordD Z = ordR L - ordR M := ordD_rep h hL
  have hv : leadD Z = lead L / lead M := leadD_rep h hL
  set n := ordR T
  -- the pieces
  obtain ⟨hX1, cX1⟩ := Le_ιR (commR hT hL hn).1
  obtain ⟨hX2, cX2⟩ := Le_ιR (commR hT hM hn).1
  rw [(commR hT hL hn).2] at cX1
  rw [(commR hT hM hn).2] at cX2
  have hMi : Le (-(ordR M : ℤ)) (ιR M)⁻¹ ∧ cf (-(ordR M : ℤ)) (ιR M)⁻¹ = (lead M)⁻¹ := by
    have ho : ordD (ιR M)⁻¹ = -(ordR M : ℤ) := by rw [ordD_inv hM', ordD_ιR hM]
    refine ⟨ho ▸ Le_self _, ?_⟩
    rw [← ho, cf_self (inv_ne_zero hM'), leadD_inv, leadD_ιR]
  obtain ⟨hA, cA⟩ := Le_mul hMi.1 hX1
  obtain ⟨hB1, cB1⟩ := Le_mul hMi.1 hX2
  obtain ⟨hB, cB⟩ := Le_mul hB1 (Le_self Z)
  have e1 : -(ordR M : ℤ) + ((n : ℤ) + ordR L - 1) = n + ordD Z - 1 := by omega
  have e2 : -(ordR M : ℤ) + ((n : ℤ) + ordR M - 1) + ordD Z = n + ordD Z - 1 := by omega
  rw [e1] at hA cA
  rw [e2] at hB cB
  have hid : ιR T * Z - Z * ιR T = (ιR M)⁻¹ * ιR (T * L - L * T) -
      (ιR M)⁻¹ * ιR (T * M - M * T) * Z := by
    rw [h.2]
    simp only [map_sub, map_mul, mul_sub, sub_mul, mul_assoc, inv_mul_cancel_left₀ hM', mul_inv_cancel_left₀ hM']
    abel
  obtain ⟨hS, cS⟩ := Le_sub hA hB
  rw [← hid] at hS cS
  refine ⟨hS, ?_⟩
  rw [cS, cA, cB, cB1, hMi.2, cX1, cX2, cf_self hZ, hv, hj]
  have hlM := lead_ne_zero hM
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  push_cast
  field_simp
  ring

end DC1
