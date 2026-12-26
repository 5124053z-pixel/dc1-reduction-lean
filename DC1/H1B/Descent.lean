import DC1.H1B.AtZeroMain
import DC1.H1B.ChiCoeff
import DC1.H1.NormalForm
import DC1.H1.CoverGm

/-!
# `descent_steps123` (Steps 1–3 of `roots:thm:A`), x-side version

Plan (see `PLAN.md`): work in `ℂ(x)` over `ℂ(z)`, `z = G^ℓ/ρ`, without the curve `Σ`.
`T⁰ = gaugeR ω T = Σ bᵢ D_z^i` with `D_z = z'⁻¹ ∂` (`zsum`); `F₀ = ℂ(z)(bᵢ, b'ᵢ) ⊂ ℂ(x)`.
* finite points: `z' = ℓ z / G` (`dKt_zfun`) has no zero where `z ∈ ℂ*` (`zfun_finite_unramified`);
* `x = ∞`: the `bᵢ` and `z` are invariant under `χ` (`chi_coeff`, `z_chi`, from
  `normal_form_symbol`), hence Laurent series in `w = z - z(∞)` (`local_invariants`);
* `CoverGm` (`descent_field`): `F₀ = ℂ(z)(s)`, `s^d = z`; `d = 1` (`zfun_root_trivial`).
-/

noncomputable section

namespace DC1.H1B

open DC1 DC1.HalfInt DC1.H1Band DC1.H1Poly Polynomial AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity

local notation "ι" => algebraMap ℂ[X] Kt

/-! ## The `D_z`-basis -/

-- `zsum`, `zsum_eq`: see `ChiAd.lean`.

theorem coeffs_sub' (L M : Rt) : coeffs (L - M) = coeffs L - coeffs M :=
  map_sub (normalFormAddEquiv oreD).symm L M

theorem coeffs_inj {L M : Rt} (h : coeffs L = coeffs M) : L = M :=
  (normalFormAddEquiv oreD).symm.injective h

theorem coeff_term_gt {u : Kt} (hu : u ≠ 0) (b : Kt) {n j : ℕ} (hj : n < j) :
    (coeffs (ncR b * (ncR u * dR) ^ n)).coeff j = 0 := by
  by_cases hb : b = 0
  · rw [hb, map_zero, zero_mul, coeffs_zero', Polynomial.coeff_zero]
  have hb' : ncR b ≠ 0 := fun e => hb (ncR_injective (by rw [e, map_zero]))
  obtain ⟨h1, h2, -⟩ := pow_W hu n
  have ho := ordR_mul hb' h1
  rw [ordR_ncR, h2, zero_add] at ho
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  show ordR _ < j
  omega

theorem coeff_term_self {u : Kt} (hu : u ≠ 0) (b : Kt) (n : ℕ) :
    (coeffs (ncR b * (ncR u * dR) ^ n)).coeff n = b * u ^ n := by
  by_cases hb : b = 0
  · rw [hb, map_zero, zero_mul, coeffs_zero', Polynomial.coeff_zero, zero_mul]
  have hb' : ncR b ≠ 0 := fun e => hb (ncR_injective (by rw [e, map_zero]))
  obtain ⟨h1, h2, h3⟩ := pow_W hu n
  have ho := ordR_mul hb' h1
  rw [ordR_ncR, h2, zero_add] at ho
  have hl := lead_mul hb' h1
  rw [lead_ncR hb, h3] at hl
  rw [← hl, lead, Polynomial.leadingCoeff]
  congr 1
  exact ho.symm

theorem zsum_add (z : Kt) (hz : dKt z ≠ 0) (p q : Kt[X]) :
    zsum z hz (p + q) = zsum z hz p + zsum z hz q := by
  unfold zsum
  exact Polynomial.sum_add_index _ _ _ (fun i => by rw [map_zero, zero_mul])
    (fun i b c => by rw [map_add, add_mul])

theorem zsum_monomial (z : Kt) (hz : dKt z ≠ 0) (n : ℕ) (b : Kt) :
    zsum z hz (Polynomial.monomial n b) = ncR b * (ncR (dKt z)⁻¹ * dR) ^ n := by
  unfold zsum
  rw [Polynomial.sum_monomial_index _ _ (by rw [map_zero, zero_mul]), zPull_dR]

theorem coeff_zsum_gt (z : Kt) (hz : dKt z ≠ 0) (p : Kt[X]) {j : ℕ} (hj : p.natDegree < j) :
    (coeffs (zsum z hz p)).coeff j = 0 := by
  rw [zsum_eq, coeffs_sum, Polynomial.finset_sum_coeff]
  refine Finset.sum_eq_zero fun i hi => coeff_term_gt (inv_ne_zero hz) _ ?_
  have := Polynomial.le_natDegree_of_mem_supp i hi
  omega

theorem coeff_zsum_top (z : Kt) (hz : dKt z ≠ 0) (p : Kt[X]) :
    (coeffs (zsum z hz p)).coeff p.natDegree = p.leadingCoeff * ((dKt z)⁻¹) ^ p.natDegree := by
  by_cases hp : p = 0
  · rw [hp, zsum_eq, Polynomial.support_zero, Finset.sum_empty, coeffs_zero',
      Polynomial.coeff_zero, Polynomial.leadingCoeff_zero, zero_mul]
  rw [zsum_eq, coeffs_sum, Polynomial.finset_sum_coeff,
    Finset.sum_eq_single_of_mem _ (Polynomial.natDegree_mem_support_of_nonzero hp)]
  · rw [coeff_term_self (inv_ne_zero hz)]; rfl
  · intro i hi hin
    by_cases hb : p.coeff i = 0
    · rw [hb, map_zero, zero_mul, coeffs_zero', Polynomial.coeff_zero]
    have hb' : ncR (p.coeff i) ≠ 0 := fun e => hb (ncR_injective (by rw [e, map_zero]))
    obtain ⟨h1, h2, -⟩ := pow_W (inv_ne_zero hz) i
    have ho := ordR_mul hb' h1
    rw [ordR_ncR, h2, zero_add] at ho
    have := Polynomial.le_natDegree_of_mem_supp i hi
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    show ordR _ < _
    omega

/-- **N1**: every operator has a unique expansion in the `D_z`-basis. -/
theorem zsum_bijective (z : Kt) (hz : dKt z ≠ 0) : Function.Bijective (zsum z hz) := by
  have hu : (dKt z)⁻¹ ≠ 0 := inv_ne_zero hz
  constructor
  · intro p q hpq
    by_contra hne
    have hsub : zsum z hz (p - q) = 0 := by
      have := zsum_add z hz (p - q) q
      rw [sub_add_cancel, hpq] at this
      exact (add_eq_right.1 this.symm)
    have hpq0 : p - q ≠ 0 := sub_ne_zero.2 hne
    have h := coeff_zsum_top z hz (p - q)
    rw [hsub, coeffs_zero', Polynomial.coeff_zero] at h
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hpq0) (pow_ne_zero _ hu) h.symm
  · suffices H : ∀ n : ℕ, ∀ L : Rt, (∀ j, n ≤ j → (coeffs L).coeff j = 0) → ∃ p, zsum z hz p = L by
      intro L
      exact H ((coeffs L).natDegree + 1) L fun j hj =>
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    intro n
    induction n with
    | zero =>
      intro L hL
      refine ⟨0, ?_⟩
      apply coeffs_inj
      rw [zsum_eq, Polynomial.support_zero, Finset.sum_empty, coeffs_zero']
      ext j; rw [hL j (Nat.zero_le _), Polynomial.coeff_zero]
    | succ n ih =>
      intro L hL
      set c := (coeffs L).coeff n
      set t := ncR (c * ((dKt z)⁻¹ ^ n)⁻¹) * (ncR (dKt z)⁻¹ * dR) ^ n
      obtain ⟨p, hp⟩ := ih (L - t) fun j hj => by
        rw [coeffs_sub', Polynomial.coeff_sub]
        rcases hj.lt_or_eq with hj | rfl
        · rw [hL j hj, coeff_term_gt hu _ hj, sub_zero]
        · rw [coeff_term_self hu, inv_mul_cancel_right₀ (pow_ne_zero _ hu), sub_self]
      refine ⟨p + Polynomial.monomial n (c * ((dKt z)⁻¹ ^ n)⁻¹), ?_⟩
      rw [zsum_add, zsum_monomial, hp, sub_add_cancel]

/-- **N2**: an expansion with coefficients in `ℂ(z)` is a pull-back. -/
theorem zPull_of_range (z : Kt) (hz : dKt z ≠ 0) (p : Kt[X])
    (hp : ∀ i, p.coeff i ∈ (compK z hz).fieldRange) : ∃ P : Rt, zPull z hz P = zsum z hz p := by
  choose c hc using hp
  refine ⟨∑ i ∈ p.support, ncR (c i) * dR ^ i, ?_⟩
  rw [map_sum, zsum_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, zPull_ncR, zPull_dR]
  congr 2
  exact hc i

/-! ## The local deck transformation `χ` at `x = ∞` -/

-- `chiHom`, `chiHom_C`: see `Chi.lean`.

/-- **N3c** (`ξ ∘ χ = ξ`, `z = c ξ^ℓ`): `z ∘ χ = z`. -/
theorem z_chi {σ G : ℂ[X]} {a e : ℕ} (ha : a ≠ 0) (hσdeg : σ.natDegree = a * (e + 1))
    (hG : LemGEq σ G a) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ e) (hζ0 : ζ ≠ 0) {m h : PowerSeries ℂ}
    (hm : PowerSeries.constantCoeff m = 1)
    (hsym : Polynomial.eval₂ HahnSeries.C (H1NF.chiLS ζ h) σ = Ψ (ι σ) * H1NF.chiDerLS ζ h ^ a) :
    chiHom ζ hζ0 m h hm (Ψ (zfun G σ a)) = Ψ (zfun G σ a) :=
  z_chi' ha hσdeg hG hζ hζ0 hm hsym

/-- **N3d** (Step 2, `h` constant): the `D_z`-coefficients of `T⁰ = gaugeR ω T` (and of `V⁰`)
are `χ`-invariant. -/
theorem chi_coeff (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) (X : XSide y a b a' b')
    (G : ℂ[X]) (hG : LemGEq X.σ G a) (hz : dKt (zfun G X.σ a) ≠ 0)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ e) (hζ0 : ζ ≠ 0) {m h : PowerSeries ℂ}
    (hm : PowerSeries.constantCoeff m = 1)
    (hT : H1Skew.ιS X.T * H1Skew.subst m h = H1Skew.subst m h * H1Skew.rotS ζ hζ0 (H1Skew.ιS X.T))
    (hV : H1Skew.ιS X.V * H1Skew.subst m h = H1Skew.subst m h * H1Skew.rotS ζ hζ0 (H1Skew.ιS X.V))
    (hsym : Polynomial.eval₂ HahnSeries.C (H1NF.chiLS ζ h) X.σ =
      Ψ (ι X.σ) * H1NF.chiDerLS ζ h ^ a)
    (P : Rt) (hP : P = X.T ∨ P = X.V) (p : Kt[X])
    (hp : zsum (zfun G X.σ a) hz p = gaugeR (omegaG X.T X.σ a) P) (i : ℕ) :
    chiHom ζ hζ0 m h hm (Ψ (p.coeff i)) = Ψ (p.coeff i) :=
  chi_coeff' y a b a' b' e hy hH X G hG hz hζ hζ0 hm hT hV hsym P hP p hp i

/-- **N4** (local Galois theory at `∞`): `χ`-invariant Laurent series are series in
`w = z - z(∞)`. -/
theorem local_invariants {e : ℕ} (he : 1 ≤ e) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ e) (hζ0 : ζ ≠ 0)
    {m h : PowerSeries ℂ} (hm : PowerSeries.constantCoeff m = 1) {w : LS} (hw : w ∈ ballLS 1)
    (hw0 : w ≠ 0) (hwe : w.order = e) (hwχ : chiHom ζ hζ0 m h hm w = w) {f : LS}
    (hf : chiHom ζ hζ0 m h hm f = f) : ∃ φ : LS, f = psi w hw hw0 φ :=
  local_invariants' he hζ hw hw0 hwe hwχ hf

/-! ## The global part -/

/-! ## Assembly -/

/-- The `χ`-invariant subfield of `ℂ(x)`. -/
def fixField (ζ : ℂ) (hζ0 : ζ ≠ 0) (m h : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1) :
    IntermediateField ℂ Kt :=
  Subfield.toIntermediateField (((chiHom ζ hζ0 m h hm).comp Ψ).eqLocusField Ψ) (fun c => by
    show chiHom ζ hζ0 m h hm (Ψ (algebraMap ℂ Kt c)) = Ψ (algebraMap ℂ Kt c)
    rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_eq, Ψ_poly, φinf,
      coe_eval₂RingHom, eval₂_C, chiHom_C])

theorem mem_fixField {ζ : ℂ} {hζ0 : ζ ≠ 0} {m h : PowerSeries ℂ}
    {hm : PowerSeries.constantCoeff m = 1} {f : Kt} :
    f ∈ fixField ζ hζ0 m h hm ↔ chiHom ζ hζ0 m h hm (Ψ f) = Ψ f := Iff.rfl

theorem adjoin_le_fieldRange (z : Kt) (hz : dKt z ≠ 0) :
    IntermediateField.adjoin ℂ {z} ≤ (compK z hz).fieldRange := by
  rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  exact ⟨ι Polynomial.X, compK_X hz⟩

end DC1.H1B
