import DC1.GGV.Aut

/-!
# The automorphisms used in `ggv_C'` and their leading data

* `linA a b c d` (`ad − bc = 1`): `t ↦ a t + b ∂`, `∂ ↦ c t + d ∂`, with `θ = linP a b c d` at `(1,1)`
  (includes the Fourier transform);
* `shA β k`: `t ↦ t`, `∂ ↦ ∂ − β t^k`, with `θ = shP β k` at `(1,k)`.
-/

noncomputable section

namespace DC1.GGV

open DC1.Found DC1.Poisson AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity MvPolynomial

attribute [local instance 10000] DC1.Found.ringD

variable {ρ σ : ℕ}

/-! ## Homogeneous polynomials are their own symbols -/

theorem ιQ_coeff_hom (hρ : 1 ≤ ρ) {g : Pol} {m : ℕ} (hg : IsWeightedHomogeneous (wt ρ σ) g m)
    (j : ℕ) : (ιQ g).coeff j = 0 ∨ ∃ (c : ℂ) (i : ℕ), ρ * i + σ * j = m ∧
      (ιQ g).coeff j = Polynomial.C c * Polynomial.X ^ i := by
  by_cases h0 : (ιQ g).coeff j = 0
  · exact Or.inl h0
  right
  obtain ⟨i, hi⟩ : ∃ i, ((ιQ g).coeff j).coeff i ≠ 0 := by
    by_contra hall; push Not at hall; exact h0 (Polynomial.ext hall)
  have hw : ρ * i + σ * j = m := by
    rw [coeff_coeff_ιQ] at hi
    have := hg hi
    rw [weight_wt] at this
    simpa using this
  refine ⟨((ιQ g).coeff j).coeff i, i, hw, ?_⟩
  ext i'
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [h]
  · by_contra hne
    rw [coeff_coeff_ιQ] at hne
    have := hg hne
    rw [weight_wt] at this
    simp at this
    apply h
    have : ρ * i' = ρ * i := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this

theorem symbK_ιP_hom (hρ : 1 ≤ ρ) {g : Pol} {m : ℕ} (hg : IsWeightedHomogeneous (wt ρ σ) g m) :
    Bnd (ρ := ρ) (σ := σ) m (ιP g) ∧ symbK ρ σ m (ιP g) = ιP g := by
  have key : ∀ j, Found.Le ρ σ (m : ℤ) j ((ιP g).coeff j) ∧
      symbCoeff ρ σ m j ((ιP g).coeff j) = (ιP g).coeff j := by
    intro j
    rw [coeff_ιP]
    rcases ιQ_coeff_hom hρ hg j with h0 | ⟨c, i, hw, hc⟩
    · rw [h0, map_zero]; exact ⟨Or.inl rfl, symbCoeff_zero hρ _ _⟩
    have e : algebraMap (Polynomial ℂ) Kt ((ιQ g).coeff j) = algebraMap ℂ Kt c * tpow (i : ℤ) := by
      rw [hc, map_mul, map_pow, ← algebraMap_C_eq, tpow, zpow_natCast]
    rw [e]
    have hk : (ρ : ℤ) * (i : ℤ) + σ * (j : ℤ) = m := by exact_mod_cast hw
    refine ⟨?_, ?_⟩
    · by_cases hc0 : c = 0
      · left; rw [hc0, map_zero, zero_mul]
      right
      rw [intDeg_mul ((map_ne_zero_iff _ (algebraMap ℂ Kt).injective).mpr hc0) (tpow_ne_zero _),
        intDeg_algebraMap_C, intDeg_tpow, zero_add, hk]
    · rw [symbCoeff_of hρ hk, topC_smul, topC_tpow, mul_one]
  refine ⟨fun j => (key j).1, ?_⟩
  ext j
  rw [coeff_symbK hρ, (key j).2]

theorem sA_of_coeffs (hρ : 1 ≤ ρ) {x : A} {g : Pol} {m : ℕ} (hc : coeffs (jA x) = ιP g)
    (hg : IsWeightedHomogeneous (wt ρ σ) g m) (hg0 : g ≠ 0) :
    vR ρ σ (jA x) = m ∧ sA ρ σ x = g := by
  obtain ⟨hb, hs⟩ := symbK_ιP_hom (σ := σ) hρ hg
  rw [← hc] at hb hs
  have hne : symbK ρ σ m (coeffs (jA x)) ≠ 0 := by
    rw [hs, hc, ne_eq, map_eq_zero_iff _ ιP_injective]; exact hg0
  obtain ⟨-, hv, hℓ⟩ := ℓR_eq_of_symbK hρ hb hne
  refine ⟨hv, ιP_injective ?_⟩
  rw [← ℓR_jA hρ, hℓ, hs, hc]

theorem coeffs_tR : coeffs tR = Polynomial.C tK := by rw [tR, coeffs_ncR]

theorem coeffs_jA_lin (a b : ℂ) :
    coeffs (jA (a • tA + b • dA)) = ιP (C a * tP + C b * ξP) := by
  rw [map_add, coeffs_add', Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, jA_algebraMap,
    jA_algebraMap, jA_tA, jA_dA, coeffs_ncR_mul, coeffs_ncR_mul, coeffs_tR, coeffs_dR, map_add,
    map_mul, map_mul, ιP_C, ιP_C, ιP_tP, ιP_ξP, Polynomial.monomial_one_one_eq_X]

theorem hom_lin (a b : ℂ) : IsWeightedHomogeneous (wt 1 1) (C a * tP + C b * ξP) 1 := by
  apply IsWeightedHomogeneous.add
  · have := (isWeightedHomogeneous_C (wt 1 1) a).mul (isWeightedHomogeneous_X ℂ (wt 1 1) 0)
    simpa [wt] using this
  · have := (isWeightedHomogeneous_C (wt 1 1) b).mul (isWeightedHomogeneous_X ℂ (wt 1 1) 1)
    simpa [wt] using this

theorem lin_ne_zero {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) : C a * tP + C b * ξP ≠ 0 := by
  intro h0
  have h1 := congrArg (fun f => (ιP f).coeff 0) h0
  have h2 := congrArg (fun f => (ιP f).coeff 1) h0
  simp [ιP_C, ιP_tP, ιP_ξP, Polynomial.coeff_X, Polynomial.coeff_C, tK_ne_zero] at h1 h2
  rcases h with h | h
  · exact h h1
  · exact h h2

theorem lin_comm (a b c d : ℂ) (h : a * d - b * c = 1) :
    (c • tA + d • dA) * (a • tA + b • dA) - (a • tA + b • dA) * (c • tA + d • dA) = 1 := by
  have e := DC1.dA_mul_tA_sub
  have : (c • tA + d • dA) * (a • tA + b • dA) - (a • tA + b • dA) * (c • tA + d • dA) =
      (a * d - b * c) • (dA * tA - tA * dA) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, sub_smul, smul_sub]
    module
  rw [this, e, h, one_smul]

/-! ## Linear automorphisms -/

/-- `t ↦ a t + b ∂`, `∂ ↦ c t + d ∂`. -/
def linHom (a b c d : ℂ) (h : a * d - b * c = 1) : A →ₐ[ℂ] A :=
  weylHom (a • tA + b • dA) (c • tA + d • dA) (lin_comm a b c d h)

theorem lin_det_inv {a b c d : ℂ} (h : a * d - b * c = 1) : d * a - (-b) * (-c) = 1 := by
  linear_combination h

theorem linHom_comp {a b c d : ℂ} (h : a * d - b * c = 1) :
    (linHom a b c d h).comp (linHom d (-b) (-c) a (lin_det_inv h)) = AlgHom.id ℂ A := by
  apply algHom_ext_A
  · simp only [AlgHom.comp_apply, linHom, weylHom_tA, map_add, map_smul, weylHom_dA, AlgHom.id_apply]
    conv_rhs => rw [← one_smul ℂ tA, ← h]
    module
  · simp only [AlgHom.comp_apply, linHom, weylHom_tA, map_add, map_smul, weylHom_dA, AlgHom.id_apply]
    conv_rhs => rw [← one_smul ℂ dA, ← h]
    module

/-- The linear symplectic automorphism. -/
def linA (a b c d : ℂ) (h : a * d - b * c = 1) : A ≃ₐ[ℂ] A :=
  AlgEquiv.ofAlgHom (linHom a b c d h) (linHom d (-b) (-c) a (lin_det_inv h)) (linHom_comp h)
    (by
      have := linHom_comp (lin_det_inv h)
      simp only [neg_neg] at this
      exact this)

theorem linA_tA {a b c d : ℂ} (h : a * d - b * c = 1) : linA a b c d h tA = a • tA + b • dA := by
  simp [linA, linHom]

theorem linA_dA {a b c d : ℂ} (h : a * d - b * c = 1) : linA a b c d h dA = c • tA + d • dA := by
  simp [linA, linHom]

/-- Its action on leading forms at `(1,1)`. -/
def linP (a b c d : ℂ) : Pol →ₐ[ℂ] Pol := aeval ![C a * tP + C b * ξP, C c * tP + C d * ξP]

theorem linP_comp {a b c d : ℂ} (h : a * d - b * c = 1) :
    (linP d (-b) (-c) a).comp (linP a b c d) = AlgHom.id ℂ Pol := by
  have hC : C a * C d - C b * C c = (1 : Pol) := by
    rw [← map_mul, ← map_mul, ← map_sub, h, map_one]
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [linP, map_neg]; linear_combination (X 0 : Pol) * hC
  · simp [linP, map_neg]; linear_combination (X 1 : Pol) * hC

theorem linP_injective {a b c d : ℂ} (h : a * d - b * c = 1) : Function.Injective (linP a b c d) := by
  intro f g e
  have := congrArg (linP d (-b) (-c) a) e
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, linP_comp h] at this

theorem det_ne_zero_left {a b c d : ℂ} (h : a * d - b * c = 1) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra h'; push Not at h'; rw [h'.1, h'.2] at h; simp at h

theorem det_ne_zero_right {a b c d : ℂ} (h : a * d - b * c = 1) : c ≠ 0 ∨ d ≠ 0 := by
  by_contra h'; push Not at h'; rw [h'.1, h'.2] at h; simp at h

/-- Transport through a linear automorphism at `(1,1)`. -/
theorem transport_lin {a b c d : ℂ} (h : a * d - b * c = 1) (κ : 𝒟ˣ) {L L' : Rt} (hL : L ≠ 0)
    (hL' : ιR L' = κ * extAut (linA a b c d h) (ιR L) * (κ⁻¹ : 𝒟ˣ)) {f : Pol}
    (hf : ιP f = ℓR 1 1 L) :
    L' ≠ 0 ∧ vR 1 1 L' = vR 1 1 L ∧ ℓR 1 1 L' = ιP (linP a b c d f) := by
  obtain ⟨v1, s1⟩ := sA_of_coeffs (σ := 1) (x := linA a b c d h tA) le_rfl
    (by rw [linA_tA]; exact coeffs_jA_lin a b) (hom_lin a b) (lin_ne_zero (det_ne_zero_left h))
  obtain ⟨v2, s2⟩ := sA_of_coeffs (σ := 1) (x := linA a b c d h dA) le_rfl
    (by rw [linA_dA]; exact coeffs_jA_lin c d) (hom_lin c d) (lin_ne_zero (det_ne_zero_right h))
  exact transport le_rfl _ _ (linP_injective h) (by exact_mod_cast v1)
    (by rw [s1]; simp [linP]) (by exact_mod_cast v2) (by rw [s2]; simp [linP]) κ hL hL' hf

theorem vD_lin {a b c d : ℂ} (h : a * d - b * c = 1) {z : 𝒟} (hz : z ≠ 0) :
    vD 1 1 (extAut (linA a b c d h) z) = vD 1 1 z := by
  obtain ⟨v1, s1⟩ := sA_of_coeffs (σ := 1) (x := linA a b c d h tA) le_rfl
    (by rw [linA_tA]; exact coeffs_jA_lin a b) (hom_lin a b) (lin_ne_zero (det_ne_zero_left h))
  obtain ⟨v2, s2⟩ := sA_of_coeffs (σ := 1) (x := linA a b c d h dA) le_rfl
    (by rw [linA_dA]; exact coeffs_jA_lin c d) (hom_lin c d) (lin_ne_zero (det_ne_zero_right h))
  exact aut_D le_rfl _ _ (linP_injective h) (by exact_mod_cast v1)
    (by rw [s1]; simp [linP]) (by exact_mod_cast v2) (by rw [s2]; simp [linP]) hz

/-! ## The shear `∂ ↦ ∂ − β t^k` -/

theorem sh_comm (β : ℂ) (k : ℕ) : (dA - β • tA ^ k) * tA - tA * (dA - β • tA ^ k) = 1 := by
  rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← pow_succ']
  rw [← DC1.dA_mul_tA_sub]; abel

def shHom (β : ℂ) (k : ℕ) : A →ₐ[ℂ] A := weylHom tA (dA - β • tA ^ k) (sh_comm β k)

theorem shHom_comp (β : ℂ) (k : ℕ) : (shHom β k).comp (shHom (-β) k) = AlgHom.id ℂ A := by
  apply algHom_ext_A
  · simp [shHom]
  · simp only [AlgHom.comp_apply, shHom, weylHom_dA, map_sub, map_smul, map_pow, weylHom_tA,
      AlgHom.id_apply]
    module

def shA (β : ℂ) (k : ℕ) : A ≃ₐ[ℂ] A :=
  AlgEquiv.ofAlgHom (shHom β k) (shHom (-β) k) (shHom_comp β k)
    (by have := shHom_comp (-β) k; rwa [neg_neg] at this)

theorem shA_tA (β : ℂ) (k : ℕ) : shA β k tA = tA := by simp [shA, shHom]

theorem shA_dA (β : ℂ) (k : ℕ) : shA β k dA = dA - β • tA ^ k := by simp [shA, shHom]

def shP (β : ℂ) (k : ℕ) : Pol →ₐ[ℂ] Pol := aeval ![tP, ξP - C β * tP ^ k]

theorem shP_comp (β : ℂ) (k : ℕ) : (shP (-β) k).comp (shP β k) = AlgHom.id ℂ Pol := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [shP]
  · simp [shP, map_neg]

theorem shP_injective (β : ℂ) (k : ℕ) : Function.Injective (shP β k) := by
  intro f g e
  have := congrArg (shP (-β) k) e
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, shP_comp β k] at this

theorem coeffs_jA_tA : coeffs (jA tA) = ιP tP := by rw [jA_tA, coeffs_tR, ιP_tP]

theorem coeffs_jA_sh (β : ℂ) (k : ℕ) : coeffs (jA (dA - β • tA ^ k)) = ιP (ξP - C β * tP ^ k) := by
  rw [map_sub, coeffs_sub, Algebra.smul_def, map_mul, map_pow, jA_algebraMap, jA_tA, jA_dA, tR,
    ← map_pow, ← map_mul, coeffs_ncR, coeffs_dR, Polynomial.monomial_one_one_eq_X]
  simp only [map_sub, map_mul, map_pow, ιP_C, ιP_tP, ιP_ξP, Polynomial.C_mul, Polynomial.C_pow]

theorem hom_tP (k : ℕ) : IsWeightedHomogeneous (wt 1 k) tP 1 := by
  have := isWeightedHomogeneous_X ℂ (wt 1 k) 0; simpa [wt] using this

theorem hom_sh (β : ℂ) (k : ℕ) : IsWeightedHomogeneous (wt 1 k) (ξP - C β * tP ^ k) k := by
  apply IsWeightedHomogeneous.sub
  · have := isWeightedHomogeneous_X ℂ (wt 1 k) 1; simpa [wt] using this
  · have := (isWeightedHomogeneous_C (wt 1 k) β).mul ((hom_tP k).pow k)
    simpa using this

theorem sh_ne_zero (β : ℂ) (k : ℕ) : ξP - C β * tP ^ k ≠ 0 := by
  intro h0
  have h2 := congrArg (fun f => (ιP f).coeff 1) h0
  rw [map_sub, map_mul, map_pow, ιP_C, ιP_tP, ιP_ξP, map_zero, Polynomial.coeff_sub,
    Polynomial.coeff_X_one, ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.coeff_C,
    if_neg one_ne_zero, sub_zero, Polynomial.coeff_zero] at h2
  exact one_ne_zero h2

theorem tP_ne_zero' : (tP : Pol) ≠ 0 := X_ne_zero 0

/-- Transport through the shear at `(1,k)`. -/
theorem transport_sh (β : ℂ) {k : ℕ} (κ : 𝒟ˣ) {L L' : Rt} (hL : L ≠ 0)
    (hL' : ιR L' = κ * extAut (shA β k) (ιR L) * (κ⁻¹ : 𝒟ˣ)) {f : Pol}
    (hf : ιP f = ℓR 1 k L) :
    L' ≠ 0 ∧ vR 1 k L' = vR 1 k L ∧ ℓR 1 k L' = ιP (shP β k f) := by
  obtain ⟨v1, s1⟩ := sA_of_coeffs (σ := k) (x := shA β k tA) le_rfl
    (by rw [shA_tA]; exact coeffs_jA_tA) (hom_tP k) tP_ne_zero'
  obtain ⟨v2, s2⟩ := sA_of_coeffs (σ := k) (x := shA β k dA) le_rfl
    (by rw [shA_dA]; exact coeffs_jA_sh β k) (hom_sh β k) (sh_ne_zero β k)
  exact transport le_rfl _ _ (shP_injective β k) (by exact_mod_cast v1)
    (by rw [s1]; simp [shP]) (by exact_mod_cast v2) (by rw [s2]; simp [shP]) κ hL hL' hf

theorem vD_sh (β : ℂ) (k : ℕ) {z : 𝒟} (hz : z ≠ 0) :
    vD 1 k (extAut (shA β k) z) = vD 1 k z := by
  obtain ⟨v1, s1⟩ := sA_of_coeffs (σ := k) (x := shA β k tA) le_rfl
    (by rw [shA_tA]; exact coeffs_jA_tA) (hom_tP k) tP_ne_zero'
  obtain ⟨v2, s2⟩ := sA_of_coeffs (σ := k) (x := shA β k dA) le_rfl
    (by rw [shA_dA]; exact coeffs_jA_sh β k) (hom_sh β k) (sh_ne_zero β k)
  exact aut_D le_rfl _ _ (shP_injective β k) (by exact_mod_cast v1)
    (by rw [s1]; simp [shP]) (by exact_mod_cast v2) (by rw [s2]; simp [shP]) hz

end DC1.GGV
