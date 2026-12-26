import DC1.GGVB.Alg

/-!
# GGVB: direction `(1,1)` (`alg11`, replaces GGV Prop 2.4 / Thm 4.1 (1)–(3))

A linear substitution `S` of determinant `1` preserves `{ , }` (`pb_S`) and degrees; it brings
the quadratic form `F` to `κ tξ` or `κ ξ²` (`κ ≠ 0`). `κ ξ²` is impossible (top `t`-degree);
for `κ tξ` the solution `f` is a monomial `μ t^p ξ^q` with `κ (q - p) = 1`.
-/

set_option maxHeartbeats 400000

noncomputable section

namespace DC1.GGVB

open MvPolynomial DC1.Poisson

/-- The linear substitution `t ↦ a t + b ξ`, `ξ ↦ c t + d ξ`. -/
def S (a b c d : ℂ) : Pol →ₐ[ℂ] Pol := aeval ![C a * X 0 + C b * X 1, C c * X 0 + C d * X 1]

variable {a b c d : ℂ}

theorem S_X0 : S a b c d (X 0) = C a * X 0 + C b * X 1 := by simp [S]
theorem S_X1 : S a b c d (X 1) = C c * X 0 + C d * X 1 := by simp [S]
theorem S_C (r : ℂ) : S a b c d (C r) = C r := by simp [S]

theorem pderiv_S (f : Pol) :
    pderiv 0 (S a b c d f) = C a * S a b c d (pderiv 0 f) + C c * S a b c d (pderiv 1 f) ∧
    pderiv 1 (S a b c d f) = C b * S a b c d (pderiv 0 f) + C d * S a b c d (pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [S_C]
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨by rw [hp.1, hq.1]; ring, by rw [hp.2, hq.2]; ring⟩
  | mul_X p i ih =>
    fin_cases i
    · simp only [map_mul, Derivation.leibniz, smul_eq_mul, S_X0, pderiv_X]
      simp only [Fin.zero_eta, Fin.isValue, Pi.single_eq_same, ne_eq, zero_ne_one,
        not_false_eq_true, Pi.single_eq_of_ne, map_add, map_mul, map_one, map_zero, mul_zero,
        add_zero, mul_one, S_X0, Derivation.map_algebraMap, ih.1, ih.2, pderiv_X, pderiv_C]
      constructor <;> simp [pderiv_X] <;> ring
    · simp only [map_mul, Derivation.leibniz, smul_eq_mul, S_X1, pderiv_X]
      simp only [Fin.mk_one, Fin.isValue, map_add, map_mul, ih.1, ih.2]
      constructor <;> simp [pderiv_X, S_X0, S_X1] <;> ring

theorem pb_S (f G : Pol) :
    pb (S a b c d f) (S a b c d G) = C (a * d - b * c) * S a b c d (pb f G) := by
  simp only [pb, (pderiv_S f).1, (pderiv_S f).2, (pderiv_S G).1, (pderiv_S G).2, map_sub,
    map_mul]
  ring

theorem wt11 : wt 1 1 = (1 : Fin 2 → ℕ) := by ext i; fin_cases i <;> rfl

theorem hom_S {f : Pol} {n : ℕ} (hf : IsWeightedHomogeneous (wt 1 1) f n) :
    IsWeightedHomogeneous (wt 1 1) (S a b c d f) n := by
  rw [wt11] at hf ⊢
  have : (S a b c d f).IsHomogeneous (1 * n) := by
    apply IsHomogeneous.aeval hf
    intro i; fin_cases i
    · exact (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)
    · exact (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)
  rwa [one_mul] at this

theorem S_comp {a' b' c' d' : ℂ} (f : Pol) :
    S a b c d (S a' b' c' d' f) =
      S (a' * a + b' * c) (a' * b + b' * d) (c' * a + d' * c) (c' * b + d' * d) f := by
  rw [← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro i; fin_cases i
  · simp [S_X0, S_X1]; ring
  · simp [S_X0, S_X1]; ring

theorem S_id (f : Pol) : S 1 0 0 1 f = f := by
  rw [show S 1 0 0 1 = AlgHom.id ℂ Pol from ?_]
  · rfl
  apply MvPolynomial.algHom_ext
  intro i; fin_cases i <;> simp [S_X0, S_X1]

theorem S_inj (hdet : a * d - b * c = 1) {f : Pol} (h : S a b c d f = 0) : f = 0 := by
  have := congrArg (S d (-b) (-c) a) h
  rw [S_comp, map_zero] at this
  have e1 : a * d + b * -c = 1 := by linear_combination hdet
  have e2 : a * -b + b * a = 0 := by ring
  have e3 : c * d + d * -c = 0 := by ring
  have e4 : c * -b + d * a = 1 := by linear_combination hdet
  rw [e1, e2, e3, e4, S_id] at this
  exact this

/-- A form of degree 2. -/
theorem quad_shape {F : Pol} (hF : IsWeightedHomogeneous (wt 1 1) F 2) :
    F = C (F.coeff (Finsupp.single 0 2)) * X 0 ^ 2 + C (F.coeff (mo 1 1)) * (X 0 * X 1) +
      C (F.coeff (Finsupp.single 1 2)) * X 1 ^ 2 := by
  have hX01 : (X 0 * X 1 : Pol) = monomial (mo 1 1) 1 := by
    simp [mo, X, monomial_mul_monomial]
  ext m
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, hX01,
    X_pow_eq_monomial, X_pow_eq_monomial, coeff_monomial, coeff_monomial, coeff_monomial]
  have n1 : Finsupp.single (0 : Fin 2) 2 ≠ mo 1 1 := fun e => by
    have := congrArg (fun x => x 1) e; simp [mo] at this
  have n2 : Finsupp.single (1 : Fin 2) 2 ≠ mo 1 1 := fun e => by
    have := congrArg (fun x => x 0) e; simp [mo] at this
  have n3 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 2 := fun e => by
    have := congrArg (fun x => x 1) e; simp at this
  by_cases hm : F.coeff m = 0
  · rw [hm]
    split_ifs with e1 e2 e3 <;> subst_vars <;> simp_all
  · have hw := hF hm
    rw [weight_wt] at hw
    simp only [one_mul] at hw
    rcases (by omega : (m 0 = 2 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 2)) with
      ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have e : Finsupp.single 0 2 = m := by rw [← mo_eta m, h0, h1]; simp [mo]
      subst e; simp [n1, n3, n1.symm, n3.symm, n2, n2.symm]
    · have e : mo 1 1 = m := by rw [← mo_eta m, h0, h1]
      subst e; simp [n1, n3, n1.symm, n3.symm, n2, n2.symm]
    · have e : Finsupp.single 1 2 = m := by rw [← mo_eta m, h0, h1]; simp [mo]
      subst e; simp [n1, n3, n1.symm, n3.symm, n2, n2.symm]

theorem S_quad (α β γ : ℂ) :
    S a b c d (C α * X 0 ^ 2 + C β * (X 0 * X 1) + C γ * X 1 ^ 2) =
      C (α * a ^ 2 + β * a * c + γ * c ^ 2) * X 0 ^ 2 +
      C (2 * α * a * b + β * (a * d + b * c) + 2 * γ * c * d) * (X 0 * X 1) +
      C (α * b ^ 2 + β * b * d + γ * d ^ 2) * X 1 ^ 2 := by
  simp only [map_add, map_mul, map_pow, S_X0, S_X1, S_C]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

/-- `{f, κ tξ} = f` ⇒ `f` is a monomial `μ t^p ξ^q`, `p ≠ q`. -/
theorem mono_txi {κ : ℂ} {f : Pol} {n : ℕ} (hf : IsWeightedHomogeneous (wt 1 1) f n) (hf0 : f ≠ 0)
    (h : pb f (C κ * (X 0 * X 1)) = f) :
    ∃ (μ : ℂ) (p q : ℕ), μ ≠ 0 ∧ p ≠ q ∧ f = C μ * X 0 ^ p * X 1 ^ q := by
  have hF : (C κ * (X 0 * X 1) : Pol) = C κ * (X 0 * X 1) + C 0 * X 0 ^ (0 + 1) := by simp
  rw [hF] at h
  have hsupp : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hf0
  obtain ⟨m, hmS, hmax⟩ := f.support.exists_max_image (fun m => m 1) hsupp
  have hm : f.coeff m ≠ 0 := mem_support_iff.mp hmS
  have ht := top_eq h hm (fun m' hm' => hmax m' (mem_support_iff.mpr hm'))
  set g : Pol := C (f.coeff m) * X 0 ^ (m 0) * X 1 ^ (m 1) with hg
  have hpt : pb (X 0) (C κ * (X 0 * X 1) + C 0 * X 0 ^ (0 + 1)) = C (-κ) * X 0 := by
    rw [pb_F]; simp [pderiv_X]
  have hpx : pb (X 1) (C κ * (X 0 * X 1) + C 0 * X 0 ^ (0 + 1)) = C κ * X 1 := by
    rw [pb_F]; simp [pderiv_X]
  have hpg : pb g (C κ * (X 0 * X 1) + C 0 * X 0 ^ (0 + 1)) = g := by
    rw [hg, pb_mul_left, pb_mul_left, pb_C_left, pb_pow_eig hpt, pb_pow_eig hpx]
    have hcJ := ht
    have hcJ' : (C (κ * ((m 1 : ℂ) - m 0)) : Pol) = 1 := by rw [hcJ, map_one]
    simp only [map_mul, map_neg, map_sub, map_natCast] at hcJ' ⊢
    linear_combination (C (f.coeff m) * X 0 ^ (m 0) * X 1 ^ (m 1)) * hcJ'
  have hgm : g.coeff m = f.coeff m := by
    have : g = monomial (mo (m 0) (m 1)) (f.coeff m) := by
      simp [hg, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial, mo]
    rw [this, mo_eta, coeff_monomial, if_pos rfl]
  have hgh : IsWeightedHomogeneous (wt 1 1) g n := by
    have h1 := ((isWeightedHomogeneous_C (wt 1 1) (f.coeff m)).mul
      ((isWeightedHomogeneous_X ℂ (wt 1 1) 0).pow (m 0))).mul
      ((isWeightedHomogeneous_X ℂ (wt 1 1) 1).pow (m 1))
    have hwm := hf hm
    rw [weight_wt] at hwm
    convert h1 using 1; simp [wt]; rw [← hwm]; ring
  have hzero := uniq (ρ := 1) (σ := 1) le_rfl (hhom := hf.sub hgh) (h := f - g)
    (by rw [pb_sub_left, h, hpg]) ht (by have := hf hm; rwa [weight_wt] at this)
    (by rw [coeff_sub, hgm, sub_self])
  refine ⟨f.coeff m, m 0, m 1, hm, fun e => ?_, sub_eq_zero.mp hzero⟩
  rw [e, sub_self, mul_zero] at ht; exact zero_ne_one ht

/-- `{f, κ ξ²} = f`, `f ≠ 0` is impossible. -/
theorem no_xi2 {κ : ℂ} {f : Pol} (hf0 : f ≠ 0) (h : pb f (C κ * X 1 ^ 2) = f) : False := by
  have h' : pb (rename sw f) (C 0 * (X 0 * X 1) + C (-κ) * X 0 ^ (1 + 1)) = rename sw f := by
    have e : (C 0 * (X 0 * X 1) + C (-κ) * X 0 ^ (1 + 1) : Pol) = - rename sw (C κ * X 1 ^ 2) := by
      simp [rename_X]
    rw [e]
    have : pb (rename sw f) (-rename sw (C κ * X 1 ^ 2)) =
        - pb (rename sw f) (rename sw (C κ * X 1 ^ 2)) := by simp only [pb, map_neg]; ring
    rw [this, pb_rename_sw, h, neg_neg]
  have hne : rename sw f ≠ 0 := fun e => hf0 (by rw [← rename_sw_sw f, e, map_zero])
  have hsupp : (rename sw f).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hne
  obtain ⟨m, hmS, hmax⟩ := (rename sw f).support.exists_max_image (fun m => m 1) hsupp
  have ht := top_eq h' (mem_support_iff.mp hmS) (fun m' hm' => hmax m' (mem_support_iff.mpr hm'))
  rw [zero_mul] at ht; exact zero_ne_one ht

/-- `DC1.GGV.alg11`. -/
theorem alg11' {f F : Pol} {n : ℕ} (hf : IsWeightedHomogeneous (wt 1 1) f n) (hf0 : f ≠ 0)
    (hF : IsWeightedHomogeneous (wt 1 1) F 2) (h : pb f F = f) :
    ∃ (a b c d μ : ℂ) (p q : ℕ), a * d - b * c = 1 ∧ μ ≠ 0 ∧ p ≠ q ∧
      aeval ![C a * tP + C b * ξP, C c * tP + C d * ξP] f = C μ * tP ^ p * ξP ^ q := by
  have hFq := quad_shape hF
  set α := F.coeff (Finsupp.single 0 2)
  set β := F.coeff (mo 1 1)
  set γ := F.coeff (Finsupp.single 1 2)
  -- a root direction `(a, c)` of the form
  obtain ⟨a, c, hac, hroot⟩ : ∃ a c : ℂ, (a ≠ 0 ∨ c ≠ 0) ∧ α * a ^ 2 + β * a * c + γ * c ^ 2 = 0 := by
    by_cases hα : α = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by rw [hα]; ring⟩
    · obtain ⟨r, hr⟩ := exists_quadratic_eq_zero (b := β) (c := γ) hα (IsAlgClosed.exists_eq_mul_self _)
      exact ⟨r, 1, Or.inr one_ne_zero, by linear_combination hr⟩
  obtain ⟨b, d, hdet⟩ : ∃ b d : ℂ, a * d - b * c = 1 := by
    by_cases ha : a = 0
    · have hc := hac.resolve_left (not_not.mpr ha)
      exact ⟨-1 / c, 0, by rw [ha]; field_simp; ring⟩
    · exact ⟨0, 1 / a, by field_simp; ring⟩
  set f₁ := S a b c d f with hf₁
  set β' := 2 * α * a * b + β * (a * d + b * c) + 2 * γ * c * d
  set γ' := α * b ^ 2 + β * b * d + γ * d ^ 2
  have hF₁ : S a b c d F = C β' * (X 0 * X 1) + C γ' * X 1 ^ 2 := by
    rw [hFq, S_quad, hroot, map_zero, zero_mul, zero_add]
  have h₁ : pb f₁ (S a b c d F) = f₁ := by rw [hf₁, pb_S, hdet, map_one, one_mul, h]
  rw [hF₁] at h₁
  have hf₁0 : f₁ ≠ 0 := fun e => hf0 (S_inj hdet e)
  have hf₁h := hom_S (a := a) (b := b) (c := c) (d := d) hf
  by_cases hβ' : β' = 0
  · exfalso
    rw [hβ', map_zero, zero_mul, zero_add] at h₁
    exact no_xi2 hf₁0 h₁
  · set e := -γ' / β'
    have hF₂ : S 1 e 0 1 (C β' * (X 0 * X 1) + C γ' * X 1 ^ 2) = C β' * (X 0 * X 1) := by
      have : (C β' * (X 0 * X 1) + C γ' * X 1 ^ 2 : Pol) =
          C 0 * X 0 ^ 2 + C β' * (X 0 * X 1) + C γ' * X 1 ^ 2 := by simp
      rw [this, S_quad]
      have h3 : (0 * e ^ 2 + β' * e * 1 + γ' * 1 ^ 2) = 0 := by
        simp only [e]; field_simp; ring
      rw [h3]; simp
    have h₂ : pb (S 1 e 0 1 f₁) (C β' * (X 0 * X 1)) = S 1 e 0 1 f₁ := by
      rw [← hF₂, pb_S, h₁]; simp
    have hf₂0 : S 1 e 0 1 f₁ ≠ 0 := fun e' => hf₁0 (S_inj (by ring) e')
    obtain ⟨μ, p, q, hμ, hpq, hfe⟩ := mono_txi (hom_S hf₁h) hf₂0 h₂
    refine ⟨a * 1 + b * 0, a * e + b * 1, c * 1 + d * 0, c * e + d * 1, μ, p, q,
      by linear_combination hdet, hμ, hpq, ?_⟩
    rw [S_comp] at hfe
    exact hfe

end DC1.GGVB
