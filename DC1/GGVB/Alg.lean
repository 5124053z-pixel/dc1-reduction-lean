import DC1.Poisson.Basic

/-!
# GGVB: the polynomial algebra of GGV Lemma 6.4 (`alg1k`, `DC1/GGV/PLAN.md` §E)

`σ > ρ ≥ 1`, `F` homogeneous of weight `ρ + σ` with `{f, F} = f`, `f` homogeneous and not a
monomial ⇒ `σ = kρ` and `f = c t^e (ξ + β t^k)^J`, `β ≠ 0`, `J ≥ 1`.
Proof: `F = c tξ + d t^{k+1}` (weights); `D = {·, F}` is a derivation with eigenvectors `t`
(`-c`) and `u = ξ + (d/c) t^k` (`c`); a solution of `D h = h` vanishes once its coefficient at
the point `(e, J)` (top `ξ`-degree of `f`) does (`uniq`, via the top `ξ`-degree of `h`).
-/

set_option maxHeartbeats 400000

noncomputable section

namespace DC1.GGVB

open MvPolynomial DC1.Poisson

/-- The exponent `t^i ξ^j`. -/
def mo (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

theorem mo_eta (m : Fin 2 →₀ ℕ) : mo (m 0) (m 1) = m := by
  ext x; fin_cases x <;> simp [mo]

theorem mo_apply0 (i j : ℕ) : mo i j 0 = i := by simp [mo]
theorem mo_apply1 (i j : ℕ) : mo i j 1 = j := by simp [mo]

theorem pb_mul_left (a b F : Pol) : pb (a * b) F = pb a F * b + a * pb b F := by
  simp only [pb, Derivation.leibniz, smul_eq_mul]; ring

theorem pb_sub_left (a b F : Pol) : pb (a - b) F = pb a F - pb b F := by
  simp only [pb, map_sub]; ring

theorem pb_C_left (a : ℂ) (F : Pol) : pb (C a) F = 0 := by
  simp [pb]

theorem pb_pow_eig {a F : Pol} {l : ℂ} (h : pb a F = C l * a) (j : ℕ) :
    pb (a ^ j) F = C ((j : ℂ) * l) * a ^ j := by
  induction j with
  | zero => simp [pb]
  | succ j ih =>
    rw [pow_succ, pb_mul_left, ih, h]
    simp only [Nat.cast_succ, map_mul, map_add, map_natCast, map_one]; ring

/-- `{h, c tξ + d t^{k+1}}`. -/
theorem pb_F (h : Pol) (c d : ℂ) (k : ℕ) :
    pb h (C c * (X 0 * X 1) + C d * X 0 ^ (k + 1)) =
      C c * (X 1 * pderiv 1 h - X 0 * pderiv 0 h) + C (d * (k + 1)) * (X 0 ^ k * pderiv 1 h) := by
  simp [pb, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  ring

theorem coeff_pderiv1_top {h : Pol} {J : ℕ} (hmax : ∀ m', h.coeff m' ≠ 0 → m' 1 ≤ J)
    (m' : Fin 2 →₀ ℕ) (hm' : J ≤ m' 1) : (pderiv 1 h).coeff m' = 0 := by
  have e1 := coeff_X_mul m' 1 (pderiv 1 h)
  rw [coeff_X_mul_pderiv] at e1
  have hz : h.coeff (Finsupp.single 1 1 + m') = 0 := by
    by_contra hc
    have := hmax _ hc
    simp at this; omega
  rw [hz, mul_zero] at e1
  exact e1.symm

/-- At a point of top `ξ`-degree, `{h, F} = h` forces `c (j - i) = 1`. -/
theorem top_eq {h : Pol} {c d : ℂ} {k : ℕ} (hh : pb h (C c * (X 0 * X 1) + C d * X 0 ^ (k + 1)) = h)
    {m : Fin 2 →₀ ℕ} (hm : h.coeff m ≠ 0) (hmax : ∀ m', h.coeff m' ≠ 0 → m' 1 ≤ m 1) :
    c * ((m 1 : ℂ) - m 0) = 1 := by
  have e := congrArg (fun G : Pol => G.coeff m) hh
  simp only [pb_F] at e
  have h0 : (X 0 ^ k * pderiv 1 h).coeff m = 0 := by
    rw [X_pow_eq_monomial, coeff_monomial_mul']
    split_ifs
    · rw [coeff_pderiv1_top hmax _ (by simp), mul_zero]
    · rfl
  rw [MvPolynomial.coeff_add, coeff_C_mul, coeff_C_mul, h0, mul_zero, add_zero, coeff_sub,
    coeff_X_mul_pderiv, coeff_X_mul_pderiv] at e
  have : (c * ((m 1 : ℂ) - m 0) - 1) * h.coeff m = 0 := by linear_combination e
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hm)

/-- A weight-`(ρ+σ)` polynomial, `σ > ρ ≥ 1`, is `c tξ + d t^{k+1}`, `k = σ/ρ`. -/
theorem F_shape {ρ σ : ℕ} (hρ : 1 ≤ ρ) (hρσ : ρ < σ) {F : Pol}
    (hF : IsWeightedHomogeneous (wt ρ σ) F (ρ + σ)) :
    F = C (F.coeff (mo 1 1)) * (X 0 * X 1) +
        C (F.coeff (Finsupp.single 0 (σ / ρ + 1))) * X 0 ^ (σ / ρ + 1) ∧
      (F.coeff (Finsupp.single 0 (σ / ρ + 1)) ≠ 0 → σ = σ / ρ * ρ) := by
  set k := σ / ρ with hk
  have hX01 : (X 0 * X 1 : Pol) = monomial (mo 1 1) 1 := by
    simp [mo, X, monomial_mul_monomial]
  constructor
  · ext m
    rw [MvPolynomial.coeff_add, coeff_C_mul, coeff_C_mul, hX01, X_pow_eq_monomial,
      coeff_monomial, coeff_monomial]
    by_cases hm : F.coeff m = 0
    · have h1 : mo 1 1 = m → F.coeff (mo 1 1) = 0 := fun e => e ▸ hm
      have h2 : Finsupp.single 0 (k + 1) = m → F.coeff (Finsupp.single 0 (k + 1)) = 0 :=
        fun e => e ▸ hm
      rw [hm]
      split_ifs with e1 e2 e2
      · rw [h1 e1, h2 e2]; simp
      · rw [h1 e1]; simp
      · rw [h2 e2]; simp
      · simp
    · have hw := hF hm
      rw [weight_wt] at hw
      rcases Nat.lt_or_ge (m 1) 2 with h | h
      · rcases (by omega : m 1 = 0 ∨ m 1 = 1) with h1 | h1
        · rw [h1, mul_zero, add_zero] at hw
          have hm0 : m 0 = k + 1 := by
            have : σ = ρ * (m 0 - 1) := by
              rcases Nat.lt_or_ge (m 0) 1 with h0 | h0
              · rw [show m 0 = 0 by omega] at hw; omega
              · rw [Nat.mul_sub, mul_one]; omega
            rw [hk, this, Nat.mul_div_cancel_left _ (by omega)]
            rcases Nat.lt_or_ge (m 0) 1 with h0 | h0
            · rw [show m 0 = 0 by omega] at hw; omega
            · omega
          have e : Finsupp.single 0 (k + 1) = m := by
            rw [← mo_eta m, hm0, h1]; simp [mo]
          have e' : mo 1 1 ≠ m := fun e1 => by
            have := congrArg (fun x => x 1) e1; simp [mo] at this; omega
          rw [if_neg e', if_pos e, e]; simp
        · rw [h1, mul_one] at hw
          have hm0 : m 0 = 1 := by
            have : ρ * m 0 = ρ * 1 := by omega
            exact Nat.eq_of_mul_eq_mul_left (by omega) this
          have e : mo 1 1 = m := by rw [← mo_eta m, hm0, h1]
          have e' : Finsupp.single 0 (k + 1) ≠ m := fun e1 => by
            have := congrArg (fun x => x 1) e1; simp at this; omega
          rw [if_pos e, if_neg e', e]; simp
      · exfalso; nlinarith
  · intro hne
    have hw := hF hne
    rw [weight_wt] at hw
    simp at hw
    have : ρ * k = σ := by
      have : ρ * k + ρ = ρ + σ := by rw [← hw]; ring
      omega
    rw [mul_comm]; exact this.symm

/-- Uniqueness: a solution of `{h, F} = h` of weight `n` vanishing at the point `m₀` with
`c (j₀ - i₀) = 1` is `0`. -/
theorem uniq {ρ σ : ℕ} (hρ : 1 ≤ ρ) {c d : ℂ} {k n : ℕ} {h : Pol}
    (hhom : IsWeightedHomogeneous (wt ρ σ) h n)
    (hh : pb h (C c * (X 0 * X 1) + C d * X 0 ^ (k + 1)) = h) {m₀ : Fin 2 →₀ ℕ}
    (hm₀ : c * ((m₀ 1 : ℂ) - m₀ 0) = 1) (hw : ρ * m₀ 0 + σ * m₀ 1 = n) (hz : h.coeff m₀ = 0) :
    h = 0 := by
  by_contra hne
  have hsupp : h.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hne
  obtain ⟨m, hmS, hmax⟩ := h.support.exists_max_image (fun m => m 1) hsupp
  have hm : h.coeff m ≠ 0 := mem_support_iff.mp hmS
  have ht := top_eq hh hm (fun m' hm' => hmax m' (mem_support_iff.mpr hm'))
  have hw' := hhom hm
  rw [weight_wt] at hw'
  have hc : c ≠ 0 := by rintro rfl; simp at hm₀
  have e1 : ((m 1 : ℂ) - m 0) = (m₀ 1 : ℂ) - m₀ 0 :=
    mul_left_cancel₀ hc (ht.trans hm₀.symm)
  have e2 : ((m 1 : ℤ) - m 0) = (m₀ 1 : ℤ) - m₀ 0 := by exact_mod_cast e1
  have e3 : ((ρ : ℤ) * m 0 + σ * m 1) = ρ * m₀ 0 + σ * m₀ 1 := by exact_mod_cast hw'.trans hw.symm
  have e4 : ((ρ : ℤ) + σ) * (m 0 - m₀ 0) = 0 := by linear_combination e3 - σ * e2
  have hρσ : ((ρ : ℤ) + σ) ≠ 0 := by omega
  have e5 := (mul_eq_zero.mp e4).resolve_left hρσ
  have : m = m₀ := by
    rw [← mo_eta m, ← mo_eta m₀]; congr 1 <;> omega
  exact hm (this ▸ hz)

theorem not_monomial {f : Pol} {u v : Fin 2 →₀ ℕ} (hu : u ∈ f.support) (hv : v ∈ f.support)
    (huv : u ≠ v) (s : Fin 2 →₀ ℕ) (a : ℂ) : f ≠ monomial s a := by
  rintro rfl
  have h1 := support_monomial_subset hu
  have h2 := support_monomial_subset hv
  rw [Finset.mem_singleton] at h1 h2
  exact huv (h1.trans h2.symm)

/-- `DC1.GGV.alg1k` (GGV Lemma 6.4, `σ > ρ ≥ 1`). -/
theorem alg1k' {ρ σ : ℕ} (hρ : 1 ≤ ρ) (hρσ : ρ < σ) {f F : Pol} {n : ℕ}
    (hf : IsWeightedHomogeneous (wt ρ σ) f n) (hF : IsWeightedHomogeneous (wt ρ σ) F (ρ + σ))
    (h : pb f F = f) {u v : Fin 2 →₀ ℕ} (hu : u ∈ f.support) (hv : v ∈ f.support) (huv : u ≠ v) :
    ∃ (k : ℕ) (c β : ℂ) (e J : ℕ), 1 ≤ k ∧ σ = k * ρ ∧ c ≠ 0 ∧ β ≠ 0 ∧ 1 ≤ J ∧
      f = C c * tP ^ e * (ξP + C β * tP ^ k) ^ J := by
  obtain ⟨hFe, hkd⟩ := F_shape hρ hρσ hF
  set c := F.coeff (mo 1 1)
  set d := F.coeff (Finsupp.single 0 (σ / ρ + 1))
  set k := σ / ρ with hk
  have hk1 : 1 ≤ k := Nat.div_pos hρσ.le (by omega)
  rw [hFe] at h
  set F' : Pol := C c * (X 0 * X 1) + C d * X 0 ^ (k + 1) with hF'
  have hsupp : f.support.Nonempty := ⟨u, hu⟩
  obtain ⟨m, hmS, hmax⟩ := f.support.exists_max_image (fun m => m 1) hsupp
  have hm : f.coeff m ≠ 0 := mem_support_iff.mp hmS
  have ht := top_eq h hm (fun m' hm' => hmax m' (mem_support_iff.mpr hm'))
  have hc : c ≠ 0 := by rintro hc; rw [hc, zero_mul] at ht; exact zero_ne_one ht
  set e := m 0
  set J := m 1
  set a := f.coeff m
  set β := d / c with hβ
  set w : Pol := X 1 + C β * X 0 ^ k with hw
  -- eigenvectors of `{·, F'}`
  have hpt : pb (X 0) F' = C (-c) * X 0 := by
    rw [hF', pb_F]; simp [pderiv_X]
  have hp0 : X 0 * pderiv 0 (X 0 ^ k : Pol) = C (k : ℂ) * X 0 ^ k := by
    rw [mul_pderiv_pow]; simp
  have hcb : C c * C β = (C d : Pol) := by rw [← map_mul, hβ, mul_div_cancel₀ _ hc]
  have hpw : pb w F' = C c * w := by
    rw [hF', pb_F, hw]
    have e1 : pderiv 1 (X 1 + C β * X 0 ^ k : Pol) = 1 := by
      simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
    have e2 : X 0 * pderiv 0 (X 1 + C β * X 0 ^ k : Pol) = C β * (C (k : ℂ) * X 0 ^ k) := by
      rw [← hp0]; simp [Derivation.leibniz, pderiv_X]; ring
    rw [e1, e2]
    simp only [map_mul, map_add, map_natCast, map_one]
    linear_combination (-((k : Pol)) * X 0 ^ k - X 0 ^ k) * hcb
  set g : Pol := C a * X 0 ^ e * w ^ J with hg
  have hcJ : (C (c * ((J : ℂ) - e)) : Pol) = 1 := by rw [ht, map_one]
  have hpg : pb g F' = g := by
    rw [hg, pb_mul_left, pb_mul_left, pb_C_left, pb_pow_eig hpt, pb_pow_eig hpw]
    simp only [map_mul, map_neg, map_sub, map_natCast] at hcJ ⊢
    linear_combination (C a * X 0 ^ e * w ^ J) * hcJ
  -- homogeneity of `g`
  have hwh : IsWeightedHomogeneous (wt ρ σ) w σ := by
    have hX1 : IsWeightedHomogeneous (wt ρ σ) (X 1 : Pol) σ := by
      have := isWeightedHomogeneous_X ℂ (wt ρ σ) 1; simpa [wt] using this
    by_cases hd : d = 0
    · have : β = 0 := by rw [hβ, hd, zero_div]
      rw [hw, this, map_zero, zero_mul, add_zero]; exact hX1
    · have hσ := hkd hd
      refine hX1.add ?_
      have := (isWeightedHomogeneous_C (wt ρ σ) β).mul ((isWeightedHomogeneous_X ℂ (wt ρ σ) 0).pow k)
      convert this using 1; simp [wt]; rw [hσ, mul_comm]
  have hgh : IsWeightedHomogeneous (wt ρ σ) g n := by
    have h1 := ((isWeightedHomogeneous_C (wt ρ σ) a).mul
      ((isWeightedHomogeneous_X ℂ (wt ρ σ) 0).pow e)).mul (hwh.pow J)
    have hwm := hf hm
    rw [weight_wt] at hwm
    convert h1 using 1; simp [wt]; rw [← hwm]; ring
  -- the coefficient of `g` at `m`
  have hgm : g.coeff m = a := by
    obtain ⟨z, hz⟩ := sub_dvd_pow_sub_pow w (X 1) J
    have hwX : w - X 1 = C β * X 0 ^ k := by rw [hw]; ring
    rw [hwX] at hz
    have eg : g = C a * X 0 ^ e * X 1 ^ J + C (a * β) * X 0 ^ (e + k) * z := by
      have : w ^ J = X 1 ^ J + C β * X 0 ^ k * z := by rw [← hz]; ring
      rw [hg, this, pow_add, map_mul]; ring
    have m1 : (C a * X 0 ^ e * X 1 ^ J : Pol) = monomial (mo e J) a := by
      simp [X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial, mo]
    have m2 : (C (a * β) * X 0 ^ (e + k) : Pol) = monomial (Finsupp.single 0 (e + k)) (a * β) := by
      rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
    have hm' : mo e J = m := mo_eta m
    rw [eg, m1, m2, MvPolynomial.coeff_add, coeff_monomial_mul', if_neg, add_zero, hm', coeff_monomial, if_pos rfl]
    rw [Finsupp.single_le_iff]; omega
  have hzero := uniq hρ (hhom := hf.sub hgh) (h := f - g)
    (by rw [pb_sub_left, h, hpg]) ht (by have := hf hm; rwa [weight_wt] at this)
    (by rw [coeff_sub, hgm, sub_self])
  have hfg : f = g := sub_eq_zero.mp hzero
  have hd : d ≠ 0 := by
    intro hd
    have : β = 0 := by rw [hβ, hd, zero_div]
    refine not_monomial hu hv huv (mo e J) a ?_
    rw [hfg, hg, hw, this, map_zero, zero_mul, add_zero]
    simp [X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial, mo]
  have hJ : 1 ≤ J := by
    by_contra hJ
    have hJ0 : J = 0 := by omega
    refine not_monomial hu hv huv (mo e 0) a ?_
    rw [hfg, hg, hJ0, pow_zero, mul_one]
    simp [X_pow_eq_monomial, C_mul_monomial, mo]
  exact ⟨k, a, β, e, J, hk1, hkd hd, hm, div_ne_zero hd hc, hJ, hfg⟩

/-! ## The mirror direction `ρ > σ` (swap `t ↔ ξ`) -/

/-- The swap `t ↔ ξ`. -/
abbrev sw : Fin 2 → Fin 2 := Equiv.swap (0 : Fin 2) 1

theorem sw_inj : Function.Injective sw := (Equiv.swap (0 : Fin 2) 1).injective

theorem mapDomain_sw_sw (m : Fin 2 →₀ ℕ) : (m.mapDomain sw).mapDomain sw = m := by
  rw [← Finsupp.mapDomain_comp]
  have : sw ∘ sw = id := by ext x; fin_cases x <;> rfl
  rw [this, Finsupp.mapDomain_id]

theorem coeff_rename_sw (p : Pol) (m : Fin 2 →₀ ℕ) :
    (rename sw p).coeff m = p.coeff (m.mapDomain sw) := by
  conv_lhs => rw [← mapDomain_sw_sw m]
  exact coeff_rename_mapDomain sw sw_inj p _

theorem rename_sw_sw (p : Pol) : rename sw (rename sw p) = p := by
  rw [rename_rename]
  have : sw ∘ sw = id := by ext x; fin_cases x <;> rfl
  rw [this, rename_id_apply]

theorem mapDomain_sw0 (m : Fin 2 →₀ ℕ) : (m.mapDomain sw) 0 = m 1 := by
  have := Finsupp.mapDomain_apply_of_injective sw_inj m 1
  simpa using this

theorem mapDomain_sw1 (m : Fin 2 →₀ ℕ) : (m.mapDomain sw) 1 = m 0 := by
  have := Finsupp.mapDomain_apply_of_injective sw_inj m 0
  simpa using this

theorem hom_rename_sw {ρ σ n : ℕ} {f : Pol} (hf : IsWeightedHomogeneous (wt ρ σ) f n) :
    IsWeightedHomogeneous (wt σ ρ) (rename sw f) n := by
  intro m hm
  rw [coeff_rename_sw] at hm
  have := hf hm
  rw [weight_wt, mapDomain_sw0, mapDomain_sw1] at this
  rw [weight_wt, ← this]; ring

theorem pderiv_rename_sw (i : Fin 2) (p : Pol) :
    pderiv i (rename sw p) = rename sw (pderiv (sw i) p) := by
  have := pderiv_rename sw_inj (sw i) p
  have hi : sw (sw i) = i := by fin_cases i <;> rfl
  rwa [hi] at this

theorem pb_rename_sw (f F : Pol) : pb (rename sw f) (rename sw F) = - rename sw (pb f F) := by
  simp only [pb, pderiv_rename_sw, map_sub, map_mul]
  have h0 : sw 0 = 1 := rfl
  have h1 : sw 1 = 0 := rfl
  rw [h0, h1]; ring

/-- `DC1.GGV.alg1k'` (GGV Lemma 6.4, `ρ > σ ≥ 1`). -/
theorem alg1k'' {ρ σ : ℕ} (hσ : 1 ≤ σ) (hσρ : σ < ρ) {f F : Pol} {n : ℕ}
    (hf : IsWeightedHomogeneous (wt ρ σ) f n) (hF : IsWeightedHomogeneous (wt ρ σ) F (ρ + σ))
    (h : pb f F = f) {u v : Fin 2 →₀ ℕ} (hu : u ∈ f.support) (hv : v ∈ f.support) (huv : u ≠ v) :
    ∃ (k : ℕ) (c β : ℂ) (e J : ℕ), 1 ≤ k ∧ ρ = k * σ ∧ c ≠ 0 ∧ β ≠ 0 ∧ 1 ≤ J ∧
      f = C c * ξP ^ e * (tP + C β * ξP ^ k) ^ J := by
  classical
  have hF' : IsWeightedHomogeneous (wt σ ρ) (-rename sw F) (σ + ρ) := by
    rw [add_comm]; exact (hom_rename_sw hF).neg
  have h' : pb (rename sw f) (-rename sw F) = rename sw f := by
    have : pb (rename sw f) (-rename sw F) = - pb (rename sw f) (rename sw F) := by
      simp only [pb, map_neg]; ring
    rw [this, pb_rename_sw, h, neg_neg]
  have mem : ∀ x ∈ f.support, x.mapDomain sw ∈ (rename sw f).support := fun x hx => by
    rw [support_rename_of_injective sw_inj]; exact Finset.mem_image_of_mem _ hx
  obtain ⟨k, c, β, e, J, hk, hρ, hc, hβ, hJ, hfe⟩ := alg1k' hσ hσρ (hom_rename_sw hf) hF' h'
    (mem u hu) (mem v hv) (fun e => huv (by rw [← mapDomain_sw_sw u, e, mapDomain_sw_sw]))
  refine ⟨k, c, β, e, J, hk, hρ, hc, hβ, hJ, ?_⟩
  have := congrArg (rename sw) hfe
  rw [rename_sw_sw] at this
  rw [this]
  simp [map_mul, map_pow, map_add, rename_X]

end DC1.GGVB
