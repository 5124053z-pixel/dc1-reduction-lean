import DC1.H1B.Pull
import DC1.H1.Poly
import DC1.H1.Defs

/-!
# The data of Steps 1–3 of `roots:thm:A` that live in `ℂ(x)`

With `σ = σ₀ ∏ (x - c)^{M_c}`, `k = gcd(a, M_c)`, `ℓ = a/k` is the degree `[ℂ(x, ϖ) : ℂ(x)]`
(`ϖ = σ^{1/a}`) of `roots:ssec:multi`, and `ρ = ∏ (x - c)^{M_c/k}` satisfies `σ = σ₀ ρ^k`, so
`ϖ^ℓ = σ₀^{1/k} ρ`. The function `z = G^ℓ/ρ` is `ξ^ℓ` up to a constant (`ξ = G/ϖ`), and
`z'/z = ℓ/G` (`roots:prop:z`(3), with `d = 1`). `ω = -r/(aσ) + (a-1)σ'/(2aσ)` is the logarithmic
derivative of the gauge `g` (`roots:prop:z`(4); `r` = coefficient of `∂^{a-1}` in `T`).

* `ell_two_le` : `ℓ ≥ 2` when `σ` has at least two roots (Lemma `roots:lem:onerat`).
* `dKt_zfun` : `z' = z ℓ / G`, in particular `z' ≠ 0`.
-/

noncomputable section

namespace DC1.H1B

open DC1 DC1.H1Poly Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

/-- `k = gcd(a, M_c)`. -/
def kk (σ : ℂ[X]) (a : ℕ) : ℕ := Nat.gcd a (σ.roots.toFinset.gcd fun c => rootMultiplicity c σ)

/-- `ℓ = a / k`. -/
def ell (σ : ℂ[X]) (a : ℕ) : ℕ := a / kk σ a

/-- `ρ = ∏ (x - c)^{M_c / k}`. -/
def rho (σ : ℂ[X]) (a : ℕ) : ℂ[X] :=
  ∏ c ∈ σ.roots.toFinset, (X - C c) ^ (rootMultiplicity c σ / kk σ a)

/-- `z = G^ℓ / ρ`. -/
def zfun (G σ : ℂ[X]) (a : ℕ) : Kt := ι G ^ ell σ a / ι (rho σ a)

/-- The logarithmic derivative of the gauge of Step 2. -/
def omegaG (T : Rt) (σ : ℂ[X]) (a : ℕ) : Kt :=
  -(coeffs T).coeff (a - 1) / ((a : Kt) * ι σ) + ((a : Kt) - 1) / (2 * a) * (ι (derivative σ) / ι σ)

variable {σ G : ℂ[X]} {a : ℕ}

theorem kk_dvd_a : kk σ a ∣ a := Nat.gcd_dvd_left _ _

theorem kk_dvd_mult {c : ℂ} (hc : c ∈ σ.roots.toFinset) : kk σ a ∣ rootMultiplicity c σ :=
  (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd hc)

theorem kk_pos (ha : 0 < a) : 0 < kk σ a := Nat.gcd_pos_of_pos_left _ ha

theorem kk_mul_ell : kk σ a * ell σ a = a := Nat.mul_div_cancel' kk_dvd_a

theorem ell_pos (ha : 0 < a) : 0 < ell σ a := by
  have := kk_mul_ell (σ := σ) (a := a)
  rcases Nat.eq_zero_or_pos (ell σ a) with h | h
  · rw [h, mul_zero] at this; omega
  · exact h

theorem rho_ne_zero : rho σ a ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun c _ => pow_ne_zero _ (X_sub_C_ne_zero c)

theorem sigma_eq (hσ : σ ≠ 0) : σ = C σ.leadingCoeff * rho σ a ^ kk σ a := by
  classical
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := σ) IsAlgClosed.card_roots_eq_natDegree]
  congr 1
  rw [Finset.prod_multiset_map_count, rho, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun c hc => ?_
  rw [← pow_mul, count_roots, Nat.div_mul_cancel (kk_dvd_mult hc)]

/-- `ℓ (ρ G' - ρ) = ρ' G`. -/
theorem rho_rel (ha : 0 < a) (hσ : σ ≠ 0) (hG : LemGEq σ G a) :
    C (ell σ a : ℂ) * (rho σ a * derivative G - rho σ a) = derivative (rho σ a) * G := by
  have hk := kk_pos (σ := σ) ha
  have hσe := sigma_eq (a := a) hσ
  have hlc : σ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hσ
  have hka : (a : ℂ) = kk σ a * ell σ a := by exact_mod_cast (kk_mul_ell (σ := σ) (a := a)).symm
  unfold LemGEq at hG
  rw [hσe, derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow] at hG
  obtain ⟨k₁, hk₁⟩ : ∃ k₁, kk σ a = k₁ + 1 := ⟨kk σ a - 1, by omega⟩
  rw [hk₁, Nat.add_sub_cancel, pow_succ] at hG
  have hne : C σ.leadingCoeff * rho σ a ^ k₁ * C ((k₁ + 1 : ℕ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by simpa using hlc) (pow_ne_zero _ rho_ne_zero))
      (by simp only [ne_eq, C_eq_zero]; exact_mod_cast Nat.succ_ne_zero k₁)
  apply mul_left_cancel₀ hne
  rw [hk₁] at hka
  have : C (a : ℂ) = C ((k₁ + 1 : ℕ) : ℂ) * C (ell σ a : ℂ) := by rw [← C_mul, hka]
  rw [this] at hG
  linear_combination hG

theorem G_ne_zero' (ha : 0 < a) (hσ : σ ≠ 0) (hG : LemGEq σ G a) : G ≠ 0 :=
  H1Poly.G_ne_zero ha.ne' hσ hG

/-- `z' = z ℓ / G`. -/
theorem dKt_zfun (ha : 0 < a) (hσ : σ ≠ 0) (hG : LemGEq σ G a) :
    dKt (zfun G σ a) = zfun G σ a * (ell σ a : Kt) / ι G := by
  have hG0 : ι G ≠ 0 := Found.algebraMap_ne_zero (G_ne_zero' ha hσ hG)
  have hρ0 : ι (rho σ a) ≠ 0 := Found.algebraMap_ne_zero rho_ne_zero
  have hrel := congrArg ι (rho_rel ha hσ hG)
  simp only [map_mul, map_sub, show ι (C (ell σ a : ℂ)) = (ell σ a : Kt) by simp] at hrel
  rw [zfun, Derivation.leibniz_div, Derivation.leibniz_pow, dKt_poly, dKt_poly]
  simp only [smul_eq_mul, nsmul_eq_mul]
  obtain ⟨ℓ₁, hℓ₁⟩ : ∃ ℓ₁, ell σ a = ℓ₁ + 1 := ⟨ell σ a - 1, by have := ell_pos (σ := σ) ha; omega⟩
  rw [hℓ₁] at hrel ⊢
  rw [Nat.add_sub_cancel]
  field_simp
  push_cast at hrel ⊢
  linear_combination ι G * ι G ^ ℓ₁ * hrel

theorem zfun_ne_zero (ha : 0 < a) (hσ : σ ≠ 0) (hG : LemGEq σ G a) : zfun G σ a ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (Found.algebraMap_ne_zero (G_ne_zero' ha hσ hG)))
    (Found.algebraMap_ne_zero rho_ne_zero)

theorem dKt_zfun_ne_zero (ha : 0 < a) (hσ : σ ≠ 0) (hG : LemGEq σ G a) :
    dKt (zfun G σ a) ≠ 0 := by
  rw [dKt_zfun ha hσ hG]
  refine div_ne_zero (mul_ne_zero (zfun_ne_zero ha hσ hG) ?_)
    (Found.algebraMap_ne_zero (G_ne_zero' ha hσ hG))
  exact_mod_cast (ell_pos (σ := σ) ha).ne'

/-! ## `ℓ ≥ 2` (Lemma `roots:lem:onerat`) -/

/-- If `ρ N' - ρ' N = ρ` with `deg N < deg ρ`, then `deg N = 1`. -/
theorem natDegree_eq_one_of_wronsk {ρ N : ℂ[X]} (hρ : 1 ≤ ρ.natDegree) (hN : N ≠ 0)
    (hlt : N.natDegree < ρ.natDegree)
    (h : ρ * derivative N - derivative ρ * N = ρ) : N.natDegree = 1 := by
  set D := ρ.natDegree
  set m := N.natDegree
  have hρ0 : ρ ≠ 0 := by rintro rfl; simp [D] at hρ
  have lρ : ρ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hρ0
  have lN : N.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hN
  rcases Nat.lt_or_ge m 1 with hm | hm
  · -- `N` constant
    have hm0 : m = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hm0, derivative_C, mul_zero, zero_sub] at h
    have hd : (derivative ρ * C (N.coeff 0)).natDegree < D := by
      refine lt_of_le_of_lt (natDegree_mul_le) ?_
      rw [natDegree_C, add_zero]
      exact lt_of_le_of_lt (natDegree_derivative_le ρ) (by omega)
    have := congrArg natDegree h
    rw [natDegree_neg] at this
    omega
  rcases Nat.lt_or_ge 1 m with hm2 | hm2
  · exfalso
    have hc := congrArg (fun p : ℂ[X] => p.coeff (D + (m - 1))) h
    simp only [coeff_sub] at hc
    have h1 : (ρ * derivative N).coeff (D + (m - 1)) = ρ.leadingCoeff * (N.leadingCoeff * m) := by
      rw [coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_derivative_le N |>.trans (by omega)),
        coeff_derivative, Nat.sub_add_cancel hm]
      rw [show ((m - 1 : ℕ) : ℂ) + 1 = m by rw [Nat.cast_sub hm]; push_cast; ring]
      rfl
    have h2 : (derivative ρ * N).coeff (D + (m - 1)) = ρ.leadingCoeff * D * N.leadingCoeff := by
      rw [show D + (m - 1) = (D - 1) + m by omega,
        coeff_mul_add_eq_of_natDegree_le ((natDegree_derivative_le ρ).trans (by omega)) le_rfl,
        coeff_derivative, Nat.sub_add_cancel hρ]
      rw [show ((D - 1 : ℕ) : ℂ) + 1 = D by rw [Nat.cast_sub hρ]; push_cast; ring]
      simp only [leadingCoeff]
      ring
    have h3 : ρ.coeff (D + (m - 1)) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h1, h2, h3] at hc
    have hmD : (m : ℂ) - D ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast (show m ≠ D by omega)
    have : ρ.leadingCoeff * N.leadingCoeff * ((m : ℂ) - D) = 0 := by linear_combination hc
    exact mul_ne_zero (mul_ne_zero lρ lN) hmD this
  · omega

theorem ell_two_le {e : ℕ} (ha : 0 < a) (hσdeg : σ.natDegree = a * (e + 1)) (he : 1 ≤ e)
    (hG : LemGEq σ G a) (h2 : 2 ≤ nRoots σ) : 2 ≤ ell σ a := by
  classical
  have hσ : σ ≠ 0 := by
    rintro rfl; simp at hσdeg; rcases hσdeg with h | h <;> omega
  have hℓ := ell_pos (σ := σ) ha
  by_contra hcon
  have hℓ1 : ell σ a = 1 := by omega
  set ρ := rho σ a
  have hrel := rho_rel ha hσ hG
  rw [hℓ1, Nat.cast_one, C_1, one_mul] at hrel
  have hk : kk σ a = a := by
    have := kk_mul_ell (σ := σ) (a := a); rw [hℓ1, mul_one] at this; exact this
  have hσe := sigma_eq (a := a) hσ
  rw [hk] at hσe
  have hlc : σ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hσ
  have hD : ρ.natDegree = e + 1 := by
    have := congrArg natDegree hσe
    rw [natDegree_C_mul hlc, natDegree_pow, hσdeg] at this
    exact (Nat.eq_of_mul_eq_mul_left ha this).symm
  have hdegG : G.natDegree ≤ e + 1 := by
    rcases natDegree_of_lemG ha.ne' (by rw [hσdeg]; nlinarith) hG with h | h
    · omega
    · rw [hσdeg] at h; have := Nat.eq_of_mul_eq_mul_left ha h; omega
  have hρ0 : ρ ≠ 0 := rho_ne_zero
  have lρ : ρ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hρ0
  set N := G - C (G.coeff (e + 1) / ρ.leadingCoeff) * ρ
  have hNrel : ρ * derivative N - derivative ρ * N = ρ := by
    simp only [N, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add]
    linear_combination hrel
  have hN0 : N ≠ 0 := by
    intro h0; rw [h0] at hNrel; simp at hNrel; exact hρ0 hNrel.symm
  have hNlt : N.natDegree < ρ.natDegree := by
    rw [hD]
    have hle : N.natDegree ≤ e + 1 := by
      refine (natDegree_sub_le _ _).trans (max_le hdegG ?_)
      exact (natDegree_C_mul_le _ _).trans hD.le
    have hc : N.coeff (e + 1) = 0 := by
      simp only [N, coeff_sub, coeff_C_mul]
      rw [show ρ.coeff (e + 1) = ρ.leadingCoeff by rw [leadingCoeff, hD]]
      field_simp
      ring
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso; rw [← h] at hc; exact hN0 (leadingCoeff_eq_zero.1 hc)
  have hN1 := natDegree_eq_one_of_wronsk (by omega) hN0 hNlt hNrel
  -- every root of `σ` is a root of `N`
  have hsub : σ.roots.toFinset ⊆ N.roots.toFinset := by
    intro c hc
    rw [Multiset.mem_toFinset, mem_roots hσ] at hc
    rw [Multiset.mem_toFinset, mem_roots hN0]
    have hGc : G.IsRoot c := root_of_lemG ha.ne' (by rw [hσdeg]; positivity) hG hc
    have hρc : ρ.IsRoot c := by
      have := hc; rw [IsRoot.def, hσe, eval_mul, eval_C, eval_pow] at this
      exact pow_eq_zero_iff (by omega) |>.1 ((mul_eq_zero.1 this).resolve_left hlc)
    simp only [N, IsRoot.def, eval_sub, eval_mul, eval_C] at hGc hρc ⊢
    rw [hGc, hρc, mul_zero, sub_zero]
  have := Finset.card_le_card hsub
  have h3 : N.roots.toFinset.card ≤ 1 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' N).trans hN1.le)
  unfold nRoots at h2
  omega

end DC1.H1B
