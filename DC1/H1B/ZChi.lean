import DC1.H1B.Chi
import DC1.H1D.Deriv

/-!
# `z ∘ χ = z` (node N3c of `Descent.lean`)

From the symbol identity `σ(χ) = σ · χ'^a` of `normal_form_symbol`:
* `G(χ) = G · χ'` (both solve `a σ(χ) F' - σ(χ)' F = a σ(χ) χ'`, agree to order `-(e+1)`,
  and the homogeneous equation has no nonzero solution of order `> -(e+1)`);
* `ρ(χ) = ρ · χ'^ℓ` (`ρ^k = σ / lc σ`, uniqueness of `k`-th roots with given constant term);
* hence `z(χ) = G(χ)^ℓ / ρ(χ) = z`.
-/

noncomputable section

namespace DC1.H1B

open DC1 DC1.HalfInt DC1.H1Band DC1.H1Poly Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

/-! ## Derivative calculus -/

theorem Dinf_add' (u v : LS) : Dinf (u + v) = Dinf u + Dinf v := by
  ext k; simp only [Dinf_coeff, HahnSeries.coeff_add]; ring

theorem Dinf_one' : Dinf (1 : LS) = 0 := by
  simpa using H1Skew.Dinf_C 1

theorem Dinf_C_mul (c : ℂ) (u : LS) : Dinf (HahnSeries.C c * u) = HahnSeries.C c * Dinf u := by
  rw [H1Skew.Dinf_mul, H1Skew.Dinf_C, zero_mul, zero_add]

theorem Dinf_eval₂ (u : LS) (p : ℂ[X]) :
    Dinf (p.eval₂ HahnSeries.C u) = (derivative p).eval₂ HahnSeries.C u * Dinf u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, Dinf_add', hp, hq, derivative_add, eval₂_add, add_mul]
  | monomial n c =>
    rw [eval₂_monomial, derivative_monomial, eval₂_monomial, Dinf_C_mul]
    cases n with
    | zero => simp [Dinf_one']
    | succ n =>
      rw [H1Skew.Dinf_pow, Nat.add_sub_cancel, map_mul, ← natCast_LS]
      push_cast
      ring

theorem Dinf_mem_ballLS {F : LS} {n : ℤ} (hF : F ∈ ballLS n) : Dinf F ∈ ballLS (n + 1) :=
  fun j hj => by rw [Dinf_coeff, hF (j - 1) (by omega), mul_zero, neg_zero]

theorem Dinf_coeff_succ (F : LS) (n : ℤ) : (Dinf F).coeff (n + 1) = -((n : ℂ) * F.coeff n) := by
  rw [Dinf_coeff, add_sub_cancel_right]

/-! ## `χ` on polynomials -/

variable {ζ : ℂ} {hζ0 : ζ ≠ 0} {m h : PowerSeries ℂ} {hm : PowerSeries.constantCoeff m = 1}

theorem scale_yinv (hζ0 : ζ ≠ 0) : scaleRing ζ hζ0 yinv = HahnSeries.C ζ⁻¹ * yinv := by
  ext n
  rw [scaleRing_apply, scaleLS_coeff, yinv, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    HahnSeries.coeff_single]
  split_ifs with hn
  · subst hn; simp [zpow_neg_one]
  · simp

theorem chiHom_yinv : chiHom ζ hζ0 m h hm yinv = H1NF.chiLS ζ h := by
  rw [chiHom, RingHom.comp_apply, scale_yinv, map_mul, H1Skew.compHom_apply,
    H1Skew.compHom_apply, H1Skew.compLS_C, H1Skew.compLS_yinv, H1NF.chiLS,
    ← HahnSeries.C_mul_eq_smul, yinv]

theorem chiHom_φinf (p : ℂ[X]) :
    chiHom ζ hζ0 m h hm (φinf p) = p.eval₂ HahnSeries.C (H1NF.chiLS ζ h) := by
  rw [φinf, coe_eval₂RingHom, hom_eval₂, chiHom_yinv]
  congr 1
  exact RingHom.ext fun c => chiHom_C ζ hζ0 m h hm c

theorem Dinf_chiLS (ζ : ℂ) (h : PowerSeries ℂ) :
    Dinf (H1NF.chiLS ζ h) = H1NF.chiDerLS ζ h := by
  rw [H1NF.chiLS, H1NF.chiDerLS, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul,
    Dinf_C_mul, Dinf_add', show (HahnSeries.single (-1 : ℤ) (1 : ℂ) : LS) = yinv from rfl,
    H1Skew.Dinf_yinv, H1Skew.one_add_Dinf_psLS]

theorem H1Skew.psLS_mem_ballLS (p : PowerSeries ℂ) : H1Skew.psLS p ∈ ballLS 0 :=
  fun _ hi => H1Skew.psLS_coeff_neg p hi

theorem chiDer_isU0 (hζ0 : ζ ≠ 0) (h : PowerSeries ℂ) :
    IsU0 (H1NF.chiDerLS ζ h) ∧ (H1NF.chiDerLS ζ h).coeff 0 = ζ⁻¹ := by
  have h2 : (HahnSeries.single (2 : ℤ) (1 : ℂ) : LS) * H1Skew.psLS (PowerSeries.derivative h) ∈
      ballLS 2 := by
    simpa using mul_mem_ballLS (single_mem_ballLS (le_refl (2 : ℤ)) 1)
      (H1Skew.psLS_mem_ballLS (PowerSeries.derivative h))
  have hb : (1 : LS) - HahnSeries.single (2 : ℤ) (1 : ℂ) * H1Skew.psLS (PowerSeries.derivative h) ∈
      ballLS 0 := (ballLS 0).sub_mem one_mem_ballLS (ballLS_mono (by norm_num) h2)
  have hc : H1NF.chiDerLS ζ h = HahnSeries.C ζ⁻¹ *
      (1 - HahnSeries.single (2 : ℤ) (1 : ℂ) * H1Skew.psLS (PowerSeries.derivative h)) := by
    rw [H1NF.chiDerLS, HahnSeries.C_mul_eq_smul]
  have hc0 : (H1NF.chiDerLS ζ h).coeff 0 = ζ⁻¹ := by
    rw [hc, C_mul_coeff, HahnSeries.coeff_sub, h2 0 (by norm_num), sub_zero,
      HahnSeries.coeff_one, if_pos rfl, mul_one]
  refine ⟨⟨by rw [hc]; exact C_mul_mem_ballLS _ hb, by rw [hc0]; exact inv_ne_zero hζ0⟩, hc0⟩

theorem chiHom_mem_ballLS {f : LS} {k : ℤ} (hf : f ∈ ballLS k) :
    chiHom ζ hζ0 m h hm f ∈ ballLS k := fun j hj => by
  rw [chiHom_coeff_le (ballLS_mono hj.le hf), hf j hj, mul_zero]

theorem φinf_mem_ballLS (p : ℂ[X]) {n : ℕ} (hp : p.natDegree ≤ n) : φinf p ∈ ballLS (-(n : ℤ)) :=
  fun j hj => by
    rw [show j = -(((-j).toNat : ℕ) : ℤ) by omega, φinf_coeff]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-! ## Uniqueness -/

/-- The homogeneous equation `a T Δ' = T' Δ` has no nonzero solution of order `> -b/a`. -/
theorem hom_zero {T Δ : LS} {a b : ℕ} {k0 : ℤ} (hT : T ∈ ballLS (-(b : ℤ)))
    (hT0 : T.coeff (-(b : ℤ)) ≠ 0) (hΔ : Δ ∈ ballLS k0) (hk0 : 0 < (a : ℤ) * k0 + b)
    (heq : HahnSeries.C (a : ℂ) * T * Dinf Δ - Dinf T * Δ = 0) : Δ = 0 := by
  by_contra hΔ0
  set k := Δ.order
  have hk : k0 ≤ k := (mem_ballLS_iff hΔ0).1 hΔ
  have hΔk : Δ ∈ ballLS k := (mem_ballLS_iff hΔ0).2 le_rfl
  have hδ := coeff_order_ne hΔ0
  have h1 := coeff_mul_ball (C_mul_mem_ballLS (a : ℂ) hT) (Dinf_mem_ballLS hΔk)
  have h2 := coeff_mul_ball (Dinf_mem_ballLS hT) hΔk
  rw [C_mul_coeff, Dinf_coeff_succ] at h1
  rw [Dinf_coeff_succ] at h2
  have hc := congrArg (fun u : LS => u.coeff (-(b : ℤ) + (k + 1))) heq
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_zero] at hc
  rw [h1, show -(b : ℤ) + (k + 1) = -(b : ℤ) + 1 + k by ring, h2] at hc
  have hpos : ((a : ℤ) * k + b : ℤ) ≠ 0 := by nlinarith
  have : (T.coeff (-(b : ℤ)) * Δ.coeff k) * (((a : ℤ) * k + b : ℤ) : ℂ) = 0 := by
    push_cast at hc ⊢; linear_combination -hc
  rcases mul_eq_zero.1 this with h | h
  · exact mul_ne_zero hT0 hδ h
  · exact hpos (by exact_mod_cast h)

theorem eq_of_pow_eq {A B : LS} (hA : IsU0 A) (hB : IsU0 B) (h0 : A.coeff 0 = B.coeff 0) {k : ℕ}
    (hk : 0 < k) (h : A ^ k = B ^ k) : A = B := by
  set v := A * B⁻¹
  have hv : IsU0 v := hA.mul hB.inv
  have hv0 : v.coeff 0 = 1 := by
    rw [IsU0.coeff_mul hA.1 hB.inv.1, hB.inv_coeff, h0, mul_inv_cancel₀ hB.2]
  have hvk : v ^ k = 1 := by
    rw [mul_pow, inv_pow, h, mul_inv_cancel₀ (pow_ne_zero _ hB.ne_zero)]
  have hg := geom_sum_mul v k
  rw [hvk, sub_self] at hg
  have hs : (∑ i ∈ Finset.range k, v ^ i) ≠ 0 := by
    intro hs
    have := congrArg (fun u : LS => u.coeff 0) hs
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at this
    rw [Finset.sum_congr rfl fun i _ => by rw [coeff0_pow hv.1, hv0, one_pow]] at this
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    exact (Nat.cast_ne_zero.2 hk.ne') this
  have hv1 : v = 1 := sub_eq_zero.1 ((mul_eq_zero.1 hg).resolve_left hs)
  exact (mul_inv_eq_one₀ hB.ne_zero).1 hv1

/-! ## `z ∘ χ = z` -/

theorem rho_natDegree {σ : ℂ[X]} {a e : ℕ} (ha : a ≠ 0) (hσ : σ ≠ 0)
    (hσdeg : σ.natDegree = a * (e + 1)) : (rho σ a).natDegree = ell σ a * (e + 1) := by
  have hk := kk_pos (σ := σ) (Nat.pos_of_ne_zero ha)
  have h1 := congrArg Polynomial.natDegree (sigma_eq (a := a) hσ)
  rw [natDegree_C_mul (leadingCoeff_ne_zero.2 hσ), natDegree_pow, hσdeg] at h1
  have h2 := kk_mul_ell (σ := σ) (a := a)
  have : kk σ a * (rho σ a).natDegree = kk σ a * (ell σ a * (e + 1)) := by
    rw [← h1, ← mul_assoc, h2]
  exact Nat.eq_of_mul_eq_mul_left hk this

theorem rho_monic (σ : ℂ[X]) (a : ℕ) : (rho σ a).Monic :=
  monic_prod_of_monic _ _ fun c _ => (monic_X_sub_C c).pow _

theorem z_chi' {σ G : ℂ[X]} {a e : ℕ} (ha : a ≠ 0) (hσdeg : σ.natDegree = a * (e + 1))
    (hG : LemGEq σ G a) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ e) (hζ0 : ζ ≠ 0) {m h : PowerSeries ℂ}
    (hm : PowerSeries.constantCoeff m = 1)
    (hsym : Polynomial.eval₂ HahnSeries.C (H1NF.chiLS ζ h) σ = Ψ (ι σ) * H1NF.chiDerLS ζ h ^ a) :
    chiHom ζ hζ0 m h hm (Ψ (zfun G σ a)) = Ψ (zfun G σ a) := by
  have hσ : σ ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hσdeg
    exact absurd hσdeg.symm (Nat.mul_ne_zero ha (by omega))
  set χ := H1NF.chiLS ζ h
  set χ' := H1NF.chiDerLS ζ h
  obtain ⟨hχ'U, hχ'0⟩ := chiDer_isU0 hζ0 h
  have hDχ : Dinf χ = χ' := Dinf_chiLS ζ h
  have hζe : ζ ^ e = 1 := hζ.pow_eq_one
  rw [Ψ_poly] at hsym
  set ev : ℂ[X] → LS := fun p => p.eval₂ HahnSeries.C χ with hev
  -- the equation for `G`, at `χ` and at `x`
  have hLχ : HahnSeries.C (a : ℂ) * ev σ * ev (derivative G) - ev (derivative σ) * ev G =
      HahnSeries.C (a : ℂ) * ev σ := by
    have := congrArg (eval₂RingHom (HahnSeries.C : ℂ →+* LS) χ) hG
    simpa only [map_sub, map_mul, coe_eval₂RingHom, eval₂_C] using this
  have hLy : HahnSeries.C (a : ℂ) * φinf σ * φinf (derivative G) -
      φinf (derivative σ) * φinf G = HahnSeries.C (a : ℂ) * φinf σ := by
    have := congrArg φinf hG
    simpa only [map_sub, map_mul, φinf, coe_eval₂RingHom, eval₂_C] using this
  -- `G(χ) = G χ'`
  have hdegG : G.natDegree ≤ e + 1 := by
    have hb1 : 1 ≤ σ.natDegree := by
      rw [hσdeg]; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero ha (by omega))
    rcases natDegree_of_lemG ha hb1 hG with h1 | h1
    · omega
    · rw [hσdeg] at h1; exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) h1).le
  have hGχ : ev G = φinf G * χ' := by
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    set Δ := ev G - φinf G * χ'
    have hT : ev σ = φinf σ * χ' ^ (a' + 1) := hsym
    have DT1 : Dinf (ev σ) = ev (derivative σ) * χ' := by
      simp only [hev]; rw [Dinf_eval₂, hDχ]
    have DT2 : Dinf (ev σ) = φinf (derivative σ) * χ' ^ (a' + 1) +
        φinf σ * (((a' + 1 : ℕ) : LS) * (χ' ^ a' * Dinf χ')) := by
      rw [hT, H1Skew.Dinf_mul, Dinf_φinf, H1Skew.Dinf_pow]
    have DF1 : Dinf (ev G) = ev (derivative G) * χ' := by
      simp only [hev]; rw [Dinf_eval₂, hDχ]
    have DF2 : Dinf (φinf G * χ') = φinf (derivative G) * χ' + φinf G * Dinf χ' := by
      rw [H1Skew.Dinf_mul, Dinf_φinf]
    have hCa : HahnSeries.C ((a' + 1 : ℕ) : ℂ) = ((a' + 1 : ℕ) : LS) := (natCast_LS _).symm
    have heq : HahnSeries.C ((a' + 1 : ℕ) : ℂ) * ev σ * Dinf Δ - Dinf (ev σ) * Δ = 0 := by
      have e1 : HahnSeries.C ((a' + 1 : ℕ) : ℂ) * ev σ * Dinf (ev G) - Dinf (ev σ) * ev G =
          HahnSeries.C ((a' + 1 : ℕ) : ℂ) * ev σ * χ' := by
        rw [DF1, DT1]; linear_combination χ' * hLχ
      have e2 : HahnSeries.C ((a' + 1 : ℕ) : ℂ) * ev σ * Dinf (φinf G * χ') -
          Dinf (ev σ) * (φinf G * χ') = HahnSeries.C ((a' + 1 : ℕ) : ℂ) * ev σ * χ' := by
        rw [DF2, DT2, hT]
        rw [hCa] at hLy ⊢
        linear_combination χ' ^ (a' + 1) * χ' * hLy
      have hD : Dinf Δ = Dinf (ev G) - Dinf (φinf G * χ') := by
        have := Dinf_add' Δ (φinf G * χ')
        rw [sub_add_cancel] at this
        rw [this, add_sub_cancel_right]
      rw [hD]
      linear_combination e1 - e2
    -- orders
    have hGb : φinf G ∈ ballLS (-((e + 1 : ℕ) : ℤ)) := φinf_mem_ballLS G hdegG
    have hF1 : ev G = chiHom ζ hζ0 m h hm (φinf G) := (chiHom_φinf G).symm
    have hΔ1 : Δ ∈ ballLS (-((e + 1 : ℕ) : ℤ)) := by
      refine (ballLS _).sub_mem ?_ ?_
      · rw [hF1]; exact chiHom_mem_ballLS hGb
      · simpa using mul_mem_ballLS hGb hχ'U.1
    have hΔ2 : Δ ∈ ballLS (-((e + 1 : ℕ) : ℤ) + 1) := by
      refine mem_ballLS_succ hΔ1 ?_
      have c1 : (ev G).coeff (-((e + 1 : ℕ) : ℤ)) = ζ ^ (-((e + 1 : ℕ) : ℤ)) * G.coeff (e + 1) := by
        rw [hF1, chiHom_coeff_le hGb, φinf_coeff]
      have c2 := coeff_mul_ball hGb hχ'U.1
      rw [add_zero, φinf_coeff, hχ'0] at c2
      have hz : ζ ^ (-((e + 1 : ℕ) : ℤ)) = ζ⁻¹ := by
        rw [zpow_neg, zpow_natCast, pow_succ, hζe, one_mul]
      have c2' : (φinf G * χ').coeff (-((e + 1 : ℕ) : ℤ)) = G.coeff (e + 1) * ζ⁻¹ := c2
      show (ev G - φinf G * χ').coeff (-((e + 1 : ℕ) : ℤ)) = 0
      rw [HahnSeries.coeff_sub, c1, c2', hz]; ring
    -- `σ(χ)` has order `-b`
    have hσb : φinf σ ∈ ballLS (-((a' + 1) * (e + 1) : ℕ)) := φinf_mem_ballLS σ hσdeg.le
    have hTb : ev σ ∈ ballLS (-((a' + 1) * (e + 1) : ℕ)) := by
      rw [show ev σ = chiHom ζ hζ0 m h hm (φinf σ) from (chiHom_φinf σ).symm]
      exact chiHom_mem_ballLS hσb
    have hT0 : (ev σ).coeff (-((a' + 1) * (e + 1) : ℕ)) ≠ 0 := by
      rw [show ev σ = chiHom ζ hζ0 m h hm (φinf σ) from (chiHom_φinf σ).symm,
        chiHom_coeff_le hσb, φinf_coeff, ← hσdeg]
      exact mul_ne_zero (zpow_ne_zero _ hζ0) (leadingCoeff_ne_zero.2 hσ)
    have := hom_zero hTb hT0 hΔ2 (by push_cast; nlinarith) heq
    exact sub_eq_zero.1 this
  -- `ρ(χ) = ρ χ'^ℓ`
  set k := kk σ a
  set ℓ := ell σ a
  set ρ := rho σ a
  have hk : 0 < k := kk_pos (Nat.pos_of_ne_zero ha)
  have hkℓ : k * ℓ = a := kk_mul_ell
  have hρdeg : ρ.natDegree = ℓ * (e + 1) := rho_natDegree ha hσ hσdeg
  have hρ1 : ρ.coeff (ℓ * (e + 1)) = 1 := by
    rw [← hρdeg]; exact rho_monic σ a
  set N := ℓ * (e + 1)
  have hρb : φinf ρ ∈ ballLS (-(N : ℤ)) := φinf_mem_ballLS ρ hρdeg.le
  have hRχ : ev ρ = chiHom ζ hζ0 m h hm (φinf ρ) := (chiHom_φinf ρ).symm
  have hσρ : σ = C σ.leadingCoeff * ρ ^ k := sigma_eq hσ
  have hpow : ev ρ ^ k = (φinf ρ * χ' ^ ℓ) ^ k := by
    have h1 : ev σ = HahnSeries.C σ.leadingCoeff * ev ρ ^ k := by
      simp only [hev]; conv_lhs => rw [hσρ]
      rw [eval₂_mul, eval₂_C, eval₂_pow]
    have h2 : φinf σ = HahnSeries.C σ.leadingCoeff * φinf ρ ^ k := by
      conv_lhs => rw [hσρ]
      rw [map_mul, map_pow, φinf, coe_eval₂RingHom, eval₂_C]
    have h3 : ev σ = φinf σ * χ' ^ a := hsym
    rw [h1, h2, ← hkℓ, pow_mul', mul_assoc, ← mul_pow] at h3
    exact mul_left_cancel₀ (HahnSeries.C_ne_zero (leadingCoeff_ne_zero.2 hσ)) h3
  have hy : (HahnSeries.single (N : ℤ) (1 : ℂ) : LS) ∈ ballLS N := single_mem_ballLS le_rfl 1
  have hyN : (HahnSeries.single (N : ℤ) (1 : ℂ) : LS) ≠ 0 := by simp
  have hA := coeff_mul_ball (chiHom_mem_ballLS (ζ := ζ) (hζ0 := hζ0) (m := m) (h := h) (hm := hm)
    hρb) hy
  have hB := coeff_mul_ball (mul_mem_ballLS hρb (pow_mem_ball0 hχ'U.1 ℓ)) hy
  rw [neg_add_cancel, HahnSeries.coeff_single_same, mul_one, chiHom_coeff_le hρb, φinf_coeff,
    hρ1, mul_one] at hA
  rw [add_zero, neg_add_cancel, HahnSeries.coeff_single_same, mul_one,
    show (-(N : ℤ)) = -(N : ℤ) + 0 by ring, coeff_mul_ball hρb (pow_mem_ball0 hχ'U.1 ℓ),
    φinf_coeff, hρ1, one_mul, coeff0_pow hχ'U.1, hχ'0] at hB
  have hζN : ζ ^ (-(N : ℤ)) = ζ⁻¹ ^ ℓ := by
    rw [zpow_neg, zpow_natCast, inv_pow]
    congr 1
    simp only [N]
    rw [mul_add, mul_one, pow_add, pow_mul', hζe, one_pow, one_mul]
  have hAB : ev ρ * HahnSeries.single (N : ℤ) 1 =
      φinf ρ * χ' ^ ℓ * HahnSeries.single (N : ℤ) 1 := by
    refine eq_of_pow_eq ?_ ?_ ?_ hk (by rw [mul_pow, mul_pow, hpow])
    · refine ⟨?_, ?_⟩
      · rw [hRχ]; simpa using mul_mem_ballLS (chiHom_mem_ballLS hρb) hy
      · rw [hRχ, hA]; exact zpow_ne_zero _ hζ0
    · refine ⟨by simpa using mul_mem_ballLS (mul_mem_ballLS hρb (pow_mem_ball0 hχ'U.1 ℓ)) hy, ?_⟩
      rw [hB]; exact pow_ne_zero _ (inv_ne_zero hζ0)
    · rw [hRχ, hA, hB, hζN]
  have hρχ : ev ρ = φinf ρ * χ' ^ ℓ := mul_right_cancel₀ hyN hAB
  -- conclusion
  have hχ'ne : χ' ^ ℓ ≠ 0 := pow_ne_zero _ hχ'U.ne_zero
  rw [zfun, map_div₀, map_pow, Ψ_poly, Ψ_poly, map_div₀, map_pow]
  rw [show chiHom ζ hζ0 m h hm (φinf G) = ev G from chiHom_φinf G,
    show chiHom ζ hζ0 m h hm (φinf ρ) = ev ρ from chiHom_φinf ρ, hGχ, hρχ, mul_pow,
    mul_div_mul_right _ _ hχ'ne]

end DC1.H1B
