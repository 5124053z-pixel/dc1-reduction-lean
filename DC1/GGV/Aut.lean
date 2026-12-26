import DC1.GGV.LD
import DC1.HalfInt.FourierV

/-!
# Leading forms on `A` and their transport under automorphisms

* `sA ρ σ a ∈ ℂ[t,ξ]`: the top-weight part of the PBW expansion of `a`; `ℓR (jA a) = ιP (sA a)`.
* `aut_A`: if the leading forms of `ψ t`, `ψ ∂` are `θ t`, `θ ξ` (weights `ρ`, `σ`) for an injective
  `θ : ℂ[t,ξ] → ℂ[t,ξ]`, then `v(ψ a) = v(a)` and `sA (ψ a) = θ (sA a)`.
* `transport`: the same for realised representatives of `κ ψ(z) κ⁻¹`, `z ∈ 𝒟`.
-/

noncomputable section

namespace DC1.GGV

open DC1.Found DC1.Poisson AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity
  AlgebraicAnalysis.Weyl

attribute [local instance 10000] DC1.Found.ringD

variable {ρ σ : ℕ}

/-! ## Generic facts on weight-`M` parts -/

theorem symbK_coeffs_of_le (hρ : 1 ≤ ρ) {T : Rt} (hT : T ≠ 0) {M : ℤ} (hle : vR ρ σ T ≤ M) :
    symbK ρ σ M (coeffs T) = if vR ρ σ T = M then ℓR ρ σ T else 0 := by
  split_ifs with h
  · rw [ℓR, h]
  · exact symbK_eq_zero_of_lt hρ (bnd_mono (bnd_vR T) (by omega))

theorem coeffs_sum' {ι : Type*} (s : Finset ι) (f : ι → Rt) :
    coeffs (∑ i ∈ s, f i) = ∑ i ∈ s, coeffs (f i) :=
  map_sum (normalFormAddEquiv oreD).symm _ _

/-! ## Symbols on `A` -/

/-- Top-weight part of the PBW expansion. -/
def sA (ρ σ : ℕ) (a : A) : Pol :=
  ∑ m ∈ (pbwB.repr a).support.filter (fun m => (ρ : ℤ) * ei m + σ * ej m = vR ρ σ (jA a)),
    MvPolynomial.C (pbwB.repr a m) * tP ^ ei m * ξP ^ ej m

theorem jA_smul_mono (c : ℂ) (i j : ℕ) :
    jA (c • (tA ^ i * dA ^ j)) = ncR (algebraMap ℂ Kt c) * jA tA ^ i * jA dA ^ j := by
  rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow, jA_algebraMap, mul_assoc]

theorem ιP_mono (c : ℂ) (i j : ℕ) :
    ιP (MvPolynomial.C c * tP ^ i * ξP ^ j) =
      Polynomial.monomial j (algebraMap ℂ Kt c * tK ^ i) := by
  rw [map_mul, map_mul, map_pow, map_pow, ιP_C, ιP_tP, ιP_ξP, ← Polynomial.C_pow,
    ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]

theorem tK_pow (i : ℕ) : tK ^ i = tpow (i : ℤ) := by rw [tpow, zpow_natCast]

theorem coeffs_jA_mono (c : ℂ) (i j : ℕ) :
    coeffs (jA (c • (tA ^ i * dA ^ j))) =
      Polynomial.monomial j (algebraMap ℂ Kt c * tK ^ i) := by
  rw [HalfInt.jA_term, HalfInt.coeffs_mono]
  congr 1
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ← algebraMap_C_eq]

theorem vR_jA_mono (c : ℂ) (hc : c ≠ 0) (i j : ℕ) :
    vR ρ σ (jA (c • (tA ^ i * dA ^ j))) = ρ * i + σ * j := by
  have hne : algebraMap ℂ Kt c * tK ^ i ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff _ (algebraMap ℂ Kt).injective).mpr hc) (pow_ne_zero _ tK_ne_zero)
  apply vR_eq_of
  · intro j' hj'
    rw [coeffs_jA_mono, Polynomial.support_monomial _ hne, Finset.mem_singleton] at hj'
    subst hj'
    rw [coeffs_jA_mono, Polynomial.coeff_monomial_same, intDeg_mul
      ((map_ne_zero_iff _ (algebraMap ℂ Kt).injective).mpr hc) (pow_ne_zero _ tK_ne_zero),
      intDeg_algebraMap_C, tK_pow, intDeg_tpow, zero_add]
  · refine ⟨j, by rw [coeffs_jA_mono, Polynomial.support_monomial _ hne]; simp, ?_⟩
    rw [coeffs_jA_mono, Polynomial.coeff_monomial_same, intDeg_mul
      ((map_ne_zero_iff _ (algebraMap ℂ Kt).injective).mpr hc) (pow_ne_zero _ tK_ne_zero),
      intDeg_algebraMap_C, tK_pow, intDeg_tpow, zero_add]

theorem jA_expand (a : A) :
    jA a = ∑ m ∈ (pbwB.repr a).support, jA (pbwB.repr a m • (tA ^ ei m * dA ^ ej m)) := by
  conv_lhs => rw [pbw_expand a]
  rw [map_sum]

theorem le_vR_jA' (a : A) {m : PhaseVar 1 →₀ ℕ} (hm : m ∈ (pbwB.repr a).support) :
    (ρ : ℤ) * ei m + σ * ej m ≤ vR ρ σ (jA a) :=
  HalfInt.le_vR_jA ρ σ a hm

theorem ℓR_jA (hρ : 1 ≤ ρ) (a : A) : ℓR ρ σ (jA a) = ιP (sA ρ σ a) := by
  classical
  rw [ℓR, sA, map_sum, show coeffs (jA a) = _ from congrArg coeffs (jA_expand a)]
  have hb : ∀ m ∈ (pbwB.repr a).support, Bnd (ρ := ρ) (σ := σ) (vR ρ σ (jA a))
      (coeffs (jA (pbwB.repr a m • (tA ^ ei m * dA ^ ej m)))) := fun m hm => by
    have hc : pbwB.repr a m ≠ 0 := Finsupp.mem_support_iff.mp hm
    exact bnd_mono (bnd_vR _) (by rw [vR_jA_mono _ hc]; exact le_vR_jA' a hm)
  rw [coeffs_sum', symbK_sum hρ _ _ hb, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hc : pbwB.repr a m ≠ 0 := Finsupp.mem_support_iff.mp hm
    have hT := jA_ne_zero (show pbwB.repr a m • (tA ^ ei m * dA ^ ej m) ≠ 0 by
      rw [← pbwB_apply]; exact smul_ne_zero hc (pbwB.ne_zero m))
    rw [symbK_coeffs_of_le hρ hT (by rw [vR_jA_mono _ hc]; exact le_vR_jA' a hm),
      vR_jA_mono _ hc]
    split_ifs with h
    · rw [ιP_mono, ℓR, vR_jA_mono _ hc, coeffs_jA_mono]
      ext j
      rw [coeff_symbK hρ, Polynomial.coeff_monomial]
      split_ifs with hj
      · subst hj
        rw [symbCoeff_of hρ (k := ei m) (by push_cast; ring), tK_pow, topC_smul,
          topC_tpow]; simp
      · exact symbCoeff_zero hρ _ _
    · rfl

theorem sA_ne_zero (hρ : 1 ≤ ρ) {a : A} (ha : a ≠ 0) : sA ρ σ a ≠ 0 := by
  intro h
  have := ℓR_ne_zero (σ := σ) hρ (jA_ne_zero ha)
  rw [ℓR_jA hρ, h, map_zero] at this
  exact this rfl

/-! ## Transport on `A` -/

theorem vR_ncR {h : Kt} (hh : h ≠ 0) : vR ρ σ (ncR h) = ρ * intDeg h := by
  apply vR_eq_of
  · intro j hj
    rw [coeffs_ncR, Polynomial.support_C hh, Finset.mem_singleton] at hj
    subst hj; rw [coeffs_ncR, Polynomial.coeff_C_zero]; simp
  · exact ⟨0, by rw [coeffs_ncR, Polynomial.support_C hh]; exact Finset.mem_singleton_self 0,
      by rw [coeffs_ncR, Polynomial.coeff_C_zero]; simp⟩

theorem lcInf_algebraMap {c : ℂ} (hc : c ≠ 0) : lcInf (algebraMap ℂ Kt c) = c := by
  have h0 : algebraMap ℂ Kt c ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ Kt).injective).mpr hc
  have := topC_self h0
  rw [intDeg_algebraMap_C, topC_C] at this
  exact this.symm

theorem tA_ne_zero' : tA ≠ 0 := by
  intro h; have := DC1.dA_mul_tA_sub; rw [h, mul_zero, zero_mul, sub_zero] at this
  exact zero_ne_one this

theorem dA_ne_zero' : dA ≠ 0 := by
  intro h; have := DC1.dA_mul_tA_sub; rw [h, mul_zero, zero_mul, sub_zero] at this
  exact zero_ne_one this

theorem vR_pow' {L : Rt} (hL : L ≠ 0) (n : ℕ) : vR ρ σ (L ^ n) = n * vR ρ σ L := by
  induction n with
  | zero => rw [pow_zero, vR_one]; simp
  | succ n ih => rw [pow_succ, vR_mul _ _ _ _ (Rt_pow_ne_zero hL n) hL, ih]; push_cast; ring

theorem aut_A (hρ : 1 ≤ ρ) (ψ : A ≃ₐ[ℂ] A) (θ : Pol →ₐ[ℂ] Pol) (hθ : Function.Injective θ)
    (h1 : vR ρ σ (jA (ψ tA)) = ρ) (h1' : sA ρ σ (ψ tA) = θ tP)
    (h2 : vR ρ σ (jA (ψ dA)) = σ) (h2' : sA ρ σ (ψ dA) = θ ξP) {a : A} (ha : a ≠ 0) :
    vR ρ σ (jA (ψ a)) = vR ρ σ (jA a) ∧ sA ρ σ (ψ a) = θ (sA ρ σ a) := by
  classical
  set M := vR ρ σ (jA a)
  have ht : jA (ψ tA) ≠ 0 := jA_ne_zero (by
    intro h; exact tA_ne_zero' (ψ.injective (by rw [h, map_zero])))
  have hd : jA (ψ dA) ≠ 0 := jA_ne_zero (by
    intro h; exact dA_ne_zero' (ψ.injective (by rw [h, map_zero])))
  set mono : (PhaseVar 1 →₀ ℕ) → Pol := fun m =>
    MvPolynomial.C (pbwB.repr a m) * tP ^ ei m * ξP ^ ej m
  set T : (PhaseVar 1 →₀ ℕ) → Rt := fun m =>
    ncR (algebraMap ℂ Kt (pbwB.repr a m)) * jA (ψ tA) ^ ei m * jA (ψ dA) ^ ej m
  have hsum : jA (ψ a) = ∑ m ∈ (pbwB.repr a).support, T m := by
    conv_lhs => rw [pbw_expand a]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, map_mul, map_pow, map_pow, Algebra.smul_def, map_mul, map_mul, map_pow,
      map_pow, jA_algebraMap, ← mul_assoc]
  have hT : ∀ m ∈ (pbwB.repr a).support, T m ≠ 0 ∧ vR ρ σ (T m) = ρ * ei m + σ * ej m ∧
      ℓR ρ σ (T m) = ιP (θ (mono m)) := by
    intro m hm
    have hc : pbwB.repr a m ≠ 0 := Finsupp.mem_support_iff.mp hm
    have hc0 : algebraMap ℂ Kt (pbwB.repr a m) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap ℂ Kt).injective).mpr hc
    have hc' : ncR (algebraMap ℂ Kt (pbwB.repr a m)) ≠ 0 := fun h =>
      hc0 (ncR_injective (by rw [h, map_zero]))
    have hp1 := Rt_pow_ne_zero ht (ei m)
    have hp2 := Rt_pow_ne_zero hd (ej m)
    refine ⟨Rt_mul_ne_zero (Rt_mul_ne_zero hc' hp1) hp2, ?_, ?_⟩
    · rw [vR_mul _ _ _ _ (Rt_mul_ne_zero hc' hp1) hp2, vR_mul _ _ _ _ hc' hp1, vR_pow' ht,
        vR_pow' hd, h1, h2, vR_ncR hc0, intDeg_algebraMap_C]; ring
    · rw [ℓR_mul hρ (Rt_mul_ne_zero hc' hp1) hp2, ℓR_mul hρ hc' hp1, ℓR_pow hρ ht, ℓR_pow hρ hd,
        ℓR_jA hρ, ℓR_jA hρ, h1', h2', ℓR_ncR hρ hc0, intDeg_algebraMap_C, lcInf_algebraMap hc]
      simp only [mono, map_mul, map_pow, tpow, zpow_zero, mul_one]
      rw [← MvPolynomial.algebraMap_eq, θ.commutes, MvPolynomial.algebraMap_eq, ιP_C]
  have hle : ∀ m ∈ (pbwB.repr a).support, vR ρ σ (T m) ≤ M := fun m hm => by
    rw [(hT m hm).2.1]; exact le_vR_jA' a hm
  have hbnd : Bnd (ρ := ρ) (σ := σ) M (coeffs (jA (ψ a))) := by
    rw [hsum, coeffs_sum']
    exact bnd_sum _ _ fun m hm => bnd_mono (bnd_vR _) (hle m hm)
  have hsym : symbK ρ σ M (coeffs (jA (ψ a))) = ιP (θ (sA ρ σ a)) := by
    rw [hsum, coeffs_sum', symbK_sum hρ _ _ (fun m hm => bnd_mono (bnd_vR _) (hle m hm)), sA,
      map_sum, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [symbK_coeffs_of_le hρ (hT m hm).1 (hle m hm), (hT m hm).2.1, (hT m hm).2.2]
  have hne : ιP (θ (sA ρ σ a)) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ ιP_injective, map_eq_zero_iff _ hθ]
    exact sA_ne_zero hρ ha
  obtain ⟨-, hv, hℓ⟩ := ℓR_eq_of_symbK hρ hbnd (by rw [hsym]; exact hne)
  refine ⟨hv, ιP_injective ?_⟩
  rw [← ℓR_jA hρ, hℓ, hsym]

/-! ## Transport on `𝒟` and on realised representatives -/

theorem aut_D (hρ : 1 ≤ ρ) (ψ : A ≃ₐ[ℂ] A) (θ : Pol →ₐ[ℂ] Pol) (hθ : Function.Injective θ)
    (h1 : vR ρ σ (jA (ψ tA)) = ρ) (h1' : sA ρ σ (ψ tA) = θ tP)
    (h2 : vR ρ σ (jA (ψ dA)) = σ) (h2' : sA ρ σ (ψ dA) = θ ξP) {z : 𝒟} (hz : z ≠ 0) :
    vD ρ σ (extAut ψ z) = vD ρ σ z := by
  obtain ⟨u, w, hu, rfl⟩ := HalfInt.exists_frac' z
  have hw : w ≠ 0 := by rintro rfl; rw [map_zero, mul_zero] at hz; exact hz rfl
  have hψu : ψ u ≠ 0 := (map_ne_zero_iff _ ψ.injective).2 hu
  have hψw : ψ w ≠ 0 := (map_ne_zero_iff _ ψ.injective).2 hw
  rw [map_mul, map_inv₀, extAut_ιA, extAut_ιA,
    HalfInt.vD_inv_mul ρ σ (ιA_ne_zero hψu) (ιA_ne_zero hψw),
    HalfInt.vD_inv_mul ρ σ (ιA_ne_zero hu) (ιA_ne_zero hw),
    HalfInt.vD_ιA ρ σ hψu, HalfInt.vD_ιA ρ σ hψw, HalfInt.vD_ιA ρ σ hu, HalfInt.vD_ιA ρ σ hw,
    (aut_A hρ ψ θ hθ h1 h1' h2 h2' hu).1, (aut_A hρ ψ θ hθ h1 h1' h2 h2' hw).1]

/-- `Pol → KF`. -/
def ι2 : Pol →+* KF := (algebraMap (Polynomial Kt) KF).comp ιP

theorem ι2_injective : Function.Injective ι2 :=
  (IsFractionRing.injective (Polynomial Kt) KF).comp ιP_injective

theorem ℓF_ιA (hρ : 1 ≤ ρ) {b : A} (hb : b ≠ 0) : ℓF ρ σ (ιA b) = ι2 (sA ρ σ b) := by
  rw [← ιR_jA, ℓF_ιR hρ (jA_ne_zero hb), ℓK, ℓR_jA hρ]; rfl

theorem ℓF_frac (hρ : 1 ≤ ρ) {u w : A} (hu : u ≠ 0) (hw : w ≠ 0) :
    ℓF ρ σ ((ιA u)⁻¹ * ιA w) = ι2 (sA ρ σ w) / ι2 (sA ρ σ u) := by
  rw [ℓF_inv_mul hρ (ιA_ne_zero hu) (ιA_ne_zero hw), ℓF_ιA hρ hu, ℓF_ιA hρ hw]

theorem transport (hρ : 1 ≤ ρ) (ψ : A ≃ₐ[ℂ] A) (θ : Pol →ₐ[ℂ] Pol) (hθ : Function.Injective θ)
    (h1 : vR ρ σ (jA (ψ tA)) = ρ) (h1' : sA ρ σ (ψ tA) = θ tP)
    (h2 : vR ρ σ (jA (ψ dA)) = σ) (h2' : sA ρ σ (ψ dA) = θ ξP) (κ : 𝒟ˣ) {L L' : Rt}
    (hL : L ≠ 0) (h : ιR L' = κ * extAut ψ (ιR L) * (κ⁻¹ : 𝒟ˣ)) {f : Pol}
    (hf : ιP f = ℓR ρ σ L) :
    L' ≠ 0 ∧ vR ρ σ L' = vR ρ σ L ∧ ℓR ρ σ L' = ιP (θ f) := by
  have hz : ιR L ≠ 0 := ιR_ne_zero' hL
  have hψz : extAut ψ (ιR L) ≠ 0 :=
    (map_ne_zero_iff _ (extAut_bijective ψ).1).2 hz
  have hL' : L' ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact mul_ne_zero (mul_ne_zero κ.ne_zero hψz) (κ⁻¹).ne_zero h.symm
  refine ⟨hL', ?_, ?_⟩
  · rw [← vD_ιR ρ σ hL', ← vD_ιR ρ σ hL, h, vD_conj ρ σ κ hψz, aut_D hρ ψ θ hθ h1 h1' h2 h2' hz]
  · obtain ⟨u, w, hu, hzw⟩ := HalfInt.exists_frac' (ιR L)
    have hw : w ≠ 0 := by rintro rfl; rw [map_zero, mul_zero] at hzw; exact hz hzw
    have hψu : ψ u ≠ 0 := (map_ne_zero_iff _ ψ.injective).2 hu
    have hψw : ψ w ≠ 0 := (map_ne_zero_iff _ ψ.injective).2 hw
    -- relation on `z`
    have e0 : ℓK ρ σ L = ι2 (sA ρ σ w) / ι2 (sA ρ σ u) := by
      rw [← ℓF_ιR hρ hL, hzw, ℓF_frac hρ hu hw]
    have hsu : ι2 (sA ρ σ u) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ ι2_injective]; exact sA_ne_zero hρ hu
    have e1 : f * sA ρ σ u = sA ρ σ w := by
      apply ι2_injective
      rw [map_mul, show ι2 f = ℓK ρ σ L by rw [ℓK, ← hf]; rfl, e0, div_mul_cancel₀ _ hsu]
    have e2 : θ f * θ (sA ρ σ u) = θ (sA ρ σ w) := by rw [← map_mul, e1]
    rw [← (aut_A hρ ψ θ hθ h1 h1' h2 h2' hu).2, ← (aut_A hρ ψ θ hθ h1 h1' h2 h2' hw).2] at e2
    have hsu' : ι2 (sA ρ σ (ψ u)) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ ι2_injective]; exact sA_ne_zero hρ hψu
    have e3 : ℓK ρ σ L' = ι2 (θ f) := by
      rw [← ℓF_ιR hρ hL', h, ℓF_conj hρ κ hψz, hzw, map_mul, map_inv₀, extAut_ιA, extAut_ιA,
        ℓF_frac hρ hψu hψw, ← e2, map_mul, mul_div_cancel_right₀ _ hsu']
    exact IsFractionRing.injective (Polynomial Kt) KF e3

end DC1.GGV
