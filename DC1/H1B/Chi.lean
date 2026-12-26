import DC1.H1B.AtZeroMain
import DC1.H1.NormalForm

/-!
# The local deck transformation `χ` at `x = ∞` and its invariants

`chiHom ζ m h = compHom m h ∘ scaleRing ζ` is `f ↦ f ∘ χ` on `ℂ((y))`, `χ = ζ⁻¹ (x + h(x⁻¹))`.
Main result: `local_invariants'` (node N4 of `Descent.lean`): if `w` has order `e`, `w ∘ χ = w`
and `ζ` is a primitive `e`-th root of unity, every `χ`-invariant Laurent series is a Laurent
series in `w`.
-/

noncomputable section

namespace DC1.H1B

open DC1 DC1.HalfInt DC1.H1Band

/-- `f ↦ f ∘ χ` on `ℂ((y))`, `χ = ζ⁻¹ (x + h(x⁻¹))`. -/
def chiHom (ζ : ℂ) (hζ0 : ζ ≠ 0) (m h : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1) :
    LS →+* LS :=
  (H1Skew.compHom m h hm).comp (scaleRing ζ hζ0)

theorem chiHom_C (ζ : ℂ) (hζ0 : ζ ≠ 0) (m h : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1)
    (c : ℂ) : chiHom ζ hζ0 m h hm (HahnSeries.C c) = HahnSeries.C c := by
  have : scaleRing ζ hζ0 (HahnSeries.C c) = HahnSeries.C c := by
    ext n
    rw [scaleRing_apply, scaleLS_coeff, HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs with hn
    · rw [hn, zpow_zero, one_mul]
    · rw [mul_zero]
  rw [chiHom, RingHom.comp_apply, this, H1Skew.compHom_apply, H1Skew.compLS_C]

theorem compLS_coeff_le (g : LS) (h : PowerSeries ℂ) {k : ℤ} (hk : k ≤ g.order) :
    (H1Skew.compLS g h).coeff k = g.coeff k := by
  rw [H1Skew.compLS_coeff, show (k - g.order).toNat = 0 by omega, Finset.sum_range_one]
  simp

variable {ζ : ℂ} {hζ0 : ζ ≠ 0} {m h : PowerSeries ℂ} {hm : PowerSeries.constantCoeff m = 1}

/-- Low coefficients of `f ∘ χ`. -/
theorem chiHom_coeff_le {f : LS} {k : ℤ} (hf : f ∈ ballLS k) :
    (chiHom ζ hζ0 m h hm f).coeff k = ζ ^ k * f.coeff k := by
  rw [chiHom, RingHom.comp_apply]
  by_cases hs : scaleRing ζ hζ0 f = 0
  · have := congrArg (fun u : LS => u.coeff k) hs
    simp only [scaleRing_apply, scaleLS_coeff, HahnSeries.coeff_zero] at this
    rw [hs, map_zero, HahnSeries.coeff_zero, this]
  · rw [H1Skew.compHom_apply, compLS_coeff_le _ _ ((mem_ballLS_iff hs).1
      (scaleLS_mem_ballLS ζ hf)), scaleRing_apply, scaleLS_coeff]

/-- The order of a `χ`-invariant series is divisible by `e`. -/
theorem dvd_order_of_fixed {e : ℕ} (hζ : IsPrimitiveRoot ζ e) {g : LS} (hg : g ≠ 0)
    (hfix : chiHom ζ hζ0 m h hm g = g) : (e : ℤ) ∣ g.order := by
  have hc := chiHom_coeff_le (ζ := ζ) (hζ0 := hζ0) (m := m) (h := h) (hm := hm)
    ((mem_ballLS_iff hg).2 le_rfl)
  rw [hfix] at hc
  have hne := coeff_order_ne hg
  have h1 : ζ ^ g.order = 1 := by
    have : (ζ ^ g.order - 1) * g.coeff g.order = 0 := by rw [sub_mul, ← hc]; ring
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)
  exact (hζ.zpow_eq_one_iff_dvd _).1 h1

theorem pow_coeff_ball {w : LS} {e : ℤ} (hw : w ∈ ballLS e) (n : ℕ) :
    w ^ n ∈ ballLS (n * e) ∧ (w ^ n).coeff (n * e) = w.coeff e ^ n := by
  induction n with
  | zero =>
    refine ⟨by simpa using one_mem_ballLS, ?_⟩
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rw [HahnSeries.coeff_one, if_pos rfl]
  | succ n ih =>
    have heq : ((n + 1 : ℕ) : ℤ) * e = n * e + e := by push_cast; ring
    rw [heq, pow_succ, pow_succ]
    exact ⟨mul_mem_ballLS ih.1 hw, by rw [coeff_mul_ball ih.1 hw, ih.2]⟩

theorem C_mul_coeff (c : ℂ) (v : LS) (k : ℤ) : (HahnSeries.C c * v).coeff k = c * v.coeff k := by
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

theorem C_mul_mem_ballLS (c : ℂ) {v : LS} {k : ℤ} (hv : v ∈ ballLS k) :
    HahnSeries.C c * v ∈ ballLS k := fun i hi => by rw [C_mul_coeff, hv i hi, mul_zero]

/-- One step of the expansion in powers of `w`. -/
theorem invariant_step {e : ℕ} (he : 1 ≤ e) (hζ : IsPrimitiveRoot ζ e) {w : LS}
    (hwe : w ∈ ballLS e) (hwe0 : w.coeff e ≠ 0) (hwχ : chiHom ζ hζ0 m h hm w = w) {g : LS} {n : ℕ}
    (hg : g ∈ ballLS (n * e)) (hgχ : chiHom ζ hζ0 m h hm g = g) :
    g - HahnSeries.C (g.coeff (n * e) / w.coeff e ^ n) * w ^ n ∈ ballLS ((n + 1 : ℕ) * e) ∧
      chiHom ζ hζ0 m h hm (g - HahnSeries.C (g.coeff (n * e) / w.coeff e ^ n) * w ^ n) =
        g - HahnSeries.C (g.coeff (n * e) / w.coeff e ^ n) * w ^ n := by
  set c := g.coeff (n * e) / w.coeff e ^ n
  set r := g - HahnSeries.C c * w ^ n
  obtain ⟨hp1, hp2⟩ := pow_coeff_ball hwe n
  have hrχ : chiHom ζ hζ0 m h hm r = r := by
    simp only [r, map_sub, map_mul, map_pow, chiHom_C, hwχ, hgχ]
  refine ⟨?_, hrχ⟩
  have hr0 : r ∈ ballLS (n * e) := (ballLS (n * e)).sub_mem hg (C_mul_mem_ballLS c hp1)
  have hr1 : r ∈ ballLS (n * e + 1) := by
    refine mem_ballLS_succ hr0 ?_
    simp only [r, HahnSeries.coeff_sub, C_mul_coeff, hp2, c]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hwe0), sub_self]
  by_cases hr : r = 0
  · rw [hr]; exact zero_mem_ballLS _
  rw [mem_ballLS_iff hr] at hr1 ⊢
  obtain ⟨q, hq⟩ := dvd_order_of_fixed hζ hr hrχ
  rw [hq] at hr1 ⊢
  have he' : (0 : ℤ) < e := by exact_mod_cast he
  have hqn : (n : ℤ) < q := by
    by_contra hcon
    rw [not_lt] at hcon
    have : (e : ℤ) * q ≤ e * n := mul_le_mul_of_nonneg_left hcon he'.le
    linarith
  push_cast
  nlinarith

/-- The approximations `Σ_{k<n} c_k ξ^k`. -/
def invApprox (w : LS) (hw : w ∈ ballLS 1) (hw0 : w ≠ 0) (e : ℕ) (g : LS) : ℕ → LS
  | 0 => 0
  | n + 1 => invApprox w hw hw0 e g n + HahnSeries.single (n : ℤ)
      ((g - psi w hw hw0 (invApprox w hw hw0 e g n)).coeff (n * e) / w.coeff e ^ n)

/-- The coefficients `c_n`. -/
def invCoeff (w : LS) (hw : w ∈ ballLS 1) (hw0 : w ≠ 0) (e : ℕ) (g : LS) (n : ℕ) : ℂ :=
  (g - psi w hw hw0 (invApprox w hw hw0 e g n)).coeff (n * e) / w.coeff e ^ n

theorem invApprox_eq_sum (w : LS) (hw : w ∈ ballLS 1) (hw0 : w ≠ 0) (e : ℕ) (g : LS) (n : ℕ) :
    invApprox w hw hw0 e g n =
      ∑ k ∈ Finset.range n, HahnSeries.single (k : ℤ) (invCoeff w hw hw0 e g k) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- **N4** (local Galois theory at `∞`), for series without poles. -/
theorem local_invariants_ball {e : ℕ} (he : 1 ≤ e) (hζ : IsPrimitiveRoot ζ e) {w : LS}
    (hw : w ∈ ballLS 1) (hw0 : w ≠ 0) (hwe : w.order = e)
    (hwχ : chiHom ζ hζ0 m h hm w = w) {g : LS} (hg0 : g ∈ ballLS 0)
    (hg : chiHom ζ hζ0 m h hm g = g) : ∃ φ : LS, g = psi w hw hw0 φ := by
  have hwe' : w ∈ ballLS e := (mem_ballLS_iff hw0).2 hwe.ge
  have hwe0 : w.coeff e ≠ 0 := by rw [← hwe]; exact coeff_order_ne hw0
  set A := invApprox w hw hw0 e g with hAdef
  set c := invCoeff w hw hw0 e g
  -- invariance of the approximations
  have hAχ : ∀ n, chiHom ζ hζ0 m h hm (psi w hw hw0 (A n)) = psi w hw hw0 (A n) := by
    intro n
    simp only [A, invApprox_eq_sum, map_sum, psi_single, map_mul, map_zpow₀, chiHom_C, hwχ]
  have hA : ∀ n : ℕ, g - psi w hw hw0 (A n) ∈ ballLS (n * e) := by
    intro n
    induction n with
    | zero =>
      simp only [A, invApprox, map_zero, sub_zero, Nat.cast_zero, zero_mul]; exact hg0
    | succ n ih =>
      have hst := (invariant_step he hζ hwe' hwe0 hwχ ih
        (by rw [map_sub, hg, hAχ])).1
      have : g - psi w hw hw0 (A (n + 1)) = g - psi w hw hw0 (A n) -
          HahnSeries.C ((g - psi w hw hw0 (A n)).coeff (n * e) / w.coeff e ^ n) * w ^ n := by
        simp only [A, invApprox, map_add, psi_single, zpow_natCast]; ring
      rw [this]; exact hst
  -- the limit
  set φ : LS := HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk c)
  have hφ : ∀ n : ℕ, φ - A n ∈ ballLS n := by
    intro n i hi
    rw [HahnSeries.coeff_sub, PowerSeries.coeff_coe, hAdef, invApprox_eq_sum]
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_single]
    split_ifs with hi0
    · rw [zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun k _ => if_neg (by omega)
    · rw [PowerSeries.coeff_mk, Finset.sum_eq_single_of_mem i.natAbs
        (Finset.mem_range.2 (by omega))]
      · rw [sub_eq_zero]; exact (if_pos (by omega)).symm
      · intro k _ hk
        exact if_neg (by omega)
  refine ⟨φ, ?_⟩
  rw [← sub_eq_zero]
  refine ballLS_inter fun N => ?_
  have h1 := hA N
  have h2 := psi_mem_ballLS hw hw0 (hφ N)
  have h3 : g - psi w hw hw0 φ = (g - psi w hw hw0 (A N)) - psi w hw hw0 (φ - A N) := by
    rw [map_sub]; ring
  rw [h3]
  refine (ballLS N).sub_mem (ballLS_mono ?_ h1) h2
  have : (N : ℤ) ≤ N * e := by
    have : (1 : ℤ) ≤ e := by exact_mod_cast he
    nlinarith
  exact this

/-- **N4** (local Galois theory at `∞`): `χ`-invariant Laurent series are series in `w`. -/
theorem local_invariants' {e : ℕ} (he : 1 ≤ e) (hζ : IsPrimitiveRoot ζ e)
    {w : LS} (hw : w ∈ ballLS 1) (hw0 : w ≠ 0) (hwe : w.order = e)
    (hwχ : chiHom ζ hζ0 m h hm w = w) {f : LS}
    (hf : chiHom ζ hζ0 m h hm f = f) : ∃ φ : LS, f = psi w hw hw0 φ := by
  by_cases hf0 : f = 0
  · exact ⟨0, by rw [hf0, map_zero]⟩
  set M := (-f.order).toNat
  have hwe' : w ∈ ballLS e := (mem_ballLS_iff hw0).2 hwe.ge
  have hg0 : f * w ^ M ∈ ballLS 0 := by
    have := mul_mem_ballLS ((mem_ballLS_iff hf0).2 le_rfl) (pow_coeff_ball hwe' M).1
    refine ballLS_mono ?_ this
    have h1 : (1 : ℤ) ≤ e := by exact_mod_cast he
    have h2 : (M : ℤ) ≥ -f.order := Int.self_le_toNat _
    have h3 : (0 : ℤ) ≤ M := by positivity
    nlinarith
  have hgχ : chiHom ζ hζ0 m h hm (f * w ^ M) = f * w ^ M := by
    rw [map_mul, map_pow, hf, hwχ]
  obtain ⟨φ, hφ⟩ := local_invariants_ball he hζ hw hw0 hwe hwχ hg0 hgχ
  refine ⟨φ * HahnSeries.single (-(M : ℤ)) 1, ?_⟩
  rw [map_mul, psi_single, ← hφ, HahnSeries.C_one, one_mul, mul_assoc, zpow_neg, zpow_natCast,
    mul_inv_cancel₀ (pow_ne_zero _ hw0), mul_one]

end DC1.H1B
