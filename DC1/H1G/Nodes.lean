import DC1.H1.Cyclic
import DC1.H1C.Rotc

/-!
# H1G: the nodes C2 `root_infty`, C5 `rotInv_of_pull`, C1 `pull_of_root` of `DC1/H1/Cyclic.lean`

* C2: `Ψ s ^ d = Ψ z`; orders give `ord Ψ s = 0`; `Ψ z - z(∞) = S · (Ψ s - s(∞))` with
  `S = Σ u^i s(∞)^{d-1-i}` a unit (`S(0) = d s(∞)^{d-1}`).
* C5: `x - c₀ ↦ ζ (x - c₀)` fixes `s = s₁ + κ (x - c₀)^{-e}`, hence fixes `s^* P`; the coefficientwise
  statement follows from `coeff_rotC`.
* C1: `ℂ(s) ⊂ range (compK s)`; `D_z = (d s^{d-1})⁻¹ D_s = s^*((d X^{d-1})⁻¹ ∂)`.
-/

noncomputable section

namespace DC1.H1Cyc

open DC1 DC1.HalfInt DC1.H1B DC1.H1C Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

/-! ## C2 -/

theorem ball0_pow {u : LS} (hu : u ∈ ballLS 0) (n : ℕ) :
    u ^ n ∈ ballLS 0 ∧ (u ^ n).coeff 0 = u.coeff 0 ^ n := by
  induction n with
  | zero => exact ⟨by rw [pow_zero]; exact one_mem_ballLS, by simp⟩
  | succ n ih =>
    refine ⟨by rw [pow_succ]; have := mul_mem_ballLS ih.1 hu; rwa [add_zero] at this, ?_⟩
    rw [pow_succ, IsU0.coeff_mul ih.1 hu, ih.2, pow_succ]

/-- **C2** (`DC1.H1Cyc.root_infty`). -/
theorem root_infty' {z s : Kt} {d e : ℕ} (hd : 0 < d) (hs : s ^ d = z) (hzU : IsU0 (Ψ z))
    (hzo : (Ψ z - HahnSeries.C ((Ψ z).coeff 0)).order = (e : ℤ)) :
    IsU0 (Ψ s) ∧ (Ψ s - HahnSeries.C ((Ψ s).coeff 0)).order = (e : ℤ) := by
  have hz0 := hzU.ne_zero
  have hsΨ : Ψ s ^ d = Ψ z := by rw [← map_pow, hs]
  have hs0 : Ψ s ≠ 0 := by
    intro h; rw [h, zero_pow hd.ne'] at hsΨ; exact hz0 hsΨ.symm
  have hord : (Ψ s).order = 0 := by
    have h1 := HahnSeries.order_pow (Ψ s) d
    rw [hsΨ, hzU.order, nsmul_eq_mul] at h1
    have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    exact (mul_eq_zero.1 h1.symm).resolve_left hd'
  have hU : IsU0 (Ψ s) := isU0_iff.2 ⟨hs0, hord⟩
  refine ⟨hU, ?_⟩
  set u := Ψ s with hu
  set c0 := u.coeff 0 with hc0
  have hC : (HahnSeries.C c0 : LS) ∈ ballLS 0 := C_mem_ballLS c0
  have hCc : (HahnSeries.C c0 : LS).coeff 0 = c0 := by simp
  set S : LS := ∑ i ∈ Finset.range d, u ^ i * HahnSeries.C c0 ^ (d - 1 - i) with hS
  have hterm : ∀ i ∈ Finset.range d, u ^ i * HahnSeries.C c0 ^ (d - 1 - i) ∈ ballLS 0 ∧
      (u ^ i * HahnSeries.C c0 ^ (d - 1 - i)).coeff 0 = c0 ^ (d - 1) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    obtain ⟨a1, a2⟩ := ball0_pow hU.1 i
    obtain ⟨b1, b2⟩ := ball0_pow hC (d - 1 - i)
    refine ⟨by have := mul_mem_ballLS a1 b1; rwa [add_zero] at this, ?_⟩
    rw [IsU0.coeff_mul a1 b1, a2, b2, hCc, ← pow_add]
    congr 1; omega
  have hSmem : S ∈ ballLS 0 := Submodule.sum_mem _ fun i hi => (hterm i hi).1
  have hSc : S.coeff 0 = d * c0 ^ (d - 1) := by
    rw [hS, HahnSeries.coeff_sum, Finset.sum_congr rfl fun i hi => (hterm i hi).2,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hc00 : c0 ≠ 0 := hU.2
  have hSc0 : S.coeff 0 ≠ 0 := by
    rw [hSc]; exact mul_ne_zero (by exact_mod_cast hd.ne') (pow_ne_zero _ hc00)
  have hSU : IsU0 S := ⟨hSmem, hSc0⟩
  have hzc : (Ψ z).coeff 0 = c0 ^ d := by rw [← hsΨ]; exact (ball0_pow hU.1 d).2
  have hkey : Ψ z - HahnSeries.C ((Ψ z).coeff 0) = S * (u - HahnSeries.C c0) := by
    rw [hS, geom_sum₂_mul, hzc, map_pow, hsΨ]
  rw [hkey] at hzo
  by_cases hw : u - HahnSeries.C c0 = 0
  · rw [hw, mul_zero] at hzo
    rw [hw, ← hzo]
  · rw [HahnSeries.order_mul hSU.ne_zero hw, hSU.order, zero_add] at hzo
    exact hzo

/-! ## C5 -/

theorem ι_pow_uK (c₀ : ℂ) (e : ℕ) : ι ((Polynomial.X - C c₀) ^ e) = uK c₀ ^ e := by
  rw [map_pow]; rfl

theorem affC_s {ζ : ℂ} (hζ0 : ζ ≠ 0) {e : ℕ} (hζe : ζ ^ e = 1) (c₀ s₁ κ : ℂ) :
    affC ζ c₀ hζ0 (algebraMap ℂ Kt s₁ + algebraMap ℂ Kt κ / ι ((Polynomial.X - C c₀) ^ e)) =
      algebraMap ℂ Kt s₁ + algebraMap ℂ Kt κ / ι ((Polynomial.X - C c₀) ^ e) := by
  rw [map_add, map_div₀, AlgEquiv.commutes, AlgEquiv.commutes, ι_pow_uK, map_pow, affC_uK,
    mul_pow, ← map_pow, hζe, map_one, one_mul]

/-- `rotC` fixes a pull-back along an `affC`-invariant function. -/
theorem rotC_pull_of_fixed (l c : ℂ) (hl : l ≠ 0) {s : Kt} (hfix : affC l c hl s = s)
    (hz : dKt s ≠ 0) (T : Rt) : rotC l c hl (zPull s hz T) = zPull s hz T := by
  have hcomp : ((affC l c hl : Kt →ₐ[ℂ] Kt).comp (compK s hz)) = compK s hz := by
    apply Kt_algHom_ext
    rw [AlgHom.comp_apply, compK_X]
    exact hfix
  have hc : ∀ g, affC l c hl (compK s hz g) = compK s hz g :=
    fun g => congrArg (fun φ : Kt →ₐ[ℂ] Kt => φ g) hcomp
  have hdz : affC l c hl (dKt s) = algebraMap ℂ Kt l⁻¹ * dKt s := by
    have := dKt_affK l (c - l * c) hl s
    rw [show affK l (c - l * c) hl s = s from hfix] at this
    change affC l c hl (dKt s) = _
    calc affC l c hl (dKt s)
        = algebraMap ℂ Kt l⁻¹ * (algebraMap ℂ Kt l * affC l c hl (dKt s)) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hl, map_one, one_mul]
      _ = algebraMap ℂ Kt l⁻¹ * dKt s := by rw [← this]
  have key : (rotC l c hl).comp (zPull s hz) = zPull s hz := by
    apply Rt_hom_ext
    · intro f
      rw [RingHom.comp_apply, zPull_ncR, rotC_ncR, hc]
    · rw [RingHom.comp_apply, zPull_dR, map_mul, rotC_ncR, rotC_dR, ← mul_assoc, ← map_mul,
        map_inv₀, hdz]
      congr 2
      have hl0 : algebraMap ℂ Kt l ≠ 0 := (_root_.map_ne_zero _).2 hl
      rw [map_inv₀]
      field_simp
  rw [← RingHom.comp_apply, key]

theorem rotInv_of_rotC {l c : ℂ} (hl : l ≠ 0) {L : Rt} (h : rotC l c hl L = L) :
    RotInvAt l c hl L := by
  intro j
  have := coeff_rotC l c hl L j
  rw [h] at this
  change affC l c hl _ = _
  rw [Algebra.smul_def, map_pow]
  have hl' : algebraMap ℂ Kt l ≠ 0 := (_root_.map_ne_zero _).2 hl
  conv_rhs => rw [this]
  rw [map_pow, map_inv₀, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hl', one_pow, one_mul]

/-- **C5** (`DC1.H1Cyc.rotInv_of_pull`). -/
theorem rotInv_of_pull' {e : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ e) (hζ0 : ζ ≠ 0) (c₀ s₁ κ : ℂ)
    (hs' : dKt (algebraMap ℂ Kt s₁ + algebraMap ℂ Kt κ / ι ((Polynomial.X - C c₀) ^ e)) ≠ 0)
    (P : Rt) :
    RotInvAt ζ c₀ hζ0
      (zPull (algebraMap ℂ Kt s₁ + algebraMap ℂ Kt κ / ι ((Polynomial.X - C c₀) ^ e)) hs' P) :=
  rotInv_of_rotC hζ0 (rotC_pull_of_fixed ζ c₀ hζ0 (affC_s hζ0 hζ.pow_eq_one c₀ s₁ κ) hs' P)

/-! ## C1 -/

/-- **C1** (`DC1.H1Cyc.pull_of_root`). -/
theorem pull_of_root' (z s : Kt) (hz : dKt z ≠ 0) {d : ℕ} (hd : 0 < d) (hs : s ^ d = z)
    (p : Kt[X]) (hp : ∀ i, p.coeff i ∈ IntermediateField.adjoin ℂ {s}) :
    ∃ (hs' : dKt s ≠ 0) (P : Rt), zPull s hs' P = zsum z hz p := by
  have hdz : dKt z = (d : Kt) * s ^ (d - 1) * dKt s := by
    rw [← hs, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, mul_assoc]
  have hs' : dKt s ≠ 0 := by
    intro h; apply hz; rw [hdz, h, mul_zero]
  refine ⟨hs', ?_⟩
  have hrange : IntermediateField.adjoin ℂ {s} ≤ (compK s hs').fieldRange := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨ι Polynomial.X, compK_X hs'⟩
  choose g hg using fun i => hrange (hp i)
  set q : Kt := ((d : Kt) * ι Polynomial.X ^ (d - 1))⁻¹
  have hD : zPull s hs' (ncR q * dR) = zPull z hz dR := by
    rw [map_mul, zPull_ncR, zPull_dR, zPull_dR, ← mul_assoc, ← map_mul]
    congr 2
    simp only [q, map_inv₀, map_mul, map_pow, map_natCast, compK_X]
    rw [hdz]; ring
  refine ⟨p.sum fun i _ => ncR (g i) * (ncR q * dR) ^ i, ?_⟩
  rw [zsum, Polynomial.sum, Polynomial.sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, zPull_ncR, hD]
  congr 2
  exact hg i

end DC1.H1Cyc
