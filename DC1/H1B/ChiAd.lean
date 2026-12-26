import DC1.H1B.ZChi
import DC1.H1D.GaugeRt

/-!
# The conjugation `Z ↦ Π γ(Z) Π⁻¹` for a general substitution `Π = subst m h`

`AdChi` sends `ofLS f ↦ ofLS (f ∘ χ)` and `∂ ↦ χ'⁻¹ (∂ - m'/m)`. Expansions in the basis
`(u (∂ - l))^j` have unique coefficients, and their two top coefficients are explicit.
-/

set_option maxHeartbeats 400000

noncomputable section

namespace DC1.H1B

open DC1 DC1.HalfInt DC1.H1Band Polynomial
open DC1.H1Skew (ofLS dX subst rotS ιS OrdLt top_unique pow_top ordLt_term ordLt_sum ordLt_zero
  dX_mul_ofLS ofLS_comm ofLS_injective subst_ne_zero subst_mul_ofLS' subst_mul_dX' rotS_ofLS
  rotS_dX compLS rotLS SX psLS)

/-- `Σ pᵢ D_z^i`, `D_z = z'⁻¹ ∂ = zPull z dR`. -/
def zsum (z : Kt) (hz : dKt z ≠ 0) (p : Kt[X]) : Rt :=
  p.sum fun i b => ncR b * zPull z hz dR ^ i

theorem zsum_eq (z : Kt) (hz : dKt z ≠ 0) (p : Kt[X]) :
    zsum z hz p = ∑ i ∈ p.support, ncR (p.coeff i) * (ncR (dKt z)⁻¹ * dR) ^ i := by
  rw [zsum, Polynomial.sum_def, zPull_dR]

section Ad

variable (ζ : ℂ) (hζ0 : ζ ≠ 0) (m h : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1)

/-- `Z ↦ Π γ(Z) Π⁻¹`, `Π = subst m h`. -/
def AdChi : SX →+* SX where
  toFun Z := subst m h * rotS ζ hζ0 Z * (subst m h)⁻¹
  map_one' := by rw [map_one, mul_one, mul_inv_cancel₀ (subst_ne_zero m h hm)]
  map_mul' Z W := by
    have h1 := inv_mul_cancel₀ (subst_ne_zero m h hm)
    rw [map_mul]
    calc _ = subst m h * rotS ζ hζ0 Z * 1 * rotS ζ hζ0 W * (subst m h)⁻¹ := by noncomm_ring
      _ = _ := by rw [← h1]; noncomm_ring
  map_zero' := by rw [map_zero, mul_zero, zero_mul]
  map_add' Z W := by rw [map_add, mul_add, add_mul]

theorem AdChi_apply (Z : SX) :
    AdChi ζ hζ0 m h hm Z = subst m h * rotS ζ hζ0 Z * (subst m h)⁻¹ := rfl

theorem rotLS_eq_scale (f : LS) : rotLS ζ f = scaleLS ζ f := rfl

theorem chiHom_eq_comp (f : LS) : chiHom ζ hζ0 m h hm f = compLS (rotLS ζ f) h := rfl

theorem AdChi_ofLS (f : LS) : AdChi ζ hζ0 m h hm (ofLS f) = ofLS (chiHom ζ hζ0 m h hm f) := by
  rw [AdChi_apply, rotS_ofLS, subst_mul_ofLS', mul_assoc, mul_inv_cancel₀ (subst_ne_zero m h hm),
    mul_one, chiHom_eq_comp]

theorem chiDer_eq : H1NF.chiDerLS ζ h = HahnSeries.C ζ⁻¹ * (1 + Dinf (psLS h)) := by
  rw [H1Skew.one_add_Dinf_psLS, H1NF.chiDerLS, HahnSeries.C_mul_eq_smul]

theorem AdChi_dX : AdChi ζ hζ0 m h hm dX =
    ofLS (H1NF.chiDerLS ζ h)⁻¹ * (dX - ofLS (Dinf (psLS m) * (psLS m)⁻¹)) := by
  have e : subst m h * (ofLS (HahnSeries.C ζ) * dX) = ofLS (H1NF.chiDerLS ζ h)⁻¹ *
      (dX - ofLS (Dinf (psLS m) * (psLS m)⁻¹)) * subst m h := by
    rw [← mul_assoc, subst_mul_ofLS', H1Skew.compLS_C, mul_assoc, subst_mul_dX' m h hm,
      ← mul_assoc, ← mul_assoc, ← map_mul, chiDer_eq, mul_inv,
      ← map_inv₀ (HahnSeries.C (R := ℂ) (Γ := ℤ)), inv_inv]
  rw [AdChi_apply, rotS_dX, e, mul_assoc, mul_inv_cancel₀ (subst_ne_zero m h hm), mul_one]

theorem AdChi_fixed {Z : SX} (hZ : Z * subst m h = subst m h * rotS ζ hζ0 Z) :
    AdChi ζ hζ0 m h hm Z = Z := by
  rw [AdChi_apply, ← hZ, mul_assoc, mul_inv_cancel₀ (subst_ne_zero m h hm), mul_one]

end Ad

/-! ## The basis `(u (∂ - l))^j` -/

theorem Q_mul_term (u l A : LS) (j : ℕ) :
    ofLS u * (dX - ofLS l) * (ofLS A * dX ^ j) = ofLS (u * A) * dX ^ (j + 1) +
      ofLS (u * Dinf A - u * l * A) * dX ^ j := by
  have hd := dX_mul_ofLS A
  calc ofLS u * (dX - ofLS l) * (ofLS A * dX ^ j)
      = ofLS u * (dX * ofLS A) * dX ^ j - ofLS u * ofLS l * ofLS A * dX ^ j := by noncomm_ring
    _ = _ := by
      rw [hd]; simp only [map_mul, map_sub]; rw [pow_succ']; noncomm_ring

theorem Q_mul_ordLt (u l : LS) {n : ℕ} {R : SX} (hR : OrdLt n R) :
    OrdLt (n + 1) (ofLS u * (dX - ofLS l) * R) := by
  have : ofLS u * (dX - ofLS l) * R = ofLS u * (dX * R) - ofLS u * (ofLS l * R) := by
    noncomm_ring
  rw [this]
  exact (hR.dX_mul.ofLS_mul u).sub (((hR.ofLS_mul l).mono (by omega)).ofLS_mul u)

/-- Second coefficient of `(u (∂ - l))^n`. -/
def sCoef (u l : LS) (n : ℕ) : LS :=
  (((n + 1).choose 2 : ℕ) : LS) * u ^ n * Dinf u - ((n : LS) + 1) * l * u ^ (n + 1)

theorem pow_u_top2 (u l : LS) (n : ℕ) : ∃ R, OrdLt n R ∧
    (ofLS u * (dX - ofLS l)) ^ (n + 1) = ofLS (u ^ (n + 1)) * dX ^ (n + 1) +
      ofLS (sCoef u l n) * dX ^ n + R := by
  induction n with
  | zero =>
    refine ⟨0, ordLt_zero 0, ?_⟩
    rw [show sCoef u l 0 = -(u * l) by simp [sCoef, mul_comm]]
    simp only [zero_add, pow_one, pow_zero, mul_one, add_zero, map_neg, map_mul]
    noncomm_ring
  | succ n ih =>
    obtain ⟨R, hR, e⟩ := ih
    refine ⟨ofLS (u * Dinf (sCoef u l n) - u * l * sCoef u l n) * dX ^ n +
      ofLS u * (dX - ofLS l) * R, (ordLt_term (by omega) _).add (Q_mul_ordLt u l hR), ?_⟩
    rw [pow_succ', e, mul_add, mul_add, Q_mul_term, Q_mul_term]
    have hc1 : u * u ^ (n + 1) = u ^ (n + 1 + 1) := (pow_succ' u (n + 1)).symm
    have hc2 : sCoef u l (n + 1) = (u * Dinf (u ^ (n + 1)) - u * l * u ^ (n + 1)) +
        u * sCoef u l n := by
      rw [H1Skew.Dinf_pow]; simp only [sCoef]
      rw [show n + 1 + 1 = (n + 1) + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]
      push_cast; ring
    rw [hc1, hc2, map_add, add_mul]
    abel

theorem pow_u_ordLt (u l : LS) (j : ℕ) : OrdLt (j + 1) ((ofLS u * (dX - ofLS l)) ^ j) := by
  obtain ⟨R, hR, e⟩ := pow_top u l j
  rw [e]
  exact (ordLt_term (by omega) _).add (hR.mono (by omega))

theorem sum_u_top2 (φ : ℕ → LS) (u l : LS) (n : ℕ) : ∃ R, OrdLt n R ∧
    ∑ j ∈ Finset.range (n + 2), ofLS (φ j) * (ofLS u * (dX - ofLS l)) ^ j =
      ofLS (φ (n + 1) * u ^ (n + 1)) * dX ^ (n + 1) +
        ofLS (φ n * u ^ n + φ (n + 1) * sCoef u l n) * dX ^ n + R := by
  obtain ⟨Rn, hRn, en⟩ := pow_top u l n
  obtain ⟨R1, hR1, e1⟩ := pow_u_top2 u l n
  refine ⟨∑ j ∈ Finset.range n, ofLS (φ j) * (ofLS u * (dX - ofLS l)) ^ j + ofLS (φ n) * Rn +
    ofLS (φ (n + 1)) * R1, ((ordLt_sum _ fun j hj => ((pow_u_ordLt u l j).ofLS_mul _).mono
      (by rw [Finset.mem_range] at hj; omega)).add (hRn.ofLS_mul _)).add (hR1.ofLS_mul _), ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ, en, e1]
  generalize sCoef u l n = s
  simp only [map_add, map_mul]
  noncomm_ring

/-- Uniqueness of coefficients in the basis `(u (∂ - l))^j`. -/
theorem basis_unique {u : LS} (hu : u ≠ 0) (l : LS) (c d : ℕ → LS) (N : ℕ)
    (h : ∑ j ∈ Finset.range N, ofLS (c j) * (ofLS u * (dX - ofLS l)) ^ j =
      ∑ j ∈ Finset.range N, ofLS (d j) * (ofLS u * (dX - ofLS l)) ^ j) :
    ∀ j < N, c j = d j := by
  induction N with
  | zero => intro j hj; omega
  | succ N ih =>
    obtain ⟨RN, hRN, eN⟩ := pow_top u l N
    have hlow : ∀ e : ℕ → LS,
        OrdLt N (∑ j ∈ Finset.range N, ofLS (e j) * (ofLS u * (dX - ofLS l)) ^ j) :=
      fun e => ordLt_sum _ fun j hj => ((pow_u_ordLt u l j).ofLS_mul _).mono
        (by rw [Finset.mem_range] at hj; omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, eN] at h
    have h' : ofLS (c N * u ^ N) * dX ^ N + (ofLS (c N) * RN +
        ∑ j ∈ Finset.range N, ofLS (c j) * (ofLS u * (dX - ofLS l)) ^ j) =
        ofLS (d N * u ^ N) * dX ^ N + (ofLS (d N) * RN +
        ∑ j ∈ Finset.range N, ofLS (d j) * (ofLS u * (dX - ofLS l)) ^ j) := by
      simp only [map_mul] at h ⊢
      calc _ = _ := by noncomm_ring
        _ = _ := h
        _ = _ := by noncomm_ring
    have htop := top_unique ((hRN.ofLS_mul _).add (hlow c)) ((hRN.ofLS_mul _).add (hlow d)) h'
    have hN : c N = d N := mul_right_cancel₀ (pow_ne_zero N hu) htop
    rw [hN] at h'
    have hrest := add_left_cancel (add_left_cancel h')
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact ih hrest j hj
    · exact hN

end DC1.H1B
