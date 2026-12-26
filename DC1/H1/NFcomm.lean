import DC1.H1.W2
import DC1.H1.W1
import DC1.H1D.Conj

/-!
# The normal form, commutation part: `T · m χ̃* = m χ̃* · γ(T)`
-/

noncomputable section

namespace DC1.H1Skew

open Polynomial

/-! ## The rotation `γ = rotS ζ` -/

theorem cf_rotS (ζ : ℂ) (hζ : ζ ≠ 0) (f : SX) (k : ℤ) :
    cf (rotS ζ hζ f) k = algebraMap ℂ Kt (ζ ^ k) * cf f k := rfl

theorem Low.rotS {f : SX} {s : ℤ} (hf : Low f s) (ζ : ℂ) (hζ : ζ ≠ 0) : Low (rotS ζ hζ f) s :=
  fun i hi => by rw [cf_rotS, hf i hi, mul_zero]

theorem IsPolyS.rotS {f : SX} (hf : IsPolyS f) (ζ : ℂ) (hζ : ζ ≠ 0) : IsPolyS (rotS ζ hζ f) :=
  fun k => by
    obtain ⟨p, hp⟩ := hf k
    exact ⟨C (ζ ^ k) * p, by rw [cf_rotS, hp, map_mul, IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt,
      Polynomial.algebraMap_eq]⟩

theorem rotS_eq_self {e : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ e) (hζ0 : ζ ≠ 0) {f : SX}
    (hf : ShiftsIn e f) : rotS ζ hζ0 f = f := by
  ext k
  rw [cf_rotS]
  by_cases hk : (e : ℤ) ∣ k
  · rw [(hζ.zpow_eq_one_iff_dvd k).2 hk, map_one, one_mul]
  · rw [hf k hk, mul_zero]

/-- `L · C γ(C)⁻¹ = C γ(C)⁻¹ · γ(L)` when `C⁻¹ L C` has all shifts in `eℤ`. -/
theorem comm_of_shifts {e : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ e) (hζ0 : ζ ≠ 0) {C L : SX}
    (hC0 : C ≠ 0) (hN : ShiftsIn e (C⁻¹ * L * C)) :
    L * (C * (rotS ζ hζ0 C)⁻¹) = C * (rotS ζ hζ0 C)⁻¹ * rotS ζ hζ0 L := by
  have hγ0 : rotS ζ hζ0 C ≠ 0 := (_root_.map_ne_zero _).2 hC0
  have h := rotS_eq_self hζ hζ0 hN
  rw [map_mul, map_mul, map_inv₀] at h
  -- `C⁻¹ L C = γC⁻¹ γL γC`
  calc L * (C * (rotS ζ hζ0 C)⁻¹) = C * (C⁻¹ * L * C) * (rotS ζ hζ0 C)⁻¹ := by
        rw [← mul_assoc C, ← mul_assoc C, mul_inv_cancel₀ hC0, one_mul, mul_assoc]
    _ = C * ((rotS ζ hζ0 C)⁻¹ * rotS ζ hζ0 L * rotS ζ hζ0 C) * (rotS ζ hζ0 C)⁻¹ := by rw [h]
    _ = C * (rotS ζ hζ0 C)⁻¹ * rotS ζ hζ0 L * (rotS ζ hζ0 C * (rotS ζ hζ0 C)⁻¹) := by noncomm_ring
    _ = _ := by rw [mul_inv_cancel₀ hγ0, mul_one]

/-! ## Operators of order `≤ a` -/

theorem OrdLe.cf {a : ℕ} {Z : SX} (hZ : OrdLe a Z) (k : ℤ) :
    ∃ p : ℂ[X], p.natDegree ≤ a ∧ cf Z k = algebraMap ℂ[X] Kt p := by
  obtain ⟨c, rfl⟩ := hZ
  refine ⟨∑ j ∈ Finset.range (a + 1), C ((c j).coeff (k - j)) * pj j, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [(pj_monic j).2]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  · rw [cf_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => cf_ofLS_mul_dX_pow _ _ _

theorem ordLe_ιS (L : Rt) : OrdLe (ordR L) (ιS L) := by
  refine ⟨fun j => HalfInt.Ψ ((coeffs L).coeff j), ?_⟩
  rw [ιS_eq_sum]
  refine Finset.sum_subset (fun j hj => ?_) (fun j _ hj => ?_)
  · rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj)
  · rw [Polynomial.notMem_support_iff.1 hj, map_zero, map_zero, zero_mul]

/-- The rotation of a Laurent series: `c(y) ↦ c(ζ y)`. -/
def rotLS (ζ : ℂ) (c : LaurentSeries ℂ) : LaurentSeries ℂ where
  coeff n := ζ ^ n * c.coeff n
  isPWO_support' := c.isPWO_support.mono fun n hn => by
    simp only [Function.mem_support] at hn ⊢
    exact right_ne_zero_of_mul hn

theorem rotS_ofLS_mul_dX_pow (ζ : ℂ) (hζ : ζ ≠ 0) (c : LaurentSeries ℂ) (j : ℕ) :
    rotS ζ hζ (ofLS c * dX ^ j) = ofLS (ζ ^ j • rotLS ζ c) * dX ^ j := by
  ext k
  rw [cf_rotS, cf_ofLS_mul_dX_pow, cf_ofLS_mul_dX_pow, HahnSeries.coeff_smul]
  show _ = algebraMap ℂ[X] Kt (C (ζ ^ j • (ζ ^ (k - j) * c.coeff (k - j))) * pj j)
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_eq, ← map_mul, ← mul_assoc,
    ← C_mul, smul_eq_mul, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hζ, add_sub_cancel]

theorem OrdLe.rotS {a : ℕ} {Z : SX} (hZ : OrdLe a Z) (ζ : ℂ) (hζ : ζ ≠ 0) :
    OrdLe a (rotS ζ hζ Z) := by
  obtain ⟨c, rfl⟩ := hZ
  exact ⟨fun j => ζ ^ j • rotLS ζ (c j), by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ => rotS_ofLS_mul_dX_pow _ _ _ _⟩

theorem OrdLe.conj_subst {a : ℕ} {Z : SX} (hZ : OrdLe a Z) (m h : PowerSeries ℂ)
    (hm : PowerSeries.constantCoeff m = 1) : OrdLe a (subst m h * Z * (subst m h)⁻¹) := by
  obtain ⟨Z', hZ', he⟩ := subst_conj_ordLe' m h hm hZ
  have hP0 : subst m h ≠ 0 := by
    intro hz; have := (low_of_one_add (low_subst_sub_one m h hm)).2
    rw [hz, cf_zero] at this; exact zero_ne_one this
  rw [he, mul_assoc, mul_inv_cancel₀ hP0, mul_one]; exact hZ'

/-! ## The normal form (commutation part) -/

variable {y : CElt} {a b a' b' e : ℕ}

theorem Q_mem_E (x : CElt) : x.Q ∈ x.E :=
  Subfield.subset_closure (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- **`C:prop:W2`, commutation part**: `Ω = C γ(C)⁻¹ = m χ̃*`. -/
theorem normal_form_comm (hy : y.IsTypeF a b a' b' e) (X : XSide y a b a' b')
    (hη : Heta X.phiHat e) :
    ∃ ζ : ℂ, IsPrimitiveRoot ζ e ∧ ∃ hζ0 : ζ ≠ 0, ∃ m h : PowerSeries ℂ,
      PowerSeries.constantCoeff m = 1 ∧
      ιS X.T * subst m h = subst m h * rotS ζ hζ0 (ιS X.T) ∧
      ιS X.V * subst m h = subst m h * rotS ζ hζ0 (ιS X.V) := by
  obtain ⟨-, Pt, Qt, -, -, -, -, ha0, hab, -, -, -, -, he2, -⟩ := id hy
  obtain ⟨C, hC, -, h3, hCp⟩ := W1_x hy X hη
  have he0 : e ≠ 0 := by omega
  set ζ := Complex.exp (2 * Real.pi * Complex.I / e)
  have hζ : IsPrimitiveRoot ζ e := Complex.isPrimitiveRoot_exp e he0
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨hCl, hC0⟩ := low_of_one_add hC
  have hCne : C ≠ 0 := by rintro hz; rw [hz, cf_zero] at hC0; exact zero_ne_one hC0
  set γC := rotS ζ hζ0 C
  have hγC : Low (γC - 1) 1 := by
    have := hC.rotS ζ hζ0; rwa [map_sub, map_one] at this
  set Ω := C * γC⁻¹
  have hNT : ShiftsIn e (C⁻¹ * ιS X.T * C) := by
    have := h3 X.z.P (P_mem_E X.z); rwa [← X.hT, ιD_ιR] at this
  have hNV : ShiftsIn e (C⁻¹ * ιS X.V * C) := by
    have := h3 X.z.Q (Q_mem_E X.z); rwa [← X.hV, ιD_ιR] at this
  have hTΩ := comm_of_shifts hζ hζ0 hCne hNT
  have hVΩ := comm_of_shifts hζ hζ0 hCne hNV
  -- `Ω = 1 + (positive shifts)`, polynomial
  have hΩ1 : Low (Ω - 1) 1 := by
    have hγne : γC ≠ 0 := (_root_.map_ne_zero _).2 hCne
    have : Ω - 1 = (C - γC) * γC⁻¹ := by
      simp only [Ω]; rw [sub_mul, mul_inv_cancel₀ hγne]
    rw [this]
    have hd : Low (C - γC) 1 := by
      have := hC.add hγC.neg; rwa [show C - 1 + -(γC - 1) = C - γC by abel] at this
    simpa using hd.mul (low_of_one_add (inv_low hγC)).1
  have hΩp : IsPolyS Ω := by
    refine hCp.mul ?_
    have : γC = 1 + (γC - 1) := by abel
    rw [this]; exact IsPolyS.inv_one_add hγC ((hCp.rotS ζ hζ0).sub isPolyS_one)
  -- the lowest part of `T` and of `γ(T)`
  set w := b - a
  have hw : (b : ℤ) - a = (w : ℤ) := by simp only [w]; push_cast [hab.le]; ring
  have hlow : HasLowestShiftInf X.T (-(w : ℤ)) := hw ▸ X.lowT.1
  have hφ : (shiftPolyInf X.T (-(w : ℤ))).natDegree = a := hw ▸ X.lowT.2
  obtain ⟨hTl, hT0⟩ := low_ιS_of_has hlow
  have hew : (e : ℤ) ∣ -(w : ℤ) :=
    (Int.natCast_dvd_natCast.2 (xside_e_dvd_w hy X hab)).neg_right
  have hGl : Low (rotS ζ hζ0 (ιS X.T)) (-(w : ℤ)) := hTl.rotS ζ hζ0
  have hG0 : cf (rotS ζ hζ0 (ιS X.T)) (-(w : ℤ)) =
      algebraMap ℂ[X] Kt (shiftPolyInf X.T (-(w : ℤ))) := by
    rw [cf_rotS, (hζ.zpow_eq_one_iff_dvd _).2 hew, map_one, one_mul, hT0]
  have hord : OrdLe a (ιS X.T) := by have := ordLe_ιS X.T; rwa [X.ordT] at this
  have hdeg : ∀ m h : PowerSeries ℂ, PowerSeries.constantCoeff m = 1 → ∀ j, ∃ p : ℂ[X],
      p.natDegree ≤ a ∧
      cf (ιS X.T - subst m h * rotS ζ hζ0 (ιS X.T) * (subst m h)⁻¹) j = algebraMap ℂ[X] Kt p :=
    fun m h hm j => (hord.sub ((hord.rotS ζ hζ0).conj_subst m h hm)).cf j
  obtain ⟨m, h, hm, hΩ⟩ := subst_limit Ω
    (W2_hstep hφ ha0 hΩp hTΩ hTl hT0 hGl hG0 hdeg) hΩ1
  exact ⟨ζ, hζ, hζ0, m, h, hm, hΩ ▸ hTΩ, hΩ ▸ hVΩ⟩

end DC1.H1Skew
