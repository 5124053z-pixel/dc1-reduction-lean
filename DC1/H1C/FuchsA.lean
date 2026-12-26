import DC1.H1C.LocalZ
import DC1.H1C.MuZero
import DC1.H1.RamZero

/-!
# Sub-node 4: a stable lattice at `z = 1/κ'` (the Fuchsian roots, cyclic case)

Pick one root `g₀` of `(x - c)^e = κ'`. There `z - 1/κ'` is a local coordinate, `M_{g₀} = a - k < a`,
so (Theorem A′(3), `DC1.H1RZ.coeff_pred_bound`) `μ₀ = -r/(aσ)` has at most a simple pole at `g₀`.
With `δ = -Res_{g₀} μ₀` the total gauge `μ + z'(φ₁ + δ/(z - 1/κ'))(z) = μ₀ + δ z'/(z - 1/κ')` is
regular at `g₀`; the K1 lattice at `g₀` (`lattice_at`), gauged (`gauge_lattice`, `k = 0`) and moved
to `z` (`zlattice`) is the lattice.
-/

noncomputable section

namespace DC1.H1C

open DC1 DC1.HalfInt DC1.H1Band DC1.H1B AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity
  OreLocalization Polynomial
open scoped nonZeroDivisors

local notation "ι" => algebraMap ℂ[X] Kt

set_option synthInstance.maxHeartbeats 400000

theorem C_mul_single_F (r s : ℂ) (n : ℤ) :
    (HahnSeries.C r * HahnSeries.single n s : LS) = HahnSeries.single n (r * s) := by
  rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add]

theorem fuchs_mult_lt {a e k : ℕ} {c σ₀ κ' g₀ : ℂ} (hσ0 : σ₀ ≠ 0) (he : 0 < e) (hk : 1 ≤ k)
    (hka : k < a) (hκ : κ' ≠ 0) (hg : g₀ ≠ c) (hgκ : (g₀ - c) ^ e = κ') :
    rootMultiplicity g₀ (C σ₀ * (X - C c) ^ (a + e * k) * ((X - C c) ^ e - C κ') ^ (a - k)) < a := by
  set p : ℂ[X] := (X - C c) ^ e - C κ'
  set q : ℂ[X] := C σ₀ * (X - C c) ^ (a + e * k)
  have hgc : g₀ - c ≠ 0 := sub_ne_zero.2 hg
  have hq : q.eval g₀ ≠ 0 := by
    simp only [q, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    exact mul_ne_zero hσ0 (pow_ne_zero _ hgc)
  have hq0 : q ≠ 0 := fun h => hq (by rw [h, eval_zero])
  have hp0 : p ≠ 0 := by
    intro h
    have := congrArg (eval c) h
    simp only [p, eval_sub, eval_pow, eval_X, eval_C, sub_self, zero_pow he.ne', zero_sub,
      eval_zero, neg_eq_zero] at this
    exact hκ this
  have hp1 : rootMultiplicity g₀ p ≤ 1 := by
    by_contra h
    push_neg at h
    have := ((one_lt_rootMultiplicity_iff_isRoot hp0).1 h).2
    simp only [p, derivative_sub, derivative_C, sub_zero, derivative_X_sub_C_pow, IsRoot,
      eval_mul, eval_C, eval_pow, eval_sub, eval_X] at this
    exact mul_ne_zero (by exact_mod_cast he.ne') (pow_ne_zero _ hgc) this
  rw [rootMultiplicity_mul (mul_ne_zero hq0 (pow_ne_zero _ hp0)),
    rootMultiplicity_eq_zero hq, zero_add, DC1.H1RZ.rootMult_pow hp0]
  calc (a - k) * rootMultiplicity g₀ p ≤ (a - k) * 1 := Nat.mul_le_mul_left _ hp1
    _ < a := by omega

/-- `η = s · unit`: its logarithmic derivative is `1/s + O(1)`. -/
theorem logder_eta {η : LS} (h1 : η ∈ ballLS 1) (hc : η.coeff 1 ≠ 0) :
    dLS η * η⁻¹ - HahnSeries.single (-1) (1 : ℂ) ∈ ballLS 0 := by
  set U : LS := HahnSeries.single (-1) 1 * η
  have hU : IsU0 U := by
    have hmem : U ∈ ballLS 0 := by
      have := mul_mem_ballLS (single_mem_ballLS (le_refl (-1 : ℤ)) (1 : ℂ)) h1; simpa using this
    refine ⟨hmem, ?_⟩
    simp only [U]
    rw [HahnSeries.coeff_single_mul]; simpa using hc
  have hη : η = HahnSeries.single 1 1 * U := by
    simp only [U]; rw [← mul_assoc, HahnSeries.single_mul_single]; simp
  have := DC1.H1RZ.logder_single_mul hU 1
  rw [← hη] at this
  simpa using this

theorem renorm_fuchs_core (y : CElt) (a b a' b' e : ℕ) (X : XSide y a b a' b')
    (c σ₀ κ' : ℂ) (k : ℕ) (μ : Kt) (hk : 1 ≤ k) (hka : k < a) (hκ : κ' ≠ 0)
    (hσ : X.σ = C σ₀ * (Polynomial.X - C c) ^ (a + e * k) *
        ((Polynomial.X - C c) ^ e - C κ') ^ (a - k))
    (he : 0 < e) (Tz Vz : Rt)
    (hT : zPull (zK c e) (dKt_zK_ne_zero c he) Tz = gaugeR μ X.T)
    (hV : zPull (zK c e) (dKt_zK_ne_zero c he) Vz = gaugeR μ X.V) (φ₁ : Kt)
    (hφ₁ : μ + dKt (zK c e) * compK (zK c e) (dKt_zK_ne_zero c he) φ₁ = muZero X) :
    ∃ δ : ℂ, ∃ (L : Submodule ℂ LS) (M : ℕ), ballLS M ≤ L ∧ L ≤ ballLS (-(M : ℤ)) ∧
      (∀ u ∈ L, actL (transR κ'⁻¹
        (gaugeR (φ₁ + algebraMap ℂ Kt δ * (ι Polynomial.X - algebraMap ℂ Kt κ'⁻¹)⁻¹) Tz)) u ∈ L) ∧
      (∀ u ∈ L, actL (transR κ'⁻¹
        (gaugeR (φ₁ + algebraMap ℂ Kt δ * (ι Polynomial.X - algebraMap ℂ Kt κ'⁻¹)⁻¹) Vz)) u ∈ L) := by
  have ha : 1 ≤ a := by omega
  set hz := dKt_zK_ne_zero c he
  have hσne := xside_sigma_ne_zero X ha
  have hσ0 : σ₀ ≠ 0 := by
    intro h; apply hσne; rw [hσ, h, map_zero, zero_mul, zero_mul]
  have hw : κ'⁻¹ ≠ 0 := inv_ne_zero hκ
  obtain ⟨g₀, hgc, hgr⟩ := exists_zval c he hw
  have hgκ : (g₀ - c) ^ e = κ' := by
    have := hgr; rw [zval] at this; exact inv_injective this
  have hM : rootMultiplicity g₀ X.σ < a := by
    rw [hσ]; exact fuchs_mult_lt hσ0 he hk hka hκ hgc hgκ
  -- `μ₀` at `g₀`
  set M := rootMultiplicity g₀ X.σ
  have hμ0 : lser (transK g₀ (muZero X)) ∈ ballLS (-1) := by
    obtain ⟨U, hU, hσU⟩ := DC1.H1RZ.loc_poly hσne g₀
    have ht := DC1.H1RZ.coeff_pred_bound X ha hσne g₀ hM
    have hσinv : (lser (transK g₀ (ι X.σ)))⁻¹ ∈ ballLS (-(M : ℤ)) := by
      rw [hσU, mul_inv, single_inv]
      have := mul_mem_ballLS (single_mem_ballLS (le_refl (-(M : ℤ))) 1) hU.inv.1
      rwa [add_zero] at this
    have hae : muZero X = algebraMap ℂ Kt (-(a : ℂ)⁻¹) * ((coeffs X.T).coeff (a - 1) * (ι X.σ)⁻¹) := by
      have ha0 : (a : Kt) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
      rw [muZero, map_neg, map_inv₀, map_natCast]
      field_simp
    rw [hae, map_mul, map_mul, map_mul, map_mul, map_inv₀, map_inv₀, DC1.H1RZ.lser_transK_const]
    have h2 := mul_mem_ballLS (C_mem_ballLS (-(a : ℂ)⁻¹)) (mul_mem_ballLS ht hσinv)
    exact ballLS_mono (by omega) h2
  set γ := (lser (transK g₀ (muZero X))).coeff (-1)
  set δ : ℂ := -γ with hδ
  set D : Kt := algebraMap ℂ Kt δ * (ι Polynomial.X - algebraMap ℂ Kt κ'⁻¹)⁻¹
  set μx := μ + dKt (zK c e) * compK (zK c e) hz (φ₁ + D)
  -- the correction `δ z'/(z - 1/κ')`
  obtain ⟨hη1, hηc⟩ := eta_zK c g₀ he hgc
  rw [show ((g₀ - c) ^ e)⁻¹ = κ'⁻¹ from hgr] at hη1 hηc
  set η := lser (transK g₀ (zK c e - algebraMap ℂ Kt κ'⁻¹))
  have hη0 : η ≠ 0 := fun h => hηc (by rw [h]; rfl)
  have hDx : lser (transK g₀ (dKt (zK c e) * compK (zK c e) hz D)) =
      HahnSeries.C δ * (dLS η * η⁻¹) := by
    have hcD : compK (zK c e) hz D = algebraMap ℂ Kt δ * (zK c e - algebraMap ℂ Kt κ'⁻¹)⁻¹ := by
      simp only [D]
      rw [map_mul, map_inv₀, map_sub, AlgHom.commutes, AlgHom.commutes, compK_X]
    rw [hcD, map_mul, map_mul, map_mul, map_mul, map_inv₀, map_inv₀,
      DC1.H1RZ.lser_transK_const]
    have hd : lser (transK g₀ (dKt (zK c e))) = dLS η := by
      simp only [η]; rw [← lser_dKt, dKt_transK, dKt_sub_const]
    rw [hd]; ring
  have hμx : lser (transK g₀ μx) ∈ ballLS 0 := by
    have e1 : μx = muZero X + dKt (zK c e) * compK (zK c e) hz D := by
      simp only [μx]; rw [map_add, mul_add, ← add_assoc, hφ₁]
    have hld := logder_eta hη1 hηc
    have e2 : lser (transK g₀ μx) =
        (lser (transK g₀ (muZero X)) - HahnSeries.single (-1) γ) +
          HahnSeries.C δ * (dLS η * η⁻¹ - HahnSeries.single (-1) (1 : ℂ)) := by
      rw [e1, map_add, map_add, hDx, mul_sub, C_mul_single_F, mul_one, hδ,
        HahnSeries.single_neg]
      abel
    rw [e2]
    refine Submodule.add_mem _ ?_ ?_
    · intro m hm
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single]
      rcases (show m < -1 ∨ m = -1 by omega) with h | h
      · rw [hμ0 m h, if_neg (by omega), sub_zero]
      · subst h; rw [if_pos rfl, sub_self]
    · have := mul_mem_ballLS (C_mem_ballLS δ) hld
      rwa [add_zero] at this
  -- the lattice at `g₀`
  obtain ⟨s, q, hs0, hq0, hs, hq⟩ := Wsp_sandwich X.z X.real
  obtain ⟨L, M₁, h1, h2, h3, h4, -⟩ := lattice_at (Wsp X.z.I) s q hs0 hq0 hs hq X.T X.V
    (fun w hw => Aprime.act_mem_Wsp X.z X.hT hw) (fun w hw => act_mem_Wsp_Q X.z X.hV hw) g₀
  obtain ⟨L', M', g1, g2, g3, g4, -⟩ := gauge_lattice g₀ μx 0
    (by rw [Int.cast_zero, HahnSeries.single_eq_zero, sub_zero]; exact hμx) X.T X.V L M₁ h1 h2 h3 h4
  have hTx : zPull (zK c e) hz (gaugeR (φ₁ + D) Tz) = gaugeR μx X.T := by
    rw [zPull_gaugeR, hT, gaugeR_gaugeR]
    exact congrArg (fun m => gaugeR m X.T) (add_comm _ _)
  have hVx : zPull (zK c e) hz (gaugeR (φ₁ + D) Vz) = gaugeR μx X.V := by
    rw [zPull_gaugeR, hV, gaugeR_gaugeR]
    exact congrArg (fun m => gaugeR m X.V) (add_comm _ _)
  rw [← hTx] at g3
  rw [← hVx] at g4
  obtain ⟨L'', k1, k2, k3, k4, -⟩ :=
    zlattice hz g₀ κ'⁻¹ hη1 hηc (gaugeR (φ₁ + D) Tz) (gaugeR (φ₁ + D) Vz) L' M' g1 g2 g3 g4
  exact ⟨δ, L'', M', k1, k2, k3, k4⟩

end DC1.H1C
