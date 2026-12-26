import DC1.Reduction.Ore
import DC1.Found.Basic

/-!
# Conjugation by `h ∈ ℂ(t)ˣ` and the normalisation `ι(W₀) = 0` (Lemmas `C:lem:W`, `C:lem:norm`)
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial

/-- `t ∈ ℂ(t)`. -/
abbrev tK : Kt := algebraMap ℂ[X] Kt Polynomial.X

theorem tK_ne_zero : tK ≠ 0 := by
  simpa using (IsFractionRing.injective ℂ[X] Kt).ne Polynomial.X_ne_zero

theorem tK_zpow_ne_zero (k : ℤ) : tK ^ k ≠ 0 := zpow_ne_zero k tK_ne_zero

theorem form_hUnit_ιR (h : Kt) (hh : h ≠ 0) (L : Rt) :
    formAlg AlgEquiv.refl (hUnit h hh) (ιR L) = ιR (ncR h * L * ncR h⁻¹) := by
  rw [formAlg_apply, extAut_refl, hUnit_val, hUnit_inv_val, RingHom.id_apply, map_mul, map_mul]

theorem conj_ne_zero {h : Kt} (hh : h ≠ 0) {L : Rt} (hL : L ≠ 0) : ncR h * L * ncR h⁻¹ ≠ 0 := by
  have h1 : ncR h ≠ 0 := fun e => hh (ncR_injective (by rw [e, map_zero]))
  have h2 : ncR h⁻¹ ≠ 0 := fun e => (inv_ne_zero hh) (ncR_injective (by rw [e, map_zero]))
  exact mulR_ne_zero (mulR_ne_zero h1 hL) h2

theorem lead_conj {h : Kt} (hh : h ≠ 0) {L : Rt} (hL : L ≠ 0) :
    lead (ncR h * L * ncR h⁻¹) = lead L := by
  have h1 : ncR h ≠ 0 := fun e => hh (ncR_injective (by rw [e, map_zero]))
  have h2 : ncR h⁻¹ ≠ 0 := fun e => (inv_ne_zero hh) (ncR_injective (by rw [e, map_zero]))
  rw [lead_mul (mulR_ne_zero h1 hL) h2, lead_mul h1 hL, lead_ncR hh, lead_ncR (inv_ne_zero hh)]
  field_simp

theorem ordR_conj {h : Kt} (hh : h ≠ 0) {L : Rt} (hL : L ≠ 0) :
    ordR (ncR h * L * ncR h⁻¹) = ordR L := by
  have h1 : ncR h ≠ 0 := fun e => hh (ncR_injective (by rw [e, map_zero]))
  have h2 : ncR h⁻¹ ≠ 0 := fun e => (inv_ne_zero hh) (ncR_injective (by rw [e, map_zero]))
  rw [ordR_mul (mulR_ne_zero h1 hL) h2, ordR_mul h1 hL, ordR_ncR, ordR_ncR]
  simp

theorem ιR_ncR_poly (q : ℂ[X]) : ιR (ncR (algebraMap ℂ[X] Kt q)) = ιA (aeval tA q) := by
  rw [← Found.jA_aeval, Found.ιR_jA]

theorem realised_hUnit {x : CElt} (hx : x.Realised) (h : Kt) (hh : h ≠ 0) :
    (x.form AlgEquiv.refl (hUnit h hh)).Realised := by
  obtain ⟨h1, p, hp, hpI⟩ := hx
  obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) h
  have hv0 : v ≠ 0 := nonZeroDivisors.ne_zero hv
  have hu0 : u ≠ 0 := by rintro rfl; simp at hh
  have mem : ∀ w, w ∈ (x.form AlgEquiv.refl (hUnit _ hh)).I ↔
      ∃ z ∈ x.I, ιR (ncR (algebraMap ℂ[X] Kt u / algebraMap ℂ[X] Kt v)) * z = w := by
    intro w
    rw [← SetLike.mem_coe, CElt.form_I, extAut_refl]; rfl
  refine ⟨fun w hw => ?_, u * p, mul_ne_zero hu0 hp, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := (mem w).1 hw
    obtain ⟨L, rfl⟩ := h1 z hz
    exact ⟨_, (map_mul ιR _ L)⟩
  · have hin : ιR (ncR (algebraMap ℂ[X] Kt u / algebraMap ℂ[X] Kt v)) *
        ιR (ncR (algebraMap ℂ[X] Kt p)) ∈ (x.form AlgEquiv.refl (hUnit _ hh)).I :=
      (mem _).2 ⟨_, hpI, rfl⟩
    have hsm := (x.form AlgEquiv.refl (hUnit _ hh)).I.smul_mem (MulOpposite.op (aeval tA v)) hin
    convert hsm using 1
    show _ = _ * ιA (aeval tA v)
    have hvK : algebraMap ℂ[X] Kt v ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] Kt)).2 hv0
    rw [← ιR_ncR_poly v, ← map_mul, ← map_mul, ← map_mul, ← map_mul, map_mul (algebraMap ℂ[X] Kt)]
    congr 2
    field_simp

end DC1
