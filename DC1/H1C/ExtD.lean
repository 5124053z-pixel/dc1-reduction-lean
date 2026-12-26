import DC1.H1B.Pull
import DC1.H1.Descent

/-!
# Extending injective ring endomorphisms of `ℂ(x)[∂]` to `𝒟`

`extD F` : for an injective ring map `F : ℂ(x)[∂] → ℂ(x)[∂]`, the ring map `𝒟 → 𝒟` with
`extD F (ιR L) = ιR (F L)` (universal property of the Ore localisation `𝒟 = Frac A`).
Instances: the gauge `gaugeR μ`, the pull-back `zPull z`, the rotation about a point.
-/

noncomputable section

namespace DC1.H1C

open DC1 AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open DC1.H1B DC1.Found
open scoped nonZeroDivisors

attribute [local instance 10000] Found.ringD

local notation "ι" => algebraMap ℂ[X] Kt

theorem jA_injective : Function.Injective jA := by
  intro a b h
  apply ιA_injective
  rw [← Found.ιR_jA, ← Found.ιR_jA, h]

theorem ιR_ne_zero' {L : Rt} (h : L ≠ 0) : ιR L ≠ 0 := fun e =>
  h (ιR_injective (by rw [e, map_zero]))

variable (F : Rt →+* Rt) (hF : Function.Injective F)

/-- The ring map `𝒟 → 𝒟` extending `F`. -/
def extD : 𝒟 →+* 𝒟 :=
  OreLocalization.universalHom (ιR.comp (F.comp jA))
    { toFun := fun s => Units.mk0 (ιR (F (jA s))) (by
        apply ιR_ne_zero'
        intro h0
        have : jA (s : A) = 0 := hF (by rw [h0, map_zero])
        exact nonZeroDivisors.ne_zero s.2 (jA_injective (by rw [this, map_zero])))
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
    (fun _ => rfl)

theorem extD_ιA (a : A) : extD F hF (ιA a) = ιR (F (jA a)) :=
  OreLocalization.universalHom_commutes _ _ _

/-- Two ring maps `𝒟 → 𝒟` agreeing on `A` agree. -/
theorem D_hom_ext {f g : 𝒟 →+* 𝒟} (h : ∀ a : A, f (ιA a) = g (ιA a)) :
    f = g := by
  have hf := OreLocalization.universalHom_unique (f.comp ιA)
    { toFun := fun s => Units.mk0 (f (ιA s)) (by
        intro h0
        have h1 : ιA (s : A) ≠ 0 := fun e => nonZeroDivisors.ne_zero s.2 (ιA_injective
          (by rw [e, map_zero]))
        have : f (ιA (s : A)) * f (ιA (s : A))⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ h1, map_one]
        rw [h0, zero_mul] at this
        exact zero_ne_one this)
      map_one' := by
        ext; simp only [Units.val_mk0, Submonoid.coe_one, map_one, Units.val_one]
      map_mul' := fun a b => by
        ext; simp only [Units.val_mk0, Units.val_mul, Submonoid.coe_mul, map_mul] } (fun _ => rfl) f (fun _ => rfl)
  have hg := OreLocalization.universalHom_unique (f.comp ιA)
    { toFun := fun s => Units.mk0 (f (ιA s)) (by
        intro h0
        have h1 : ιA (s : A) ≠ 0 := fun e => nonZeroDivisors.ne_zero s.2 (ιA_injective
          (by rw [e, map_zero]))
        have : f (ιA (s : A)) * f (ιA (s : A))⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ h1, map_one]
        rw [h0, zero_mul] at this
        exact zero_ne_one this)
      map_one' := by
        ext; simp only [Units.val_mk0, Submonoid.coe_one, map_one, Units.val_one]
      map_mul' := fun a b => by
        ext; simp only [Units.val_mk0, Units.val_mul, Submonoid.coe_mul, map_mul] } (fun _ => rfl) g (fun a => (h a).symm)
  exact hf.trans hg.symm

/-- Two ring maps `ℂ(x)[∂] → 𝒟` agreeing on `A` agree. -/
theorem Rt_hom_ext_D {f g : Rt →+* 𝒟} (h : ∀ a : A, f (jA a) = g (jA a)) : f = g := by
  have hc : ∀ c : Kt, f (ncR c) = g (ncR c) := by
    intro c
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) c
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hqK : ι q ≠ 0 := Found.algebraMap_ne_zero hq0
    have hp : f (ncR (ι p)) = g (ncR (ι p)) := by rw [← Found.jA_aeval]; exact h _
    have hq' : f (ncR (ι q)) = g (ncR (ι q)) := by rw [← Found.jA_aeval]; exact h _
    have e1 : ncR (ι p / ι q) * ncR (ι q) = ncR (ι p) := by
      rw [← map_mul, div_mul_cancel₀ _ hqK]
    have hfq : f (ncR (ι q)) ≠ 0 := by
      intro h0
      have : f (ncR (ι q)) * f (ncR (ι q)⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hqK, map_one, map_one]
      rw [h0, zero_mul] at this
      exact zero_ne_one this
    have h1 := congrArg f e1
    have h2 := congrArg g e1
    rw [map_mul] at h1 h2
    rw [← hq', ← hp] at h2
    exact mul_right_cancel₀ hfq (h1.trans h2.symm)
  have hd : f dR = g dR := by rw [← Found.jA_dA]; exact h _
  refine RingHom.ext fun L => ?_
  induction L using Found.Rt_induction with
  | hadd L M hL hM => rw [map_add, map_add, hL, hM]
  | hmono n c => rw [map_mul, map_mul, map_pow, map_pow, hc, hd]

theorem extD_ιR (L : Rt) : extD F hF (ιR L) = ιR (F L) := by
  have : (extD F hF).comp ιR = ιR.comp F := by
    apply Rt_hom_ext_D
    intro a
    rw [RingHom.comp_apply, Found.ιR_jA, extD_ιA]; rfl
  exact congrArg (fun φ : Rt →+* 𝒟 => φ L) this

theorem extD_comp (G : Rt →+* Rt) (hG : Function.Injective G) :
    extD (F.comp G) (hF.comp hG) = (extD F hF).comp (extD G hG) := by
  apply D_hom_ext
  intro a
  rw [RingHom.comp_apply, extD_ιA, ← Found.ιR_jA, extD_ιR, extD_ιR]; rfl

theorem extD_id : extD (RingHom.id Rt) Function.injective_id = RingHom.id 𝒟 := by
  apply D_hom_ext
  intro a
  rw [extD_ιA, RingHom.id_apply, RingHom.id_apply, Found.ιR_jA]

theorem extD_congr {G : Rt →+* Rt} (hG : Function.Injective G) (h : F = G) :
    extD F hF = extD G hG := by subst h; rfl

theorem extD_injective : Function.Injective (extD F hF) := (extD F hF).injective

theorem extD_algebraMap (hc : ∀ c : ℂ, F (ncR (algebraMap ℂ Kt c)) = ncR (algebraMap ℂ Kt c))
    (c : ℂ) : extD F hF (algebraMap ℂ 𝒟 c) = algebraMap ℂ 𝒟 c := by
  have : algebraMap ℂ 𝒟 c = ιR (ncR (algebraMap ℂ Kt c)) := by
    rw [ιR_ncR, IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Found.ratToD_algebraMap]
    simp [polyToD]
    rfl
  rw [this, extD_ιR, hc]

/-- `extD F` as a `ℂ`-algebra map (when `F` fixes constants). -/
def extDAlg (hc : ∀ c : ℂ, F (ncR (algebraMap ℂ Kt c)) = ncR (algebraMap ℂ Kt c)) : 𝒟 →ₐ[ℂ] 𝒟 :=
  { extD F hF with commutes' := extD_algebraMap F hF hc }

theorem extDAlg_apply (hc : ∀ c : ℂ, F (ncR (algebraMap ℂ Kt c)) = ncR (algebraMap ℂ Kt c))
    (x : 𝒟) : extDAlg F hF hc x = extD F hF x := rfl

/-! ## Gauges -/

theorem gaugeR_ncR (μ : Kt) (c : Kt) : gaugeR μ (ncR c) = ncR c := by
  rw [gaugeR, oreLift_coefficient]

theorem gaugeR_dR (μ : Kt) : gaugeR μ dR = dR + ncR μ := by
  rw [gaugeR]; exact oreLift_variable oreD _

theorem gaugeR_comp (μ ν : Kt) : (gaugeR μ).comp (gaugeR ν) = gaugeR (μ + ν) := by
  apply Rt_hom_ext
  · intro c; rw [RingHom.comp_apply, gaugeR_ncR, gaugeR_ncR, gaugeR_ncR]
  · rw [RingHom.comp_apply, gaugeR_dR, map_add, gaugeR_dR, gaugeR_ncR, gaugeR_dR, map_add, add_assoc]

theorem gaugeR_zero : gaugeR 0 = RingHom.id Rt := by
  apply Rt_hom_ext
  · intro c; rw [gaugeR_ncR]; rfl
  · rw [gaugeR_dR, map_zero, add_zero]; rfl

theorem gaugeR_gaugeR (μ ν : Kt) (L : Rt) : gaugeR μ (gaugeR ν L) = gaugeR (μ + ν) L := by
  rw [← gaugeR_comp]; rfl

theorem gaugeR_neg_cancel (μ : Kt) (L : Rt) : gaugeR (-μ) (gaugeR μ L) = L := by
  rw [gaugeR_gaugeR, neg_add_cancel, gaugeR_zero]; rfl

theorem gaugeR_cancel_neg (μ : Kt) (L : Rt) : gaugeR μ (gaugeR (-μ) L) = L := by
  rw [gaugeR_gaugeR, add_neg_cancel, gaugeR_zero]; rfl

theorem gaugeR_injective (μ : Kt) : Function.Injective (gaugeR μ) :=
  Function.LeftInverse.injective (gaugeR_neg_cancel μ)

/-- The gauge on `𝒟`. -/
def gaugeD (μ : Kt) : 𝒟 →+* 𝒟 := extD (gaugeR μ) (gaugeR_injective μ)

theorem gaugeD_ιR (μ : Kt) (L : Rt) : gaugeD μ (ιR L) = ιR (gaugeR μ L) := extD_ιR _ _ L

theorem gaugeD_gaugeD (μ ν : Kt) (x : 𝒟) : gaugeD μ (gaugeD ν x) = gaugeD (μ + ν) x := by
  have : (gaugeD μ).comp (gaugeD ν) = gaugeD (μ + ν) := by
    rw [gaugeD, gaugeD, gaugeD, ← extD_comp]
    exact extD_congr _ _ _ (gaugeR_comp μ ν)
  exact congrArg (fun φ : 𝒟 →+* 𝒟 => φ x) this

theorem gaugeD_zero (x : 𝒟) : gaugeD 0 x = x := by
  have : gaugeD 0 = RingHom.id 𝒟 := by
    rw [gaugeD, extD_congr _ _ Function.injective_id gaugeR_zero, extD_id]
  rw [this]; rfl

theorem gaugeD_neg_cancel (μ : Kt) (x : 𝒟) : gaugeD (-μ) (gaugeD μ x) = x := by
  rw [gaugeD_gaugeD, neg_add_cancel, gaugeD_zero]

theorem gaugeD_cancel_neg (μ : Kt) (x : 𝒟) : gaugeD μ (gaugeD (-μ) x) = x := by
  rw [gaugeD_gaugeD, add_neg_cancel, gaugeD_zero]

/-- The gauge as a ring automorphism of `𝒟`. -/
def gaugeEquiv (μ : Kt) : 𝒟 ≃+* 𝒟 :=
  { gaugeD μ with
    invFun := gaugeD (-μ)
    left_inv := gaugeD_neg_cancel μ
    right_inv := gaugeD_cancel_neg μ }

theorem gaugeEquiv_apply (μ : Kt) (x : 𝒟) : gaugeEquiv μ x = gaugeD μ x := rfl

theorem gaugeR_const (μ : Kt) (c : ℂ) :
    gaugeR μ (ncR (algebraMap ℂ Kt c)) = ncR (algebraMap ℂ Kt c) := gaugeR_ncR μ _

/-! ## Pull-backs -/

/-- The pull-back on `𝒟`. -/
def pullD (z : Kt) (hz : dKt z ≠ 0) : 𝒟 →+* 𝒟 := extD (zPull z hz) (zPull_injective hz)

theorem pullD_ιR {z : Kt} (hz : dKt z ≠ 0) (L : Rt) : pullD z hz (ιR L) = ιR (zPull z hz L) :=
  extD_ιR _ _ L

theorem zPull_const {z : Kt} (hz : dKt z ≠ 0) (c : ℂ) :
    zPull z hz (ncR (algebraMap ℂ Kt c)) = ncR (algebraMap ℂ Kt c) := by
  rw [zPull_ncR, AlgHom.commutes]

end DC1.H1C
