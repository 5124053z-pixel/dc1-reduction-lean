import DC1.Indicial.Shift

/-!
# The scalar models `TV 𝕜`, `θ = β'` at position `0`

`𝕜` a commutative `ℂ`-algebra (`ℂ`, or `ℂ[ε]/ε²` with `β' = β + ε`). The action is `𝕜`-linear.
-/

noncomputable section

namespace DC1.Indicial

open DC1 Polynomial

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℂ 𝕜]

instance instModuleK : Module 𝕜 (TV 𝕜) := inferInstanceAs (Module 𝕜 (HahnSeries ℤ 𝕜))

theorem cf_smulK (k : 𝕜) (u : TV 𝕜) (n : ℤ) : cf (k • u) n = k * cf u n := rfl

instance : IsScalarTower ℂ 𝕜 (TV 𝕜) where
  smul_assoc c k u := by
    ext n
    show (c • k) * cf u n = c • (k * cf u n)
    rw [smul_mul_assoc]

/-- `θ = β'` at position `0`. -/
def scalN (β' : 𝕜) : Module.End ℂ 𝕜 := LinearMap.mulLeft ℂ β'

theorem aeval_scalN (β' : 𝕜) (q : ℂ[X]) (v : 𝕜) : aeval (scalN β') q v = aeval β' q * v := by
  induction q using Polynomial.induction_on generalizing v with
  | C c => simp [Module.algebraMap_end_apply, Algebra.smul_def]
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial n c ih =>
    have e1 : aeval (scalN β') (C c * X ^ (n + 1)) = aeval (scalN β') (C c * X ^ n) * scalN β' := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    rw [e1, Module.End.mul_apply, ih]
    simp only [scalN, LinearMap.mulLeft_apply, map_mul, map_pow, aeval_X, aeval_C, pow_succ]
    ring

theorem act_smulK (β' : 𝕜) (L : Rt) (k : 𝕜) (u : TV 𝕜) :
    act (scalN β') L (k • u) = k • act (scalN β') L u := by
  obtain ⟨s₀, hL⟩ := exists_lowerBd L
  obtain ⟨a, ha⟩ := bddBelow_support u
  have hu : Ge a u := fun n hn => by
    show cf u n = 0
    by_contra h'; exact absurd (ha h') (by omega)
  have hu' : Ge a (k • u) := fun n hn => by rw [cf_smulK, hu n hn, mul_zero]
  ext p
  rw [cf_act _ L _ a s₀ hu' hL, cf_smulK, cf_act _ L u a s₀ hu hL, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [aeval_scalN, aeval_scalN, cf_smulK]; ring

/-- The `𝕜`-linear action. -/
def actK (β' : 𝕜) (L : Rt) : TV 𝕜 →ₗ[𝕜] TV 𝕜 where
  toFun := act (scalN β') L
  map_add' := map_add _
  map_smul' := act_smulK β' L

theorem actK_apply (β' : 𝕜) (L : Rt) (u : TV 𝕜) : actK β' L u = act (scalN β') L u := rfl

theorem actK_mul (β' : 𝕜) (L M : Rt) : actK β' (L * M) = actK β' L ∘ₗ actK β' M := by
  exact LinearMap.ext fun u => by
    rw [actK_apply, map_mul, Module.End.mul_apply]; rfl

theorem actK_sub (β' : 𝕜) (L M : Rt) : actK β' (L - M) = actK β' L - actK β' M := by
  exact LinearMap.ext fun u => by
    rw [actK_apply, map_sub]; rfl

theorem actK_one (β' : 𝕜) : actK β' 1 = LinearMap.id := by
  exact LinearMap.ext fun u => by
    rw [actK_apply, map_one]; rfl

theorem cf_act_sglK (β' : 𝕜) (L : Rt) (v : ℤ) (k : 𝕜) (u : ℤ) :
    cf (act (scalN β') L (sgl v k)) u = aeval β' ((shiftPoly L (u - v)).comp (shX v)) * k := by
  rw [cf_act_sgl, aeval_scalN]

end DC1.Indicial
