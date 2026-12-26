import DC1.H1C.Core

/-!
# `exit_core`: the descended element of `𝒞` and `e · N(B'') = N(B)`

Steps (e) and (f) of the proof of Theorem `C:thm:cyclic`, also used for
Theorem `C:thm:onerootdesc`, for the pull-back along `z = (x - c)^{-e}`.
-/

noncomputable section

namespace DC1.H1C

open DC1 AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open DC1.H1B DC1.Found
open scoped nonZeroDivisors

attribute [local instance 10000] Found.ringD

local notation "ι" => algebraMap ℂ[X] Kt

/-- The x-side realisation has the same index as `y` (Lemma `C:lem:ops`). -/
theorem XSide.N_eq {y : CElt} {a b a' b' : ℕ} (X : XSide y a b a' b') : X.z.N = y.N := by
  have hE : X.z.E = (y.form X.ψ X.κ).E := by
    unfold CElt.E
    rw [X.hP, X.hQ]
    rfl
  rw [CElt.N, CElt.N, hE]
  exact form_N y X.ψ X.κ

/-- The gauge as a `ℂ`-algebra map of `𝒟`. -/
def gaugeA (ν : Kt) : 𝒟 →ₐ[ℂ] 𝒟 := extDAlg (gaugeR ν) (gaugeR_injective ν) (gaugeR_const ν)

/-- The pull-back as a `ℂ`-algebra map of `𝒟`. -/
def pullA (z : Kt) (hz : dKt z ≠ 0) : 𝒟 →ₐ[ℂ] 𝒟 :=
  extDAlg (zPull z hz) (zPull_injective hz) (zPull_const hz)

theorem gaugeA_apply (ν : Kt) (x : 𝒟) : gaugeA ν x = gaugeD ν x := rfl

theorem pullA_apply (z : Kt) (hz : dKt z ≠ 0) (x : 𝒟) : pullA z hz x = pullD z hz x := rfl

theorem bsub_map_alg (Φ : 𝒟 →ₐ[ℂ] 𝒟) (P Q : 𝒟) : (Bsub P Q).map Φ = Bsub (Φ P) (Φ Q) := by
  rw [Bsub, Bsub, AlgHom.map_adjoin, Set.image_pair]

theorem exit_core {y : CElt} {a b a' b' : ℕ} (X : XSide y a b a' b') {e : ℕ} (he : 0 < e)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ e) (c : ℂ) (μ φ : Kt) (Tz Vz : Rt)
    (hT : zPull (zK c e) (dKt_zK_ne_zero c he) Tz = gaugeR μ X.T)
    (hV : zPull (zK c e) (dKt_zK_ne_zero c he) Vz = gaugeR μ X.V)
    (W : Submodule ℂ Kt) (s q : ℂ[X]) (hs0 : s ≠ 0) (hq0 : q ≠ 0)
    (hs : ∀ p : ℂ[X], ι (s * p) ∈ W) (hWq : ∀ w ∈ W, ι q * w ∈ (algebraMap ℂ[X] Kt).range)
    (hTW : ∀ w ∈ W, act (gaugeR φ Tz) w ∈ W) (hVW : ∀ w ∈ W, act (gaugeR φ Vz) w ∈ W) :
    ∃ z : CElt, e * z.N = y.N := by
  set hz := dKt_zK_ne_zero c he
  -- `[T_z, V_z] = 1`
  have hcz : Tz * Vz - Vz * Tz = 1 := by
    apply zPull_injective hz
    rw [map_sub, map_mul, map_mul, hT, hV, ← map_mul, ← map_mul, ← map_sub, XSide.comm, map_one,
      map_one]
  have hc'' : gaugeR φ Tz * gaugeR φ Vz - gaugeR φ Vz * gaugeR φ Tz = 1 := by
    rw [← map_mul, ← map_mul, ← map_sub, hcz, map_one]
  -- `Φ = Ad(gauge μ)⁻¹ ∘ z^* ∘ Ad(gauge φ)⁻¹`
  set Φ : 𝒟 →ₐ[ℂ] 𝒟 := (gaugeA (-μ)).comp ((pullA (zK c e) hz).comp (gaugeA (-φ)))
  have hΦ : ∀ L : Rt, Φ (ιR L) = ιR (gaugeR (-μ) (zPull (zK c e) hz (gaugeR (-φ) L))) := by
    intro L
    simp only [Φ, AlgHom.comp_apply, gaugeA_apply, pullA_apply, gaugeD_ιR, pullD_ιR]
  have hΦT : Φ (ιR (gaugeR φ Tz)) = X.z.P := by
    rw [hΦ, gaugeR_neg_cancel, hT, gaugeR_neg_cancel, X.hT]
  have hΦV : Φ (ιR (gaugeR φ Vz)) = X.z.Q := by
    rw [hΦ, gaugeR_neg_cancel, hV, gaugeR_neg_cancel, X.hV]
  have hBmap : (Bsub (ιR (gaugeR φ Tz)) (ιR (gaugeR φ Vz))).map Φ = Bsub X.z.P X.z.Q := by
    rw [bsub_map_alg, hΦT, hΦV]
  -- the polynomial `f = z s q` is not in `B''`
  have hnot : ιR (ncR (ι (Polynomial.X * s * q))) ∉ Bsub (ιR (gaugeR φ Tz)) (ιR (gaugeR φ Vz)) := by
    intro hmem
    have h1 : Φ (ιR (ncR (ι (Polynomial.X * s * q)))) ∈ Bsub X.z.P X.z.Q := by
      rw [← hBmap]; exact Subalgebra.mem_map.2 ⟨_, hmem, rfl⟩
    rw [hΦ, gaugeR_ncR, zPull_ncR, gaugeR_ncR] at h1
    have h2 := GGV.bsub_endI X.z h1
    set f := Polynomial.X * s * q
    have hf0 : f ≠ 0 := mul_ne_zero (mul_ne_zero X_ne_zero hs0) hq0
    have hdeg : 0 < f.natDegree := by
      rw [natDegree_mul (mul_ne_zero X_ne_zero hs0) hq0, natDegree_mul X_ne_zero hs0,
        natDegree_X]
      omega
    refine not_mem_EndI_of_pole X.z X.real c (Nat.mul_pos he hdeg) _ ?_ _
      (compK_zK_poly c he f) h2
    rw [eval_reverse_comp c he]
    exact leadingCoeff_ne_zero.2 hf0
  -- the descended element
  set z := mkCElt W (gaugeR φ Tz) (gaugeR φ Vz) hc'' s q hs0 hq0 hs hWq hTW hVW hnot
  refine ⟨z, ?_⟩
  have hE : Subfield.map (K := 𝒟) (L := 𝒟) Φ.toRingHom z.E = X.z.E := by
    rw [CElt.E, CElt.E, RingHom.map_field_closure]
    congr 1
    change (Φ : 𝒟 → 𝒟) '' (Bsub z.P z.Q : Set 𝒟) = _
    rw [← Subalgebra.coe_map]
    exact congrArg (fun S : Subalgebra ℂ 𝒟 => (S : Set 𝒟)) hBmap
  have htow := finrank_tower Φ.toRingHom z.E
  rw [hE] at htow
  have hK : Subfield.map (K := 𝒟) (L := 𝒟) Φ.toRingHom (⊤ : Subfield 𝒟) =
      Subfield.map (K := 𝒟) (L := 𝒟) (gaugeEquiv (-μ)).toRingHom (K0 c he) := by
    ext x
    constructor
    · intro hx
      obtain ⟨d, _, rfl⟩ := Subfield.mem_map.1 hx
      refine Subfield.mem_map.2 ⟨pullD (zK c e) hz (gaugeD (-φ) d), pullD_mem_K0 c he _, ?_⟩
      rfl
    · intro hx
      obtain ⟨k, hk, rfl⟩ := Subfield.mem_map.1 hx
      obtain ⟨d', _, rfl⟩ := Subfield.mem_map.1 hk
      refine Subfield.mem_map.2 ⟨gaugeD φ d', Subfield.mem_top _, ?_⟩
      change gaugeD (-μ) (pullD (zK c e) hz (gaugeD (-φ) (gaugeD φ d'))) = _
      rw [gaugeD_neg_cancel]
      rfl
  rw [hK, finrank_map_equiv, finrank_K0 c he hζ] at htow
  rw [← XSide.N_eq X, CElt.N, ← htow]
  rfl

end DC1.H1C
