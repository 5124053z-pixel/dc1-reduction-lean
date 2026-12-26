import DC1.Found.API

/-!
# Forms of an element of `𝒞` (Lemma `C:lem:ops`)

`CElt.form x ψ κ` is the element `(κψ(I), κψ(P)κ⁻¹, κψ(Q)κ⁻¹)` of `𝒞`; it is a form of `x`
(`form_isFormOf`), forms compose (`IsFormOf.trans`), and `N` is unchanged (`form_N`).
`CElt.swap` replaces the generators `(P, Q)` by `(Q, -P)`.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open scoped nonZeroDivisors

/-! ## `extAut` -/

theorem extAut_ιA (ψ : A ≃ₐ[ℂ] A) (a : A) : extAut ψ (ιA a) = ιA (ψ a) := by
  unfold extAut
  exact OreLocalization.universalHom_commutes _ _ _

theorem extAut_unique (ψ : A ≃ₐ[ℂ] A) (φ : 𝒟 →+* 𝒟) (h : ∀ a, φ (ιA a) = ιA (ψ a)) :
    φ = extAut ψ := by
  unfold extAut
  exact OreLocalization.universalHom_unique _ _ _ φ h

theorem extAut_refl : extAut (AlgEquiv.refl : A ≃ₐ[ℂ] A) = RingHom.id 𝒟 :=
  (extAut_unique _ (RingHom.id 𝒟) (fun _ => rfl)).symm

theorem extAut_trans (ψ₁ ψ₂ : A ≃ₐ[ℂ] A) :
    extAut (ψ₁.trans ψ₂) = (extAut ψ₂).comp (extAut ψ₁) :=
  (extAut_unique _ _ (fun a => by
    change extAut ψ₂ (extAut ψ₁ (ιA a)) = _
    rw [extAut_ιA, extAut_ιA]; rfl)).symm

theorem extAut_symm_apply (ψ : A ≃ₐ[ℂ] A) (z : 𝒟) : extAut ψ.symm (extAut ψ z) = z := by
  have h := extAut_trans ψ ψ.symm
  rw [AlgEquiv.self_trans_symm, extAut_refl] at h
  exact (congrArg (fun f : 𝒟 →+* 𝒟 => f z) h).symm

theorem extAut_apply_symm (ψ : A ≃ₐ[ℂ] A) (z : 𝒟) : extAut ψ (extAut ψ.symm z) = z := by
  simpa using extAut_symm_apply ψ.symm z

theorem extAut_bijective (ψ : A ≃ₐ[ℂ] A) : Function.Bijective (extAut ψ) :=
  ⟨Function.LeftInverse.injective (extAut_symm_apply ψ),
    Function.RightInverse.surjective (extAut_apply_symm ψ)⟩

theorem extAut_algebraMap (ψ : A ≃ₐ[ℂ] A) (c : ℂ) :
    extAut ψ (algebraMap ℂ 𝒟 c) = algebraMap ℂ 𝒟 c := by
  have h : algebraMap ℂ 𝒟 c = ιA (algebraMap ℂ A c) := rfl
  rw [h, extAut_ιA, AlgEquiv.commutes]

/-! ## The map `z ↦ κ ψ(z)` -/

/-- `ψ` on `Aᵐᵒᵖ`. -/
def opψ (ψ : A ≃ₐ[ℂ] A) : Aᵐᵒᵖ ≃+* Aᵐᵒᵖ := RingEquiv.op ψ.toRingEquiv

/-- `z ↦ κ ψ(z)`, semilinear for the right `A`-module structure. -/
def formMap (ψ : A ≃ₐ[ℂ] A) (κ : 𝒟ˣ) :
    𝒟 →ₛₗ[(opψ ψ : Aᵐᵒᵖ →+* Aᵐᵒᵖ)] 𝒟 where
  toFun z := (κ : 𝒟) * extAut ψ z
  map_add' z w := by simp [mul_add]
  map_smul' c z := by
    induction c using MulOpposite.rec' with
    | h a =>
      rw [show ((opψ ψ : Aᵐᵒᵖ →+* Aᵐᵒᵖ) (MulOpposite.op a)) = MulOpposite.op (ψ a) from rfl,
        op_smul_def, op_smul_def, map_mul, extAut_ιA, mul_assoc]

theorem formMap_apply (ψ : A ≃ₐ[ℂ] A) (κ : 𝒟ˣ) (z : 𝒟) :
    formMap ψ κ z = (κ : 𝒟) * extAut ψ z := rfl

theorem formMap_injective (ψ : A ≃ₐ[ℂ] A) (κ : 𝒟ˣ) : Function.Injective (formMap ψ κ) := by
  intro z w h
  simp only [formMap_apply] at h
  exact (extAut_bijective ψ).1 (by simpa using h)

/-- `Ad κ ∘ ψ̃` as a `ℂ`-algebra endomorphism of `𝒟`. -/
def formAlg (ψ : A ≃ₐ[ℂ] A) (κ : 𝒟ˣ) : 𝒟 →ₐ[ℂ] 𝒟 where
  toFun z := (κ : 𝒟) * extAut ψ z * (κ⁻¹ : 𝒟ˣ)
  map_one' := by simp
  map_mul' z w := by
    simp only [map_mul]
    rw [show (κ : 𝒟) * extAut ψ z * ((κ⁻¹ : 𝒟ˣ) : 𝒟) * ((κ : 𝒟) * extAut ψ w * ((κ⁻¹ : 𝒟ˣ) : 𝒟)) =
      (κ : 𝒟) * extAut ψ z * (((κ⁻¹ : 𝒟ˣ) : 𝒟) * κ) * extAut ψ w * ((κ⁻¹ : 𝒟ˣ) : 𝒟) by
        noncomm_ring, Units.inv_mul, mul_one]
    simp only [mul_assoc]
  map_zero' := by simp
  map_add' z w := by simp [mul_add, add_mul]
  commutes' c := by
    simp only [extAut_algebraMap]
    rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

theorem formAlg_apply (ψ : A ≃ₐ[ℂ] A) (κ : 𝒟ˣ) (z : 𝒟) :
    formAlg ψ κ z = (κ : 𝒟) * extAut ψ z * (κ⁻¹ : 𝒟ˣ) := rfl

theorem formAlg_bijective (ψ : A ≃ₐ[ℂ] A) (κ : 𝒟ˣ) : Function.Bijective (formAlg ψ κ) := by
  constructor
  · intro z w h
    simp only [formAlg_apply] at h
    exact (extAut_bijective ψ).1 (by simpa using h)
  · intro z
    refine ⟨extAut ψ.symm ((κ⁻¹ : 𝒟ˣ) * z * κ), ?_⟩
    simp only [formAlg_apply, extAut_apply_symm, ← mul_assoc, Units.mul_inv, one_mul]
    rw [mul_assoc, Units.mul_inv, mul_one]

theorem formAlg_mul_formMap (ψ : A ≃ₐ[ℂ] A) (κ : 𝒟ˣ) (L z : 𝒟) :
    formAlg ψ κ L * formMap ψ κ z = formMap ψ κ (L * z) := by
  simp only [formAlg_apply, formMap_apply, map_mul, mul_assoc]
  rw [← mul_assoc ((κ⁻¹ : 𝒟ˣ) : 𝒟), Units.inv_mul, one_mul]

/-! ## The element `κ ψ(x)` -/

/-- `End(κψ(I)) = (Ad κ ∘ ψ̃)(End I)`. -/
theorem endI_map (ψ : A ≃ₐ[ℂ] A) (κ : 𝒟ˣ) (I : Submodule Aᵐᵒᵖ 𝒟) :
    EndI (I.map (formMap ψ κ)) = formAlg ψ κ '' EndI I := by
  ext L
  constructor
  · intro hL
    obtain ⟨L₀, rfl⟩ := (formAlg_bijective ψ κ).2 L
    refine ⟨L₀, fun z hz => ?_, rfl⟩
    have h := hL (formMap ψ κ z) ⟨z, hz, rfl⟩
    rw [formAlg_mul_formMap] at h
    obtain ⟨z', hz', he⟩ := h
    rw [formMap_injective ψ κ he] at hz'
    exact hz'
  · rintro ⟨L₀, hL₀, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [formAlg_mul_formMap]
    exact ⟨L₀ * z, hL₀ z hz, rfl⟩

theorem bsub_map (ψ : A ≃ₐ[ℂ] A) (κ : 𝒟ˣ) (P Q : 𝒟) :
    Bsub (formAlg ψ κ P) (formAlg ψ κ Q) = (Bsub P Q).map (formAlg ψ κ) := by
  rw [Bsub, Bsub, AlgHom.map_adjoin, Set.image_pair]

/-- The element `(κψ(I), κψ(P)κ⁻¹, κψ(Q)κ⁻¹)` of `𝒞`. -/
def CElt.form (x : CElt) (ψ : A ≃ₐ[ℂ] A) (κ : 𝒟ˣ) : CElt where
  I := x.I.map (formMap ψ κ)
  P := formAlg ψ κ x.P
  Q := formAlg ψ κ x.Q
  frac := by
    refine ⟨x.frac.1.map _, ?_⟩
    intro h
    apply x.frac.2
    rw [Submodule.eq_bot_iff] at h ⊢
    intro z hz
    have := h (formMap ψ κ z) ⟨z, hz, rfl⟩
    exact formMap_injective ψ κ (by rw [this, map_zero])
  comm := by
    rw [← map_mul, ← map_mul, ← map_sub (formAlg ψ κ), x.comm, map_one]
  P_mem := by
    rw [endI_map]; exact ⟨x.P, x.P_mem, rfl⟩
  Q_mem := by
    rw [endI_map]; exact ⟨x.Q, x.Q_mem, rfl⟩
  ne := by
    intro h
    apply x.ne
    rw [bsub_map, endI_map, Subalgebra.coe_map] at h
    exact (Set.image_injective.2 (formAlg_bijective ψ κ).1) h

@[simp] theorem CElt.form_P (x : CElt) (ψ : A ≃ₐ[ℂ] A) (κ : 𝒟ˣ) :
    (x.form ψ κ).P = (κ : 𝒟) * extAut ψ x.P * (κ⁻¹ : 𝒟ˣ) := rfl

@[simp] theorem CElt.form_Q (x : CElt) (ψ : A ≃ₐ[ℂ] A) (κ : 𝒟ˣ) :
    (x.form ψ κ).Q = (κ : 𝒟) * extAut ψ x.Q * (κ⁻¹ : 𝒟ˣ) := rfl

theorem CElt.form_I (x : CElt) (ψ : A ≃ₐ[ℂ] A) (κ : 𝒟ˣ) :
    ((x.form ψ κ).I : Set 𝒟) = (fun z => (κ : 𝒟) * extAut ψ z) '' (x.I : Set 𝒟) := by
  show (formMap ψ κ) '' (x.I : Set 𝒟) = _
  rfl

theorem CElt.form_isFormOf (x : CElt) (ψ : A ≃ₐ[ℂ] A) (κ : 𝒟ˣ) : (x.form ψ κ).IsFormOf x :=
  ⟨ψ, κ, x.form_I ψ κ, rfl, rfl⟩

theorem CElt.IsFormOf.trans {x y z : CElt} (hzy : z.IsFormOf y) (hyx : y.IsFormOf x) :
    z.IsFormOf x := by
  obtain ⟨ψ₂, κ₂, hI₂, hP₂, hQ₂⟩ := hzy
  obtain ⟨ψ₁, κ₁, hI₁, hP₁, hQ₁⟩ := hyx
  refine ⟨ψ₁.trans ψ₂, κ₂ * Units.map (extAut ψ₂).toMonoidHom κ₁, ?_, ?_, ?_⟩
  · rw [hI₂, hI₁, Set.image_image]
    congr 1
    funext w
    simp [extAut_trans, mul_assoc]
  · rw [hP₂, hP₁, extAut_trans]
    simp [mul_assoc]
  · rw [hQ₂, hQ₁, extAut_trans]
    simp [mul_assoc]

/-! ## `N` is unchanged -/

theorem form_E (x : CElt) (ψ : A ≃ₐ[ℂ] A) (κ : 𝒟ˣ) :
    (x.form ψ κ).E = x.E.map (formAlg ψ κ).toRingHom := by
  rw [CElt.E, CElt.E, RingHom.map_field_closure]
  congr 1
  change (Bsub (formAlg ψ κ x.P) (formAlg ψ κ x.Q) : Set 𝒟) = _
  rw [bsub_map, Subalgebra.coe_map]
  rfl

theorem finrank_eq_of_ringEquiv_maps (Φ : 𝒟 ≃+* 𝒟) (E₁ E₂ : Subfield 𝒟)
    (h : E₁.map Φ.toRingHom = E₂) : Module.finrank E₁ 𝒟 = Module.finrank E₂ 𝒟 := by
  have hmem : ∀ e : E₁, Φ e ∈ E₂ := fun e => h ▸ ⟨e, e.2, rfl⟩
  let i : E₁ → E₂ := fun e => ⟨Φ e, hmem e⟩
  have hi : Function.Bijective i := by
    constructor
    · intro e f hef
      apply Subtype.ext
      exact Φ.injective (congrArg Subtype.val hef)
    · intro f
      have hf : (f : 𝒟) ∈ E₁.map Φ.toRingHom := h ▸ f.2
      obtain ⟨e, he, hef⟩ := hf
      exact ⟨⟨e, he⟩, Subtype.ext hef⟩
  have := rank_eq_of_equiv_equiv i Φ.toAddEquiv hi (fun r m => by
    change Φ ((r : 𝒟) * m) = (Φ r) * Φ m
    exact map_mul Φ _ _)
  simp only [Module.finrank, this]

theorem form_N (x : CElt) (ψ : A ≃ₐ[ℂ] A) (κ : 𝒟ˣ) : (x.form ψ κ).N = x.N := by
  rw [CElt.N, CElt.N]
  exact (finrank_eq_of_ringEquiv_maps (RingEquiv.ofBijective (formAlg ψ κ).toRingHom
    (formAlg_bijective ψ κ)) x.E (x.form ψ κ).E (form_E x ψ κ).symm).symm

/-! ## The generators `(Q, -P)` -/

/-! The `Mul` and `Neg` of `𝒟` (from `OreLocalization`) are not reducibly those of `Ring 𝒟`, so
`HasDistribNeg 𝒟` is not found; these replace `neg_mul`, `mul_neg`, `neg_mem`. -/

theorem neg_mul_D (a b : 𝒟) : -a * b = -(a * b) := by
  rw [eq_neg_iff_add_eq_zero, ← add_mul, neg_add_cancel, zero_mul]

theorem mul_neg_D (a b : 𝒟) : a * -b = -(a * b) := by
  rw [eq_neg_iff_add_eq_zero, ← mul_add, neg_add_cancel, mul_zero]

theorem neg_neg_D (a : 𝒟) : - -a = a := by
  have h : - -a = - -a + (-a + a) := by rw [neg_add_cancel, add_zero]
  rw [h, ← add_assoc, neg_add_cancel, zero_add]

theorem neg_mem_sub {S : Subalgebra ℂ 𝒟} {P : 𝒟} (h : P ∈ S) : -P ∈ S := by
  have := S.smul_mem h (-1 : ℂ)
  rwa [Algebra.smul_def, map_neg, map_one, neg_mul_D, one_mul] at this

theorem neg_mem_I {I : Submodule Aᵐᵒᵖ 𝒟} {P : 𝒟} (h : P ∈ I) : -P ∈ I := by
  have := I.smul_mem (MulOpposite.op (-1 : A)) h
  rwa [op_smul_def, map_neg, map_one, mul_neg_D, mul_one] at this

theorem neg_mem_endI {I : Submodule Aᵐᵒᵖ 𝒟} {L : 𝒟} (h : L ∈ EndI I) : -L ∈ EndI I :=
  fun z hz => by rw [neg_mul_D]; exact neg_mem_I (h z hz)

theorem bsub_swap (P Q : 𝒟) : Bsub Q (-P) = Bsub P Q := by
  have h1 : ∀ S : Subalgebra ℂ 𝒟, P ∈ S → Q ∈ S → Bsub Q (-P) ≤ S := fun S hP hQ => by
    rw [Bsub, Algebra.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · exact hQ
    · exact neg_mem_sub hP
  have h2 : ∀ S : Subalgebra ℂ 𝒟, Q ∈ S → -P ∈ S → Bsub P Q ≤ S := fun S hQ hP => by
    rw [Bsub, Algebra.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · have := neg_mem_sub hP
      rwa [neg_neg_D] at this
    · exact hQ
  apply le_antisymm
  · exact h1 _ (Algebra.subset_adjoin (Set.mem_insert _ _))
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl))
  · exact h2 _ (Algebra.subset_adjoin (Set.mem_insert _ _))
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl))

/-- The element with generators `(Q, -P)`. -/
def CElt.swap (x : CElt) : CElt where
  I := x.I
  P := x.Q
  Q := -x.P
  frac := x.frac
  comm := by
    rw [mul_neg_D, neg_mul_D, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, x.comm]
  P_mem := x.Q_mem
  Q_mem := neg_mem_endI x.P_mem
  ne := by rw [bsub_swap]; exact x.ne

@[simp] theorem CElt.swap_I (x : CElt) : x.swap.I = x.I := rfl
@[simp] theorem CElt.swap_P (x : CElt) : x.swap.P = x.Q := rfl
@[simp] theorem CElt.swap_Q (x : CElt) : x.swap.Q = -x.P := rfl

theorem CElt.swap_E (x : CElt) : x.swap.E = x.E := by
  simp only [CElt.E, CElt.swap, bsub_swap]

theorem CElt.swap_realised (x : CElt) (h : x.Realised) : x.swap.Realised := h

theorem CElt.swap_valueGroup (x : CElt) : x.swap.valueGroup = x.valueGroup := by
  simp only [CElt.valueGroup, CElt.swap_E]

end DC1
