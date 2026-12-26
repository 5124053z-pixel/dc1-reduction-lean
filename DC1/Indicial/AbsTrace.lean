import Mathlib

/-!
# The abstract boundary trace (proof of Proposition `prop:star`, first part)

`U` a complex vector space with `[P, Q] = 1`, `F ⊃ F₂` subspaces (`U_{≥N} ⊃ U_{≥N+c}`), `U/F`
finite-dimensional, `P, Q` mapping `F₂` into `F`. Vectors `g_a` (`a ∈ T ∪ B`) independent modulo
`F₂`, with `F = span g_B + F₂`; the "matrix entries" `p, q` of `P, Q` on the `g_a`, modulo `F₂`.
Then `dim U/F = Σ_{u ∈ A, b ∈ B} (p_{ub} q_{bu} - q_{ub} p_{bu})` (`abs_trace`), where `A ⊂ T` carries
all entries `p_{ub}, q_{ub}` (`b ∈ B`).

Only a complement-free argument: a section `s` of `U → U/F` with `s(g_u) = g_u` (`u ∈ T`) and the
coordinates `κ` of `F/F₂` in the basis `g_B`.
-/

noncomputable section

namespace DC1.Indicial

open Module

variable {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- `μ ↦ Σ μ_i v_i`. -/
def lcomb {ι : Type*} [Fintype ι] (v : ι → U) : (ι → ℂ) →ₗ[ℂ] U where
  toFun μ := ∑ i, μ i • v i
  map_add' μ ν := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c μ := by simp [Finset.smul_sum, smul_smul]

@[simp] theorem lcomb_apply {ι : Type*} [Fintype ι] (v : ι → U) (μ : ι → ℂ) :
    lcomb v μ = ∑ i, μ i • v i := rfl

theorem lcomb_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → U) (i : ι) :
    lcomb v (Pi.single i 1) = v i := by
  simp [Pi.single_apply]

theorem lcomb_mkQ_injective {ι : Type*} [Fintype ι] (W : Submodule ℂ U) (v : ι → U)
    (hli : ∀ μ : ι → ℂ, ∑ i, μ i • v i ∈ W → μ = 0) : LinearMap.ker (W.mkQ ∘ₗ lcomb v) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro μ hμ
  apply hli
  have : W.mkQ (lcomb v μ) = 0 := hμ
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this

/-- Coordinates modulo `W` of an independent family. -/
theorem exists_coord {ι : Type*} [Fintype ι] (W : Submodule ℂ U) (v : ι → U)
    (hli : ∀ μ : ι → ℂ, ∑ i, μ i • v i ∈ W → μ = 0) :
    ∃ κ : U →ₗ[ℂ] (ι → ℂ), ∀ μ : ι → ℂ, ∀ x ∈ W, κ (∑ i, μ i • v i + x) = μ := by
  obtain ⟨g, hg⟩ := (W.mkQ ∘ₗ lcomb v).exists_leftInverse_of_injective (lcomb_mkQ_injective W v hli)
  refine ⟨g ∘ₗ W.mkQ, fun μ x hx => ?_⟩
  have h1 := LinearMap.congr_fun hg μ
  simp only [LinearMap.comp_apply, lcomb_apply, LinearMap.id_apply] at h1
  simp only [LinearMap.comp_apply, map_add, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero W).2 hx, map_zero, add_zero]
  exact h1

/-- A section of `U → U/F` fixing an independent (modulo `F`) family. -/
theorem exists_section {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Submodule ℂ U) (v : ι → U)
    (hli : ∀ μ : ι → ℂ, ∑ i, μ i • v i ∈ F → μ = 0) :
    ∃ s : (U ⧸ F) →ₗ[ℂ] U, (∀ y, F.mkQ (s y) = y) ∧ ∀ i, s (F.mkQ (v i)) = v i := by
  set ℓ := F.mkQ ∘ₗ lcomb v
  obtain ⟨ρ, hρ⟩ := ℓ.exists_leftInverse_of_injective (lcomb_mkQ_injective F v hli)
  obtain ⟨s₀, hs₀⟩ := F.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ F)
  refine ⟨s₀ ∘ₗ (LinearMap.id - ℓ ∘ₗ ρ) + lcomb v ∘ₗ ρ, fun y => ?_, fun i => ?_⟩
  · have h1 := LinearMap.congr_fun hs₀ (y - ℓ (ρ y))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_add, h1]
    show y - ℓ (ρ y) + ℓ (ρ y) = y
    abel
  · have hv : F.mkQ (v i) = ℓ (Pi.single i 1) := by
      simp only [ℓ, LinearMap.comp_apply, lcomb_single]
    have h2 : ρ (F.mkQ (v i)) = Pi.single i 1 := by
      rw [hv]; exact LinearMap.congr_fun hρ _
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      h2, lcomb_single, ← hv, sub_self, map_zero, zero_add]

theorem trace_pi_aux {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) :
    LinearMap.trace ℂ _ f = ∑ j, f (Pi.single j 1) j := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]

/-- **The abstract boundary trace.** -/
theorem abs_trace (P Q : U →ₗ[ℂ] U) (hPQ : ∀ x, P (Q x) - Q (P x) = x)
    (F F₂ : Submodule ℂ U) (hF₂ : F₂ ≤ F) (hPF₂ : ∀ x ∈ F₂, P x ∈ F) (hQF₂ : ∀ x ∈ F₂, Q x ∈ F)
    [FiniteDimensional ℂ (U ⧸ F)]
    (T B A : Finset ℤ) (hTB : Disjoint T B) (hAT : A ⊆ T) (g : ℤ → U)
    (hgB : ∀ b ∈ B, g b ∈ F)
    (hspan : ∀ x ∈ F, ∃ μ : ℤ → ℂ, x - ∑ b ∈ B, μ b • g b ∈ F₂)
    (hind : ∀ μ : ℤ → ℂ, ∑ a ∈ T ∪ B, μ a • g a ∈ F₂ → ∀ a ∈ T ∪ B, μ a = 0)
    (p q : ℤ → ℤ → ℂ)
    (hp0 : ∀ u ∈ T, u ∉ A → ∀ b ∈ B, p u b = 0) (hq0 : ∀ u ∈ T, u ∉ A → ∀ b ∈ B, q u b = 0)
    (hP : ∀ v ∈ A ∪ B, P (g v) - ∑ u ∈ T ∪ B, p u v • g u ∈ F₂)
    (hQ : ∀ v ∈ A ∪ B, Q (g v) - ∑ u ∈ T ∪ B, q u v • g u ∈ F₂) :
    (finrank ℂ (U ⧸ F) : ℂ) =
      ∑ u ∈ A, ∑ b ∈ B, (p u b * q b u - q u b * p b u) := by
  classical
  -- independence of `g_T` modulo `F`
  have hindT : ∀ μ : T → ℂ, ∑ i, μ i • g i ∈ F → μ = 0 := by
    intro μ hμ
    obtain ⟨ν, hν⟩ := hspan _ hμ
    let lam : ℤ → ℂ := fun a => if h : a ∈ T then μ ⟨a, h⟩ else -ν a
    have hsum : ∑ a ∈ T ∪ B, lam a • g a = ∑ i, μ i • g i - ∑ b ∈ B, ν b • g b := by
      rw [Finset.sum_union hTB, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · rw [← Finset.sum_coe_sort T]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [lam, i.2]
      · refine Finset.sum_congr rfl fun b hb => ?_
        have : b ∉ T := Finset.disjoint_right.1 hTB hb
        simp [lam, this, neg_smul]
    funext i
    have := hind lam (hsum ▸ hν) i (Finset.mem_union_left _ i.2)
    simpa [lam, i.2] using this
  have hindB : ∀ μ : B → ℂ, ∑ i, μ i • g i ∈ F₂ → μ = 0 := by
    intro μ hμ
    let lam : ℤ → ℂ := fun a => if h : a ∈ B then μ ⟨a, h⟩ else 0
    have hsum : ∑ a ∈ T ∪ B, lam a • g a = ∑ i, μ i • g i := by
      rw [Finset.sum_union hTB, Finset.sum_eq_zero (fun a ha => by
        simp [lam, Finset.disjoint_left.1 hTB ha]), zero_add, ← Finset.sum_coe_sort B]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [lam, i.2]
    funext i
    have := hind lam (hsum ▸ hμ) i (Finset.mem_union_right _ i.2)
    simpa [lam, i.2] using this
  obtain ⟨s, hs, hsg⟩ := exists_section F (fun i : T => g i) hindT
  obtain ⟨κ, hκ⟩ := exists_coord F₂ (fun i : B => g i) hindB
  set mk := F.mkQ
  -- `κ` on `F`
  have hκF : ∀ z ∈ F, ∀ ν : ℤ → ℂ, z - ∑ b ∈ B, ν b • g b ∈ F₂ → κ z = fun i : B => ν i := by
    intro z _ ν hν
    have := hκ (fun i : B => ν i) _ hν
    rw [← Finset.sum_coe_sort B] at this
    simpa using this
  set r : U →ₗ[ℂ] U := LinearMap.id - s ∘ₗ mk
  have hr : ∀ z, r z ∈ F := by
    intro z
    have : mk (r z) = 0 := by
      simp only [r, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, hs,
        sub_self]
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  set LB := lcomb (fun i : B => g i)
  -- `mk ∘ P` on `F` factors through the coordinates
  have hfac : ∀ (X : U →ₗ[ℂ] U), (∀ x ∈ F₂, X x ∈ F) → ∀ z ∈ F, mk (X z) = mk (X (LB (κ z))) := by
    intro X hX z hz
    obtain ⟨ν, hν⟩ := hspan z hz
    rw [hκF z hz ν hν]
    have hLB : LB (fun i : B => ν i) = ∑ b ∈ B, ν b • g b := by
      simp only [LB, lcomb_apply]; rw [← Finset.sum_coe_sort B]
    rw [hLB]
    show mk (X z) = mk (X _)
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← map_sub]
    exact hX _ hν
  -- the identity on `U/F`
  have hid : (LinearMap.id : (U ⧸ F) →ₗ[ℂ] (U ⧸ F)) =
      (mk ∘ₗ P ∘ₗ s) ∘ₗ (mk ∘ₗ Q ∘ₗ s) - (mk ∘ₗ Q ∘ₗ s) ∘ₗ (mk ∘ₗ P ∘ₗ s) +
      ((mk ∘ₗ P ∘ₗ LB) ∘ₗ (κ ∘ₗ r ∘ₗ Q ∘ₗ s) - (mk ∘ₗ Q ∘ₗ LB) ∘ₗ (κ ∘ₗ r ∘ₗ P ∘ₗ s)) := by
    refine LinearMap.ext fun y => ?_
    have e1 := hfac P hPF₂ (r (Q (s y))) (hr _)
    have e2 := hfac Q hQF₂ (r (P (s y))) (hr _)
    simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
    rw [← e1, ← e2]
    conv_lhs => rw [← hs y, ← hPQ (s y)]
    simp only [r, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
    abel
  have htr := congrArg (LinearMap.trace ℂ _) hid
  rw [LinearMap.trace_id, map_add, map_sub, map_sub,
    LinearMap.trace_comp_comm' (mk ∘ₗ Q ∘ₗ s) (mk ∘ₗ P ∘ₗ s), sub_self, zero_add,
    LinearMap.trace_comp_comm' (κ ∘ₗ r ∘ₗ Q ∘ₗ s) (mk ∘ₗ P ∘ₗ LB),
    LinearMap.trace_comp_comm' (κ ∘ₗ r ∘ₗ P ∘ₗ s) (mk ∘ₗ Q ∘ₗ LB)] at htr
  rw [htr]
  -- the entries
  have hsP : ∀ (X : U →ₗ[ℂ] U) (x : ℤ → ℤ → ℂ), (∀ u ∈ T, u ∉ A → ∀ b ∈ B, x u b = 0) →
      (∀ v ∈ A ∪ B, X (g v) - ∑ u ∈ T ∪ B, x u v • g u ∈ F₂) →
      ∀ b ∈ B, s (mk (X (g b))) = ∑ u ∈ A, x u b • g u := by
    intro X x hx0 hX b hb
    have h1 : mk (X (g b)) = ∑ u ∈ T, x u b • mk (g u) := by
      have hm := hX b (Finset.mem_union_right _ hb)
      have hBF : ∑ u ∈ B, x u b • g u ∈ F := F.sum_mem fun u hu => F.smul_mem _ (hgB u hu)
      rw [Finset.sum_union hTB] at hm
      have : X (g b) - ∑ u ∈ T, x u b • g u ∈ F := by
        have := F.add_mem (hF₂ hm) hBF
        rwa [sub_add_eq_sub_sub, sub_add_cancel] at this
      rw [← sub_eq_zero]
      have h0 : mk (X (g b) - ∑ u ∈ T, x u b • g u) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact this
      simpa [map_sub, map_sum, map_smul] using h0
    rw [h1, map_sum]
    rw [← Finset.sum_subset hAT (fun u hu huA => by rw [hx0 u hu huA b hb, zero_smul, map_zero])]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [map_smul]
    congr 1
    exact hsg ⟨u, hAT hu⟩
  have hrQ : ∀ (X : U →ₗ[ℂ] U) (x : ℤ → ℤ → ℂ),
      (∀ v ∈ A ∪ B, X (g v) - ∑ u ∈ T ∪ B, x u v • g u ∈ F₂) →
      ∀ u ∈ A, κ (r (X (g u))) = fun i : B => x i u := by
    intro X x hX u hu
    have hm := hX u (Finset.mem_union_left _ hu)
    have hsx : s (mk (X (g u))) = ∑ y ∈ T, x y u • g y := by
      have hBF : ∑ y ∈ B, x y u • g y ∈ F := F.sum_mem fun y hy => F.smul_mem _ (hgB y hy)
      have h1 : mk (X (g u)) = ∑ y ∈ T, x y u • mk (g y) := by
        rw [Finset.sum_union hTB] at hm
        have : X (g u) - ∑ y ∈ T, x y u • g y ∈ F := by
          have := F.add_mem (hF₂ hm) hBF
          rwa [sub_add_eq_sub_sub, sub_add_cancel] at this
        rw [← sub_eq_zero]
        have h0 : mk (X (g u) - ∑ y ∈ T, x y u • g y) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact this
        simpa [map_sub, map_sum, map_smul] using h0
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [map_smul]
      congr 1
      exact hsg ⟨y, hy⟩
    refine hκF _ (hr _) (fun y => x y u) ?_
    simp only [r, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hsx]
    rw [Finset.sum_union hTB] at hm
    convert hm using 1
    abel
  rw [trace_pi_aux, trace_pi_aux, ← Finset.sum_sub_distrib]
  conv_rhs => rw [Finset.sum_comm, ← Finset.sum_coe_sort B]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.comp_apply]
  rw [show LB (Pi.single i 1) = g i from lcomb_single _ i, hsP P p hp0 hP i i.2,
    hsP Q q hq0 hQ i i.2, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, hrQ Q q hQ u hu, hrQ P p hP u hu]

end DC1.Indicial
