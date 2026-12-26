import Mathlib

/-!
# Linear algebra for lattices (reusable)

* `K2_le` (Lemma `C:lem:K2`, abstract form): if `X, Y` act on `V` with `XY - YX = 1`, the subspaces
  `L₁, L₂` are stable, and `L₂ ⊆ L₁ + G` with `G` finite-dimensional, then `L₂ ⊆ L₁`.
  (For two lattices of `ℂ((u))` take `G = u^{-M}ℂ[[u]] ∩ (polynomials of degree < M)`.)
* `K2_eq` : two such subspaces, each within a finite-dimensional distance of the other, are equal.
* `trace_boundary` (Steps 2–3 of Lemma `C:lem:twlat`, abstract form): for a finite-dimensional
  `F ⊆ V` with a projection `p : V → F` (`p ∘ i = id`) commuting with `R`, and `R` commuting with
  `X, Y`, `XY - YX = 1`:
  `tr_F(p R i) = tr_F(p R X (1 - i p) Y i) - tr_F(p R Y (1 - i p) X i)`.
-/

namespace DC1.Lattice

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- No nonzero finite-dimensional space carries `XY - YX = 1` (trace). -/
theorem subsingleton_of_comm {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (X Y : W →ₗ[ℂ] W) (h : X * Y - Y * X = 1) : Subsingleton W := by
  have ht := congrArg (LinearMap.trace ℂ W) h
  rw [map_sub, LinearMap.trace_mul_comm, sub_self, LinearMap.trace_one] at ht
  have h0 : Module.finrank ℂ W = 0 := by exact_mod_cast ht.symm
  exact Module.finrank_zero_iff.1 h0

/-- **K2**, abstract form. -/
theorem K2_le (X Y : V →ₗ[ℂ] V) (h : X * Y - Y * X = 1) (L₁ L₂ G : Submodule ℂ V)
    [FiniteDimensional ℂ G]
    (h1X : ∀ u ∈ L₁, X u ∈ L₁) (h1Y : ∀ u ∈ L₁, Y u ∈ L₁)
    (h2X : ∀ u ∈ L₂, X u ∈ L₂) (h2Y : ∀ u ∈ L₂, Y u ∈ L₂) (hG : L₂ ≤ L₁ ⊔ G) : L₂ ≤ L₁ := by
  -- induced maps on `V ⧸ L₁`
  let Xq : (V ⧸ L₁) →ₗ[ℂ] (V ⧸ L₁) := L₁.mapQ L₁ X (fun u hu => h1X u hu)
  let Yq : (V ⧸ L₁) →ₗ[ℂ] (V ⧸ L₁) := L₁.mapQ L₁ Y (fun u hu => h1Y u hu)
  let W : Submodule ℂ (V ⧸ L₁) := L₂.map L₁.mkQ
  have hWfin : FiniteDimensional ℂ W := by
    have hle : W ≤ G.map L₁.mkQ := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨v, hv, g, hg, rfl⟩ := Submodule.mem_sup.1 (hG hu)
      refine ⟨g, hg, ?_⟩
      simp [(Submodule.Quotient.mk_eq_zero L₁).2 hv]
    exact Submodule.finiteDimensional_of_le hle
  have hWX : ∀ w ∈ W, Xq w ∈ W := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨X u, h2X u hu, by simp [Xq]⟩
  have hWY : ∀ w ∈ W, Yq w ∈ W := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨Y u, h2Y u hu, by simp [Yq]⟩
  let XW := Xq.restrict hWX
  let YW := Yq.restrict hWY
  have hcomm : XW * YW - YW * XW = 1 := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    rcases w with ⟨_, ⟨u, hu, rfl⟩⟩
    show Xq (Yq (L₁.mkQ u)) - Yq (Xq (L₁.mkQ u)) = L₁.mkQ u
    have := congrArg (fun f => f u) h
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply] at this
    simp only [Xq, Yq, Submodule.mkQ_apply, Submodule.mapQ_apply]
    rw [← Submodule.Quotient.mk_sub, this]
  have hsub := subsingleton_of_comm XW YW hcomm
  intro u hu
  have h0 : (⟨L₁.mkQ u, ⟨u, hu, rfl⟩⟩ : W) = 0 := Subsingleton.elim _ _
  have h0' : L₁.mkQ u = 0 := congrArg Subtype.val h0
  exact (Submodule.Quotient.mk_eq_zero L₁).1 h0'

/-- **K2**: two stable subspaces at finite distance from each other are equal. -/
theorem K2_eq (X Y : V →ₗ[ℂ] V) (h : X * Y - Y * X = 1) (L₁ L₂ G₁ G₂ : Submodule ℂ V)
    [FiniteDimensional ℂ G₁] [FiniteDimensional ℂ G₂]
    (h1X : ∀ u ∈ L₁, X u ∈ L₁) (h1Y : ∀ u ∈ L₁, Y u ∈ L₁)
    (h2X : ∀ u ∈ L₂, X u ∈ L₂) (h2Y : ∀ u ∈ L₂, Y u ∈ L₂)
    (hG₂ : L₂ ≤ L₁ ⊔ G₂) (hG₁ : L₁ ≤ L₂ ⊔ G₁) : L₁ = L₂ :=
  le_antisymm (K2_le X Y h L₂ L₁ G₁ h2X h2Y h1X h1Y hG₁) (K2_le X Y h L₁ L₂ G₂ h1X h1Y h2X h2Y hG₂)

/-- Steps 2–3 of `C:lem:twlat`: the trace of `R` on a finite-dimensional piece is a boundary term. -/
theorem trace_boundary {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (i : F →ₗ[ℂ] V) (p : V →ₗ[ℂ] F) (hpi : p ∘ₗ i = LinearMap.id)
    (X Y R : V →ₗ[ℂ] V) (h : X * Y - Y * X = 1) (hRX : R * X = X * R) (hRY : R * Y = Y * R)
    (hRp : R ∘ₗ i ∘ₗ p = i ∘ₗ p ∘ₗ R) :
    trace ℂ F (p ∘ₗ R ∘ₗ i) =
      trace ℂ F (p ∘ₗ R ∘ₗ X ∘ₗ (LinearMap.id - i ∘ₗ p) ∘ₗ Y ∘ₗ i) -
        trace ℂ F (p ∘ₗ R ∘ₗ Y ∘ₗ (LinearMap.id - i ∘ₗ p) ∘ₗ X ∘ₗ i) := by
  set ρ := p ∘ₗ R ∘ₗ i
  set A := p ∘ₗ X ∘ₗ i
  set B := p ∘ₗ Y ∘ₗ i
  have hpi' : ∀ f, p (i f) = f := fun f => congrArg (fun g => g f) hpi
  have hRp' : ∀ v, R (i (p v)) = i (p (R v)) := fun v => congrArg (fun g => g v) hRp
  have hRX' : ∀ v, R (X v) = X (R v) := fun v => congrArg (fun g => g v) hRX
  have hRY' : ∀ v, R (Y v) = Y (R v) := fun v => congrArg (fun g => g v) hRY
  have hρA : p ∘ₗ R ∘ₗ X ∘ₗ i = ρ ∘ₗ A := by
    ext f; simp only [LinearMap.comp_apply, ρ, A]; rw [hRp', hpi']
  have hρB : p ∘ₗ R ∘ₗ Y ∘ₗ i = ρ ∘ₗ B := by
    ext f; simp only [LinearMap.comp_apply, ρ, B]; rw [hRp', hpi']
  have hAρ : A ∘ₗ ρ = ρ ∘ₗ A := by
    rw [← hρA]
    ext f; simp only [LinearMap.comp_apply, ρ, A]
    rw [← hRp', hpi', hRX']
  -- split `XY = X(ip)Y + X(1-ip)Y`
  have hsplit : ∀ S T : V →ₗ[ℂ] V, p ∘ₗ R ∘ₗ S ∘ₗ T ∘ₗ i =
      (p ∘ₗ R ∘ₗ S ∘ₗ i) ∘ₗ (p ∘ₗ T ∘ₗ i) +
        p ∘ₗ R ∘ₗ S ∘ₗ (LinearMap.id - i ∘ₗ p) ∘ₗ T ∘ₗ i := by
    intro S T
    ext f
    simp
  have hXY := hsplit X Y
  have hYX := hsplit Y X
  rw [hρA] at hXY
  rw [hρB] at hYX
  -- `p R (XY - YX) i = ρ`
  have hcomm : p ∘ₗ R ∘ₗ X ∘ₗ Y ∘ₗ i - p ∘ₗ R ∘ₗ Y ∘ₗ X ∘ₗ i = ρ := by
    have h' : X ∘ₗ Y - Y ∘ₗ X = LinearMap.id := h
    ext f
    have := congrArg (fun g => p (R (g (i f)))) h'
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub] at this
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, ρ]
    exact this
  -- traces
  have htr : trace ℂ F ((ρ ∘ₗ A) ∘ₗ B) = trace ℂ F ((ρ ∘ₗ B) ∘ₗ A) := by
    rw [← hAρ, LinearMap.comp_assoc]
    exact LinearMap.trace_comp_comm' (ρ ∘ₗ B) A
  rw [← hcomm, hXY, hYX]
  simp only [map_sub, map_add]
  rw [htr]
  abel

end DC1.Lattice
