import DC1.Reduction.Normalise
import DC1.Aprime.K4

/-!
# Normalisation `ι(W₀) = 0` (Lemmas `C:lem:W`(1), `C:lem:norm`)

For a realised element, `dim (trunc_N W) - N` is eventually constant (`= ι(W₀)`): the orders at `0`
of the nonzero elements of `W` are bounded below (`Aprime.Wsp_bdd`) and contain every large
integer (`Aprime.Wsp_large`), so each step `N → N+1` adds one dimension. Multiplying by `t^k`
replaces `W` by `t^k W` and shifts the truncations by `k`.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open DC1.Found

theorem coeff0_add' (f g : Kt) (n : ℤ) : coeff0 (f + g) n = coeff0 f n + coeff0 g n := by
  rw [coeff0_eq, map_add, HahnSeries.coeff_add, ← coeff0_eq, ← coeff0_eq]

theorem coeff0_smul' (c : ℂ) (f : Kt) (n : ℤ) : coeff0 (c • f) n = c * coeff0 f n := by
  rw [Algebra.smul_def, coeff0_eq, map_mul, IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Φ_poly,
    ← Polynomial.C_eq_algebraMap, ← monomial_zero_left, Φ_monomial, Nat.cast_zero,
    HahnSeries.coeff_single_mul, ← coeff0_eq, sub_zero]

/-- The truncation as a linear map. -/
def Tr (N : ℤ) : Kt →ₗ[ℂ] (ℤ → ℂ) where
  toFun := trunc0 N
  map_add' f g := by
    funext n; simp only [trunc0, Pi.add_apply, coeff0_add']; split_ifs <;> simp
  map_smul' c f := by
    funext n; simp only [trunc0, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, coeff0_smul']
    split_ifs <;> simp

theorem Tr_apply (N : ℤ) (f : Kt) (n : ℤ) : Tr N f n = if n < N then coeff0 f n else 0 := rfl

theorem span_trunc (N : ℤ) (W : Submodule ℂ Kt) :
    Submodule.span ℂ (trunc0 N '' (W : Set Kt)) = W.map (Tr N) := by
  show Submodule.span ℂ ((Tr N) '' (W : Set Kt)) = _
  rw [← Submodule.map_coe, Submodule.span_eq]

theorem coeff0_lt_ord0 {g : Kt} {n : ℤ} (hn : n < ord0 g) : coeff0 g n = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order hn

theorem coeff0_ord0 {g : Kt} (hg : g ≠ 0) : coeff0 g (ord0 g) ≠ 0 := by
  intro h
  exact ord0_ne_zero hg (HahnSeries.coeff_order_eq_zero.1 h)

section

variable {W : Submodule ℂ Kt}

theorem fd_map {B : ℤ} (hB : ∀ g ∈ W, Aprime.Van B g) (N : ℤ) :
    FiniteDimensional ℂ (W.map (Tr N)) := by
  classical
  set V := Submodule.span ℂ ((fun n : ℤ => (Pi.single n (1 : ℂ) : ℤ → ℂ)) ''
    ((Finset.Ico B N : Finset ℤ) : Set ℤ))
  have hV : FiniteDimensional ℂ V :=
    FiniteDimensional.span_of_finite ℂ ((Finset.Ico B N).finite_toSet.image _)
  refine Submodule.finiteDimensional_of_le (S₂ := V) ?_
  rintro _ ⟨g, hg, rfl⟩
  have heq : Tr N g = ∑ n ∈ Finset.Ico B N, Tr N g n • (Pi.single n (1 : ℂ) : ℤ → ℂ) := by
    funext m
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_Ico]
    split_ifs with hm
    · rfl
    · rw [Tr_apply]
      split_ifs with hm'
      · exact hB g hg m (by omega)
      · rfl
  rw [heq]
  exact Submodule.sum_mem _ fun n hn =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, by simpa using hn, rfl⟩)

/-- `g ↦ (g|_{< N})`. -/
def cutN (N : ℤ) : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ) where
  toFun g n := if n < N then g n else 0
  map_add' f g := by funext n; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by funext n; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem cutN_Tr (N : ℤ) (f : Kt) : cutN N (Tr (N + 1) f) = Tr N f := by
  funext n; show (if n < N then Tr (N + 1) f n else 0) = Tr N f n
  rw [Tr_apply, Tr_apply]; split_ifs <;> first | rfl | omega

theorem finrank_step {B : ℤ} (hB : ∀ g ∈ W, Aprime.Van B g) (N : ℤ)
    (hN : ∃ g ∈ W, g ≠ 0 ∧ ord0 g = N) :
    Module.finrank ℂ (W.map (Tr (N + 1))) = Module.finrank ℂ (W.map (Tr N)) + 1 := by
  obtain ⟨g₀, hg₀, hg₀0, hord⟩ := hN
  have := fd_map hB N
  have := fd_map hB (N + 1)
  set U' := W.map (Tr (N + 1))
  set U := W.map (Tr N)
  have hmaps : ∀ u ∈ U', cutN N u ∈ U := by
    rintro _ ⟨f, hf, rfl⟩; exact ⟨f, hf, (cutN_Tr N f).symm⟩
  let F : U' →ₗ[ℂ] U × ℂ :=
    LinearMap.prod ((cutN N).restrict hmaps) ((LinearMap.proj N).comp U'.subtype)
  set c := coeff0 g₀ N
  have hc : c ≠ 0 := by show coeff0 g₀ N ≠ 0; rw [← hord]; exact coeff0_ord0 hg₀0
  have hcut0 : Tr N g₀ = 0 := by
    funext n; rw [Tr_apply]; split_ifs with h
    · exact coeff0_lt_ord0 (by omega)
    · rfl
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, hu⟩ h
    have h1 : cutN N u = 0 := congrArg (fun p => (p.1 : ℤ → ℂ)) h
    have h2 : u N = 0 := congrArg Prod.snd h
    obtain ⟨f, _, rfl⟩ := hu
    apply Subtype.ext
    funext n
    show Tr (N + 1) f n = 0
    rcases lt_trichotomy n N with hn | rfl | hn
    · have := congrFun h1 n
      simp only [cutN, LinearMap.coe_mk, AddHom.coe_mk, if_pos hn, Pi.zero_apply] at this
      exact this
    · exact h2
    · rw [Tr_apply, if_neg (by omega)]
  have hsurj : Function.Surjective F := by
    rintro ⟨⟨w, f, hf, rfl⟩, a⟩
    refine ⟨⟨Tr (N + 1) f + ((a - coeff0 f N) / c) • Tr (N + 1) g₀,
      add_mem (Submodule.mem_map_of_mem hf) (Submodule.smul_mem _ _ (Submodule.mem_map_of_mem hg₀))⟩,
      Prod.ext ?_ ?_⟩
    · apply Subtype.ext
      show cutN N (Tr (N + 1) f + ((a - coeff0 f N) / c) • Tr (N + 1) g₀) = Tr N f
      rw [map_add, map_smul, cutN_Tr, cutN_Tr, hcut0, smul_zero, add_zero]
    · show (Tr (N + 1) f + ((a - coeff0 f N) / c) • Tr (N + 1) g₀) N = a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Tr_apply,
        if_pos (show N < N + 1 by omega)]
      field_simp
      ring
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective F ⟨hinj, hsurj⟩), Module.finrank_prod,
    Module.finrank_self]

end

theorem act_ncR_mul_one (h : Kt) (L : Rt) : act (ncR h * L) 1 = h * act L 1 := by
  rw [map_mul, Module.End.mul_apply, Aprime.act_coeff]

theorem mem_form_hUnit {x : CElt} {h : Kt} {hh : h ≠ 0} {w : 𝒟} :
    w ∈ (x.form AlgEquiv.refl (hUnit h hh)).I ↔ ∃ z ∈ x.I, ιR (ncR h) * z = w := by
  rw [← SetLike.mem_coe, CElt.form_I, extAut_refl]; rfl

theorem Wsp_hUnit {x : CElt} (hx : x.Realised) (h : Kt) (hh : h ≠ 0) :
    Wsp (x.form AlgEquiv.refl (hUnit h hh)).I = (Wsp x.I).map (LinearMap.mulLeft ℂ h) := by
  unfold Wsp
  rw [Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨z, hz, hzL⟩ := mem_form_hUnit.1 hL
    obtain ⟨L', rfl⟩ := hx.1 z hz
    have hLL : L = ncR h * L' := ιR_injective (by rw [map_mul, hzL])
    exact ⟨act L' 1, ⟨L', hz, rfl⟩, by rw [hLL, act_ncR_mul_one]; rfl⟩
  · rintro ⟨_, ⟨L', hL', rfl⟩, rfl⟩
    exact ⟨ncR h * L', mem_form_hUnit.2 ⟨ιR L', hL', (map_mul _ _ _).symm⟩,
      by rw [act_ncR_mul_one]; rfl⟩

/-- The shift `g ↦ g(· - k)`. -/
def shiftL (k : ℤ) : (ℤ → ℂ) ≃ₗ[ℂ] (ℤ → ℂ) where
  toFun g n := g (n - k)
  invFun g n := g (n + k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv g := by funext n; simp
  right_inv g := by funext n; simp

theorem coeff0_tK_zpow_mul (k : ℤ) (f : Kt) (n : ℤ) :
    coeff0 (tK ^ k * f) n = coeff0 f (n - k) := by
  rw [coeff0_eq, map_mul, map_zpow₀, tK, Φ_poly, ← Polynomial.monomial_one_one_eq_X, Φ_monomial,
    Nat.cast_one, ← RatFunc.single_zpow, HahnSeries.coeff_single_mul, one_mul, ← coeff0_eq]

theorem Tr_comp_mul (k N : ℤ) :
    (Tr N).comp (LinearMap.mulLeft ℂ (tK ^ k)) = (shiftL k).toLinearMap.comp (Tr (N - k)) := by
  ext f n
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
    LinearEquiv.coe_coe]
  show Tr N (tK ^ k * f) n = Tr (N - k) f (n - k)
  rw [Tr_apply, Tr_apply, coeff0_tK_zpow_mul]
  split_ifs <;> first | rfl | omega

/-- Lemmas `C:lem:W`(1) and `C:lem:norm`: a realised element can be normalised to `ι(W₀) = 0`
by `h = t^k`. -/
theorem exists_indexZero {x : CElt} (hx : x.Realised) :
    ∃ k : ℤ, IndexZero (x.form AlgEquiv.refl (hUnit (tK ^ k) (tK_zpow_ne_zero k))).I := by
  obtain ⟨B, hB⟩ := Aprime.Wsp_bdd x hx
  obtain ⟨K₀, hK₀⟩ := Aprime.Wsp_large x hx
  set W := Wsp x.I
  set d : ℤ → ℤ := fun N => (Module.finrank ℂ (W.map (Tr N)) : ℤ)
  have hstep : ∀ j : ℕ, d (K₀ + j) = d K₀ + j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := finrank_step hB (K₀ + j) (hK₀ _ (by omega))
      simp only [d] at ih ⊢
      rw [show K₀ + ((j + 1 : ℕ) : ℤ) = K₀ + j + 1 by push_cast; ring, this]
      push_cast; linarith
  set ι := d K₀ - K₀
  have hd : ∀ N ≥ K₀, d N = N + ι := by
    intro N hN
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, N = K₀ + j := ⟨(N - K₀).toNat, by omega⟩
    rw [hstep]; simp only [ι]; ring
  refine ⟨ι, K₀ + ι, fun N hN => ?_⟩
  rw [span_trunc, Wsp_hUnit hx, ← Submodule.map_comp, Tr_comp_mul, Submodule.map_comp,
    LinearEquiv.finrank_map_eq]
  have := hd (N - ι) (by omega)
  simp only [d] at this
  rw [this]; ring

end DC1
