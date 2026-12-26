import DC1.Indicial.Boundary
import DC1.Indicial.Rational

/-!
# `e = 1`: all roots of `f` lie in one class `β₀ + ℤ` (Corollary `cor:rational`, `e = 1`)

For a root `z` of `f`, `S(z) = Sb z P Q i` is a nonzero closed `B`-stable subspace, hence a
lattice (value group `ℤ`); the trace formula on it gives `rank Y_N = z + N + c` with `c` from
`F = X + c`, independent of `z`.
-/

noncomputable section

namespace DC1.Indicial

open DC1 Polynomial

variable (P Q : Rt)

theorem lowerBd_mono {L : Rt} {s s' : ℤ} (h : LowerBd L s) (hs : s' ≤ s) : LowerBd L s' :=
  fun j k hk => h j k (by omega)

theorem exists_lowerBd_nat (L : Rt) : ∃ b : ℕ, LowerBd L (-(b : ℤ)) := by
  obtain ⟨s₀, h⟩ := exists_lowerBd L
  exact ⟨(-s₀).toNat, lowerBd_mono h (by omega)⟩

/-- No nonzero finite-dimensional `B`-stable subspace of `T_β` (`[P, Q] = 1`). -/
theorem eq_bot_of_finite (β : ℂ) (W : Submodule ℂ (TV ℂ)) [FiniteDimensional ℂ W]
    (hPW : ∀ x ∈ W, actK β P x ∈ W) (hQW : ∀ x ∈ W, actK β Q x ∈ W) (hPQ : P * Q - Q * P = 1) :
    W = ⊥ := by
  let p : Module.End ℂ W := (actK β P).restrict hPW
  let q : Module.End ℂ W := (actK β Q).restrict hQW
  have hpq : p * q - q * p = 1 := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    have := congrFun (congrArg DFunLike.coe (congrArg (actK β) hPQ)) (x : TV ℂ)
    simpa [p, q, actK_sub, actK_mul, actK_one] using this
  have h0 := finrank_eq_zero_of_comm p q hpq
  rwa [Submodule.finrank_eq_zero] at h0

/-- A nonzero `B`-stable subspace of `T_β` bounded below has unit positions arbitrarily high. -/
theorem unb_of_ne_zero (β : ℂ) (W : Submodule ℂ (TV ℂ)) (hPW : ∀ x ∈ W, actK β P x ∈ W)
    (hQW : ∀ x ∈ W, actK β Q x ∈ W) (hPQ : P * Q - Q * P = 1) (i : ℤ) (hlo : ∀ x ∈ W, Ge i x)
    (hne : ∃ x ∈ W, x ≠ 0) : ∀ M : ℤ, ∃ n ≥ M, UnitPos W n := by
  by_contra hc
  push_neg at hc
  obtain ⟨M, hM⟩ := hc
  have hzero : ∀ x ∈ W, Ge M x → x = 0 := by
    intro x hx hge
    by_contra hx0
    obtain ⟨n, hn, hcn⟩ := exists_low x hx0
    have hnM : M ≤ n := by
      by_contra h; exact hcn (hge n (by omega))
    exact hM n hnM ⟨x, hx, hn, isUnit_iff_ne_zero.mpr hcn⟩
  let f : W →ₗ[ℂ] (Finset.Ico i M → ℂ) :=
    { toFun := fun x n => cf (x : TV ℂ) n
      map_add' := fun x y => by funext n; simp
      map_smul' := fun c x => by funext n; simp [cf_smulK] }
  have hf : Function.Injective f := by
    intro x y hxy
    have h0 := hzero _ (W.sub_mem x.2 y.2) (fun n hn => by
      rw [cf_sub]
      by_cases h1 : n < i
      · rw [hlo _ x.2 n h1, hlo _ y.2 n h1, sub_zero]
      · have := congrFun hxy ⟨n, Finset.mem_Ico.mpr ⟨by omega, hn⟩⟩
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk] at this
        rw [this, sub_self])
    exact Subtype.ext (sub_eq_zero.mp h0)
  haveI : FiniteDimensional ℂ W := Module.Finite.of_injective f hf
  have h0 := eq_bot_of_finite P Q β W hPW hQW hPQ
  obtain ⟨x, hx, hx0⟩ := hne
  exact hx0 (by rw [h0] at hx; exact (Submodule.mem_bot ℂ).mp hx)

variable {P Q}

/-- At a root `z` of `f`, `S(z)` is a lattice containing `ker P`. -/
theorem lattice_at_root (hPQ : P * Q - Q * P = 1) (w : ℕ) (hw : 0 < w)
    (hlow : HasLowestShift P (-(w : ℤ))) (hvg : AddSubgroup.closure (shiftSet P Q) = ⊤) (z : ℂ)
    (hz : (shiftPoly P (-(w : ℤ))).eval z = 0) :
    ∃ i K : ℤ, (∀ x ∈ Sb z P Q i, Ge i x) ∧ (∀ v, Ge K v → v ∈ Sb z P Q i) ∧
      (∀ u, act (scalN z) P u = 0 → u ∈ Sb z P Q i) ∧
      (∀ m < i, (shiftPoly P (-(w : ℤ))).eval (z + m) ≠ 0) := by
  obtain ⟨i, M, -, hwin⟩ := exists_window hlow.1 z
  have hinj : ∀ m < i, Function.Injective (lowC (scalN z) P (-(w : ℤ)) m) := by
    intro m hm v v' hvv
    rw [lowC_scalN, lowC_scalN] at hvv
    have hne : (shiftPoly P (-(w : ℤ))).eval (z + m) ≠ 0 := fun h => by
      have := (hwin m h).1; omega
    exact mul_left_cancel₀ hne hvv
  have hker : ∀ u, act (scalN z) P u = 0 → u ∈ Sb z P Q i := fun u hu =>
    genKer_le_Sb z P Q i hPQ hlow (by omega) hinj ⟨1, by simpa using hu⟩
  refine ⟨i, ?_⟩
  have hlo : ∀ x ∈ Sb z P Q i, Ge i x := fun x hx => Sb_ge z P Q i hx
  have hstab : ∀ y ∈ Bt P Q, ∀ x ∈ Sb z P Q i, act (scalN z) y x ∈ Sb z P Q i :=
    fun y hy x hx => Sb_stable z P Q i hy hx
  obtain ⟨u, hu0, hu⟩ := exists_ker_of_root z P _ hlow hz
  have hunb := unb_of_ne_zero P Q z (Sb z P Q i) (fun x hx => hstab P (P_mem_Bt P Q) x hx)
    (fun x hx => hstab Q (Q_mem_Bt P Q) x hx) hPQ i hlo ⟨u, hker u hu, hu0⟩
  have hunit : ∀ g : ℂ[X], g ≠ 0 → ∃ B : ℤ, ∀ n ≥ B, IsUnit (aeval z (g.comp (shX n))) := by
    intro g hg
    obtain ⟨_, Mg, -, hwg⟩ := exists_window hg z
    refine ⟨Mg, fun n hn => isUnit_iff_ne_zero.mpr ?_⟩
    rw [coe_aeval_eq_eval, eval_comp]
    simp only [shX, eval_add, eval_X, eval_C]
    intro h; have := (hwg n h).2; omega
  obtain ⟨K, hK⟩ := lattice_of_unbounded z P Q (Sb z P Q i) hstab
    (fun v hv => Sb_closed z P Q i hv) hvg hunit w hw hlow hunb
  exact ⟨K, hlo, hK, hker, fun m hm h => by have := (hwin m h).1; omega⟩

/-- `e = 1`: all roots of `f` lie in one class: there is `c` with `z + c ∈ ℤ` for every root. -/
theorem roots_one_class (hPQ : P * Q - Q * P = 1) (w : ℕ) (hw : 0 < w)
    (hlow : HasLowestShift P (-(w : ℤ))) (hvg : AddSubgroup.closure (shiftSet P Q) = ⊤) :
    ∃ c : ℂ, ∀ z, (shiftPoly P (-(w : ℤ))).eval z = 0 → ∃ n : ℤ, z + c = n := by
  obtain ⟨b, hQb⟩ := exists_lowerBd_nat Q
  have hPa : LowerBd P (-(w : ℤ)) := HasLowestShift.lowerBd hlow
  have hstabP : ∀ z i, ∀ x ∈ Sb z P Q i, actK z P x ∈ Sb z P Q i :=
    fun z i x hx => Sb_stable z P Q i (P_mem_Bt P Q) hx
  have hstabQ : ∀ z i, ∀ x ∈ Sb z P Q i, actK z Q x ∈ Sb z P Q i :=
    fun z i x hx => Sb_stable z P Q i (Q_mem_Bt P Q) hx
  by_cases hroot : ∃ z₀, (shiftPoly P (-(w : ℤ))).eval z₀ = 0
  · obtain ⟨z₀, hz₀⟩ := hroot
    obtain ⟨i₀, K₀, hlo₀, hK₀, -, -⟩ := lattice_at_root hPQ w hw hlow hvg z₀ hz₀
    obtain ⟨c, hc⟩ := bdF_eq_X_add_C P Q (Sb z₀ P Q i₀) i₀ hlo₀ z₀ hPQ w b hPa hQb
      (hstabP z₀ i₀) (hstabQ z₀ i₀) K₀ hK₀
    refine ⟨c, fun z hz => ?_⟩
    obtain ⟨i, K, hlo, hK, -, -⟩ := lattice_at_root hPQ w hw hlow hvg z hz
    haveI := Yc_finite (Sb z P Q i) i hlo K
    have h := trace_formula_poly z P Q (Sb z P Q i) K hK (hstabP z i) (hstabQ z i) hPQ w b
      hPa hQb
    rw [hc, coe_aeval_eq_eval, eval_comp] at h
    simp only [eval_add, eval_X, eval_C] at h
    refine ⟨(Module.finrank ℂ (Yc (Sb z P Q i) K) : ℤ) - K, ?_⟩
    push_cast
    rw [h]; ring
  · push_neg at hroot
    exact ⟨0, fun z hz => absurd hz (hroot z)⟩

end DC1.Indicial
