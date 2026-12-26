import DC1.CoverGm.Infty

/-!
# The filtration `W N` of functions with poles of order `≤ N` over `0` and `∞`
-/

namespace DC1.CoverGmAux

open Polynomial FunctionField IsDedekindDomain WithZero

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Algebra ℂ F] [Algebra ℂ[X] F] [IsScalarTower ℂ ℂ[X] F]
  [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ[X] (RatFunc ℂ) F] [FunctionField ℂ F]

local notation "ξ" => (algebraMap ℂ[X] F X)
local notation "tF" => Finf.toFinf F

theorem xi_ne_zero : (algebraMap ℂ[X] F X) ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) F]
  simp [RatFunc.algebraMap_X, RatFunc.X_ne_zero]

/-- The identity `F → Finf F` as a ring hom. -/
def toFinfHom : F →+* Finf F := RingHom.id F

theorem toFinfHom_apply (a : F) : toFinfHom a = tF a := rfl

theorem algebraMap_eq_aeval_xi (q : ℂ[X]) : algebraMap ℂ[X] F q = aeval ξ q := by
  rw [aeval_algebraMap_apply, aeval_X_left_apply]

theorem toFinf_mul (a b : F) : tF (a * b) = tF a * tF b := rfl
theorem toFinf_add (a b : F) : tF (a + b) = tF a + tF b := rfl
theorem toFinf_inv (a : F) : tF a⁻¹ = (tF a)⁻¹ := rfl
theorem toFinf_pow (a : F) (n : ℕ) : tF (a ^ n) = (tF a) ^ n := rfl
theorem toFinf_neg (a : F) : tF (-a) = -(tF a) := rfl
theorem toFinf_const (c : ℂ) : tF (algebraMap ℂ F c) = algebraMap ℂ (Finf F) c := rfl
theorem toFinf_aeval (z : F) (p : ℂ[X]) : tF (aeval z p) = aeval (tF z) p := rfl

/-- In `Finf F`, the image of `X` is `ξ⁻¹`. -/
theorem eta_eq : algebraMap ℂ[X] (Finf F) X = tF (algebraMap ℂ[X] F X)⁻¹ := by
  rw [Finf.algebraMap_poly, aeval_X, algebraMap_X_inv]; rfl

/-- The filtration. -/
def W (N : ℕ) : Submodule ℂ F where
  carrier := {x | (∀ w : HeightOneSpectrum (ringOfIntegers ℂ F),
      w.asIdeal.under ℂ[X] ≠ Ideal.span {X} → w.valuation F x ≤ 1) ∧
    (∀ w : HeightOneSpectrum (ringOfIntegers ℂ F),
      w.asIdeal.under ℂ[X] = Ideal.span {X} → w.valuation F (ξ ^ N * x) ≤ 1) ∧
    (∀ Q : HeightOneSpectrum (ringOfIntegers ℂ (Finf F)),
      Q.asIdeal.under ℂ[X] = Ideal.span {X} → Q.valuation (Finf F) (tF (ξ⁻¹ ^ N * x)) ≤ 1)}
  add_mem' := by
    rintro x y ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
    refine ⟨fun w hw => ?_, fun w hw => ?_, fun Q hQ => ?_⟩
    · exact (Valuation.map_add _ _ _).trans (max_le (hx1 w hw) (hy1 w hw))
    · rw [mul_add]; exact (Valuation.map_add _ _ _).trans (max_le (hx2 w hw) (hy2 w hw))
    · rw [mul_add, toFinf_add]
      exact (Valuation.map_add _ _ _).trans (max_le (hx3 Q hQ) (hy3 Q hQ))
  zero_mem' := by
    refine ⟨fun w _ => by simp, fun w _ => by simp, fun Q _ => ?_⟩
    rw [mul_zero]; exact (map_zero (Q.valuation (Finf F))).le.trans zero_le
  smul_mem' := by
    rintro c x ⟨hx1, hx2, hx3⟩
    refine ⟨fun w hw => ?_, fun w hw => ?_, fun Q hQ => ?_⟩
    · rw [Algebra.smul_def, map_mul]
      calc _ ≤ 1 * 1 := mul_le_mul' (val_const_le_one w c) (hx1 w hw)
        _ = 1 := one_mul 1
    · rw [Algebra.smul_def, mul_left_comm, map_mul]
      calc _ ≤ 1 * 1 := mul_le_mul' (val_const_le_one w c) (hx2 w hw)
        _ = 1 := one_mul 1
    · rw [Algebra.smul_def, mul_left_comm, toFinf_mul, map_mul, toFinf_const]
      calc _ ≤ 1 * 1 := mul_le_mul' (val_const_le_one Q c) (hx3 Q hQ)
        _ = 1 := one_mul 1

theorem mem_W {N : ℕ} {x : F} : x ∈ W N ↔ (∀ w : HeightOneSpectrum (ringOfIntegers ℂ F),
      w.asIdeal.under ℂ[X] ≠ Ideal.span {X} → w.valuation F x ≤ 1) ∧
    (∀ w : HeightOneSpectrum (ringOfIntegers ℂ F),
      w.asIdeal.under ℂ[X] = Ideal.span {X} → w.valuation F (ξ ^ N * x) ≤ 1) ∧
    (∀ Q : HeightOneSpectrum (ringOfIntegers ℂ (Finf F)),
      Q.asIdeal.under ℂ[X] = Ideal.span {X} → Q.valuation (Finf F) (tF (ξ⁻¹ ^ N * x)) ≤ 1) :=
  Iff.rfl

/-- Valuation of `ξ` in `Finf F` at a place not over `(X)`. -/
theorem val_xi_inf_of_not_over (Q : HeightOneSpectrum (ringOfIntegers ℂ (Finf F)))
    (hQ : Q.asIdeal.under ℂ[X] ≠ Ideal.span {X}) : Q.valuation (Finf F) (tF ξ) = 1 := by
  have h1 : Q.valuation (Finf F) (algebraMap ℂ[X] (Finf F) X) = 1 := by
    rw [IsScalarTower.algebraMap_apply ℂ[X] (ringOfIntegers ℂ (Finf F)) (Finf F),
      HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    intro hX
    apply hQ
    have hXu : X ∈ Q.asIdeal.under ℂ[X] := hX
    have hmax : (Ideal.span {(X : ℂ[X])}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
    exact (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
      ((Ideal.span_singleton_le_iff_mem _).2 hXu)).symm
  rw [eta_eq, toFinf_inv, map_inv₀] at h1
  exact inv_eq_one.1 h1

/-- An element of `B` integral at the places of `Finf F` over `(X)` is integral over `ℂ[ξ⁻¹]`. -/
theorem isIntegral_inf (y : F) (hy : IsIntegral ℂ[X] y)
    (hQ : ∀ Q : HeightOneSpectrum (ringOfIntegers ℂ (Finf F)),
      Q.asIdeal.under ℂ[X] = Ideal.span {X} → Q.valuation (Finf F) (tF y) ≤ 1) :
    IsIntegral ℂ[X] (tF y) := by
  have hmem := HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := ringOfIntegers ℂ (Finf F)) (Finf F) (tF y) (fun Q => ?_)
  · obtain ⟨b, hb⟩ := hmem
    rw [← hb]
    exact (b.2 : IsIntegral ℂ[X] (b : Finf F))
  by_cases hQX : Q.asIdeal.under ℂ[X] = Ideal.span {X}
  · exact hQ Q hQX
  obtain ⟨p, hpm, hp⟩ := hy
  refine val_le_of_monic_root (Q.valuation (Finf F))
    (p.map (toFinfHom.comp (algebraMap ℂ[X] F))) (hpm.map _) _ ?_ 1 le_rfl (fun i => ?_)
  · rw [eval_map, ← toFinfHom_apply, ← hom_eval₂, hp, map_zero]
  · rw [coeff_map, RingHom.comp_apply, toFinfHom_apply, algebraMap_eq_aeval_xi, toFinf_aeval]
    have := val_aeval_le (Q.valuation (Finf F)) (fun c => val_const_le_one Q c) (tF ξ) 1 le_rfl
      (val_xi_inf_of_not_over Q hQX).le (p.coeff i)
    rwa [one_pow] at this

theorem val_eta_le_one (Q : HeightOneSpectrum (ringOfIntegers ℂ (Finf F))) :
    Q.valuation (Finf F) (tF ξ⁻¹) ≤ 1 := by
  rw [← eta_eq]; exact val_poly_le_one Q X

theorem val_xi_not_over (w : HeightOneSpectrum (ringOfIntegers ℂ F))
    (hw : w.asIdeal.under ℂ[X] ≠ Ideal.span {X}) : w.valuation F ξ = 1 := by
  rw [IsScalarTower.algebraMap_apply ℂ[X] (ringOfIntegers ℂ F) F,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  intro hX
  apply hw
  have hXu : X ∈ w.asIdeal.under ℂ[X] := hX
  have hmax : (Ideal.span {(X : ℂ[X])}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  exact (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
    ((Ideal.span_singleton_le_iff_mem _).2 hXu)).symm

theorem W_mono {N M : ℕ} (h : N ≤ M) : W (F := F) N ≤ W M := by
  intro x hx
  obtain ⟨hx1, hx2, hx3⟩ := mem_W.1 hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  refine mem_W.2 ⟨hx1, fun w hw => ?_, fun Q hQ => ?_⟩
  · rw [pow_add, mul_comm (ξ ^ N), mul_assoc, map_mul]
    calc _ ≤ 1 * 1 := mul_le_mul' (by rw [map_pow]; exact pow_le_one' (val_poly_le_one w X) _)
          (hx2 w hw)
      _ = 1 := one_mul 1
  · rw [pow_add, mul_comm (ξ⁻¹ ^ N), mul_assoc, toFinf_mul, map_mul]
    calc _ ≤ 1 * 1 := mul_le_mul' (by rw [toFinf_pow, map_pow]; exact pow_le_one' (val_eta_le_one Q) _)
          (hx3 Q hQ)
      _ = 1 := one_mul 1

theorem W_mul {N M : ℕ} {x y : F} (hx : x ∈ W N) (hy : y ∈ W M) : x * y ∈ W (N + M) := by
  obtain ⟨hx1, hx2, hx3⟩ := mem_W.1 hx
  obtain ⟨hy1, hy2, hy3⟩ := mem_W.1 hy
  refine mem_W.2 ⟨fun w hw => ?_, fun w hw => ?_, fun Q hQ => ?_⟩
  · rw [map_mul]
    calc _ ≤ 1 * 1 := mul_le_mul' (hx1 w hw) (hy1 w hw)
      _ = 1 := one_mul 1
  · rw [show ξ ^ (N + M) * (x * y) = (ξ ^ N * x) * (ξ ^ M * y) by ring, map_mul]
    calc _ ≤ 1 * 1 := mul_le_mul' (hx2 w hw) (hy2 w hw)
      _ = 1 := one_mul 1
  · rw [show ξ⁻¹ ^ (N + M) * (x * y) = (ξ⁻¹ ^ N * x) * (ξ⁻¹ ^ M * y) by ring, toFinf_mul,
      map_mul]
    calc _ ≤ 1 * 1 := mul_le_mul' (hx3 Q hQ) (hy3 Q hQ)
      _ = 1 := one_mul 1

theorem xi_mem_W : (ξ : F) ∈ W 1 := by
  refine mem_W.2 ⟨fun w _ => val_poly_le_one w X, fun w _ => ?_, fun Q _ => ?_⟩
  · rw [pow_one, map_mul]
    calc _ ≤ 1 * 1 := mul_le_mul' (val_poly_le_one w X) (val_poly_le_one w X)
      _ = 1 := one_mul 1
  · rw [pow_one, inv_mul_cancel₀ xi_ne_zero]
    exact (map_one (Q.valuation (Finf F))).le

theorem xi_inv_mem_W : (ξ⁻¹ : F) ∈ W 1 := by
  refine mem_W.2 ⟨fun w hw => ?_, fun w _ => ?_, fun Q _ => ?_⟩
  · rw [map_inv₀, val_xi_not_over w hw, inv_one]
  · rw [pow_one, mul_inv_cancel₀ xi_ne_zero, map_one]
  · rw [pow_one, toFinf_mul, map_mul]
    calc _ ≤ 1 * 1 := mul_le_mul' (val_eta_le_one Q) (val_eta_le_one Q)
      _ = 1 := one_mul 1

theorem B_sub_W (b : ringOfIntegers ℂ F) : ∃ N, (b : F) ∈ W N := by
  obtain ⟨p, hpm, hp⟩ := (b.2 : IsIntegral ℂ[X] (b : F))
  set N := (Finset.range (p.natDegree + 1)).sup (fun i => (p.coeff i).natDegree)
  have hN : ∀ i, (p.coeff i).natDegree ≤ N := by
    intro i
    by_cases hi : i ≤ p.natDegree
    · exact Finset.le_sup (f := fun i => (p.coeff i).natDegree)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]; simp
  refine ⟨N, mem_W.2 ⟨fun w _ => val_coe_le_one w b, fun w _ => ?_, fun Q _ => ?_⟩⟩
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * 1 := mul_le_mul' (pow_le_one' (val_poly_le_one w X) _) (val_coe_le_one w b)
      _ = 1 := one_mul 1
  · set γ0 := Q.valuation (Finf F) (tF ξ)
    have hγinv : Q.valuation (Finf F) (tF ξ⁻¹) = γ0⁻¹ := by rw [toFinf_inv, map_inv₀]
    have hγ0 : γ0 ≠ 0 := (Valuation.ne_zero_iff _).2 (xi_ne_zero (F := F))
    have hγ1 : 1 ≤ γ0 := by
      have := val_eta_le_one Q
      rw [hγinv, ← exp_log hγ0, ← exp_neg, ← exp_zero, exp_le_exp] at this
      rw [← exp_log hγ0, ← exp_zero, exp_le_exp]; omega
    have hb : Q.valuation (Finf F) (tF b) ≤ γ0 ^ N := by
      refine val_le_of_monic_root (Q.valuation (Finf F))
        (p.map (toFinfHom.comp (algebraMap ℂ[X] F))) (hpm.map _) _ ?_ _ (one_le_pow₀ hγ1)
        (fun i => ?_)
      · rw [eval_map, ← toFinfHom_apply, ← hom_eval₂, hp, map_zero]
      · rw [coeff_map, RingHom.comp_apply, toFinfHom_apply, algebraMap_eq_aeval_xi, toFinf_aeval]
        exact (val_aeval_le (Q.valuation (Finf F)) (fun c => val_const_le_one Q c) (tF ξ) γ0 hγ1
          le_rfl (p.coeff i)).trans (pow_le_pow_right₀ hγ1 (hN i))
    rw [toFinf_mul, map_mul, toFinf_pow, map_pow, hγinv]
    calc γ0⁻¹ ^ N * Q.valuation (Finf F) (tF b) ≤ γ0⁻¹ ^ N * γ0 ^ N := mul_le_mul_right hb _
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hγ0, one_pow]

theorem W_stable (D : Derivation ℤ F F)
    (hD : ∀ p : ℂ[X], D (algebraMap ℂ[X] F p) = algebraMap ℂ[X] F (X * derivative p))
    (hram : ∀ w : HeightOneSpectrum (ringOfIntegers ℂ F),
      w.asIdeal.under ℂ[X] ≠ Ideal.span {X} → w.asIdeal.ramificationIdx ℂ[X] = 1)
    {N : ℕ} {x : F} (hx : x ∈ W N) : D x ∈ W N := by
  obtain ⟨hx1, hx2, hx3⟩ := mem_W.1 hx
  refine mem_W.2 ⟨fun w hw => ?_, fun w hw => ?_, fun Q hQ => ?_⟩
  · exact val_D_le_one_of_unram D hD w hw (hram w hw) x (hx1 w hw)
  · rw [map_mul]
    refine le_trans ?_ (hx2 w hw)
    rw [map_mul]
    exact mul_le_mul_right (val_D_le_of_over_X D hD w hw x) _
  · rw [toFinf_mul, map_mul]
    refine le_trans ?_ (hx3 Q hQ)
    rw [toFinf_mul, map_mul]
    have h1 := val_D_le_of_over_X (Dinf D) (hDinf D hD) Q hQ (tF x)
    have h2 : Dinf D (tF x) = -(tF (D x)) := rfl
    rw [h2, Valuation.map_neg] at h1
    exact mul_le_mul_right h1 _

/-- `ξ^N x ∈ B` for `x ∈ W N`. -/
theorem xi_pow_mul_mem_B {N : ℕ} {x : F} (hx : x ∈ W N) :
    ξ ^ N * x ∈ (algebraMap (ringOfIntegers ℂ F) F).range := by
  obtain ⟨hx1, hx2, -⟩ := mem_W.1 hx
  refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := ringOfIntegers ℂ F) F _
    (fun w => ?_)
  by_cases hw : w.asIdeal.under ℂ[X] = Ideal.span {X}
  · exact hx2 w hw
  · rw [map_mul, map_pow, val_xi_not_over w hw, one_pow, one_mul]; exact hx1 w hw

theorem W_fg (N : ℕ) : (W (F := F) N).FG := by
  classical
  let Bp := ringOfIntegers ℂ F
  let bB := Module.Free.chooseBasis ℂ[X] Bp
  let M := 2 * N
  have hmon : (X ^ M : ℂ[X]).Monic := monic_X_pow M
  have hdeg : ∀ p : ℂ[X], modByMonicHom (X ^ M) p ∈ degreeLT ℂ M := by
    intro p
    rw [mem_degreeLT]
    have := degree_modByMonic_lt p hmon
    rwa [degree_X_pow] at this
  let f : Bp →ₗ[ℂ] (Module.Free.ChooseBasisIndex ℂ[X] Bp → degreeLT ℂ M) :=
    LinearMap.pi fun i => (LinearMap.codRestrict (degreeLT ℂ M) (modByMonicHom (X ^ M)) hdeg) ∘ₗ
      ((bB.coord i).restrictScalars ℂ)
  let g0 : Bp →ₗ[ℂ] F := (LinearMap.mulLeft ℂ (ξ⁻¹ ^ N)) ∘ₗ
    ((ringOfIntegers ℂ F).val.toLinearMap.restrictScalars ℂ)
  let V' : Submodule ℂ Bp := (W N).comap g0
  haveI : Module.Finite ℂ (degreeLT ℂ M) := Module.Finite.equiv (degreeLTEquiv ℂ M).symm
  have hs1 : (V'.map f).FG := IsNoetherian.noetherian _
  let e2 : Bp := algebraMap ℂ[X] Bp (X ^ M)
  have hs2 : (V' ⊓ LinearMap.ker f).FG := by
    refine Submodule.FG.of_le (Submodule.fg_span_singleton e2) ?_
    rintro b ⟨hbV, hbk⟩
    have hdvd : ∀ i, X ^ M ∣ bB.repr b i := by
      intro i
      have := congr_fun (LinearMap.mem_ker.1 hbk) i
      have h0 : (bB.repr b i) %ₘ X ^ M = 0 := by
        simpa [f, LinearMap.codRestrict] using congr_arg Subtype.val this
      exact (modByMonic_eq_zero_iff_dvd hmon).1 h0
    choose q hq using hdvd
    let b' : Bp := ∑ i, q i • bB i
    have hbb' : b = (X ^ M : ℂ[X]) • b' := by
      conv_lhs => rw [← bB.sum_repr b]
      simp only [b', Finset.smul_sum, hq, mul_smul]
    have hbF : (b : F) = ξ ^ M * (b' : F) := by
      rw [hbb', Subalgebra.coe_smul, Algebra.smul_def, map_pow]
    have hb'Q : ∀ Q : HeightOneSpectrum (ringOfIntegers ℂ (Finf F)),
        Q.asIdeal.under ℂ[X] = Ideal.span {X} → Q.valuation (Finf F) (tF (b' : F)) ≤ 1 := by
      intro Q hQ
      have := (mem_W.1 hbV).2.2 Q hQ
      change Q.valuation (Finf F) (tF (ξ⁻¹ ^ N * (ξ⁻¹ ^ N * (b : F)))) ≤ 1 at this
      rwa [hbF, show ξ⁻¹ ^ N * (ξ⁻¹ ^ N * (ξ ^ M * (b' : F))) = (b' : F) by
        have h0 := xi_ne_zero (F := F)
        rw [show M = N + N by omega, pow_add, inv_pow]
        field_simp] at this
    obtain ⟨c, hc⟩ := eq_const_of_isIntegral_both (b' : F) b'.2
      (isIntegral_inf (b' : F) b'.2 hb'Q)
    refine Submodule.mem_span_singleton.2 ⟨c, Subtype.ext ?_⟩
    rw [Subalgebra.coe_smul, hbF, hc, Algebra.smul_def, mul_comm]
    simp [e2]
  have hV' : V'.FG := Submodule.fg_of_fg_map_of_fg_inf_ker f hs1 hs2
  refine Submodule.FG.of_le (hV'.map g0) (fun x hx => ?_)
  obtain ⟨b, hb⟩ := xi_pow_mul_mem_B hx
  refine ⟨b, ?_, ?_⟩
  · have hg : g0 b = x := by
      change ξ⁻¹ ^ N * (b : F) = x
      rw [show (b : F) = algebraMap Bp F b from rfl, hb, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ xi_ne_zero, one_pow, one_mul]
    change g0 b ∈ W N
    rw [hg]; exact hx
  · change ξ⁻¹ ^ N * (b : F) = x
    rw [show (b : F) = algebraMap Bp F b from rfl, hb, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ xi_ne_zero, one_pow, one_mul]

end DC1.CoverGmAux
