import DC1.HalfInt.Formal
import DC1.H1.Rot
import DC1.H1.Lattice

/-!
# Operators of `ℂ(ξ)[∂]` on `ℂ((ξ))` as band matrices

* `actL L` : the action of `L ∈ ℂ(ξ)[∂]` on `ℂ((ξ))` (log-free part of `DC1.HalfInt.actM 0`);
  `actL_apply` : `actL L u = Σ_j ℓ_j · ∂^j u`; `actL_mul`, `actL_one`, `actL_sub`.
* `IsBand E r P` : `(E v)_a = Σ_{b ∈ [n, a+r]} P(a-b)(b) v_b` for `v ∈ ξ^n ℂ[[ξ]]` (`P` polynomials,
  `P k = 0` for `k < -r`). `isBand_actL` : every `actL L` is a band operator.
* `scaleLS λ`, `scaleRing λ` : `u(ξ) ↦ u(λ ξ)`; `lser_rotK` : `lser (f(λ x)) = (lser f)(λ ξ)`;
  `scale_actL` : `R_λ` commutes with `actL L` if `ℓ_j(λ x) = λ^j ℓ_j(x)`.
* `ballLS n = ξ^n ℂ[[ξ]]`, `polyLT N` (coefficients vanish at `m ≥ N`), `truncLS N`.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open DC1.HalfInt (LS actM Cl positions lser tinv thetaL dM mulM mulLS)
open scoped nonZeroDivisors

/-! ## Subspaces and truncation -/

/-- `ξ^M ℂ[[ξ]]` as a subspace of `ℂ((ξ))`. -/
def ballLS (M : ℤ) : Submodule ℂ LS where
  carrier := {u | ∀ n < M, u.coeff n = 0}
  add_mem' hu hv n hn := by simp [hu n hn, hv n hn]
  zero_mem' n _ := by simp
  smul_mem' c u hu n hn := by simp [hu n hn]

theorem ballLS_anti {m n : ℤ} (h : m ≤ n) : ballLS n ≤ ballLS m := fun _ hu k hk => hu k (by omega)

/-- Series with vanishing coefficients at `m ≥ N`. -/
def polyLT (N : ℤ) : Submodule ℂ LS where
  carrier := {u | ∀ m, N ≤ m → u.coeff m = 0}
  add_mem' hu hv n hn := by simp [hu n hn, hv n hn]
  zero_mem' n _ := by simp
  smul_mem' c u hu n hn := by simp [hu n hn]

/-- Truncation: keep the coefficients at `m < N`. -/
def truncLS (N : ℤ) : LS →ₗ[ℂ] LS where
  toFun u :=
    { coeff := fun m => if m < N then u.coeff m else 0
      isPWO_support' := u.isPWO_support.mono (fun m hm => by
        simp only [Function.mem_support, ne_eq] at hm ⊢
        split_ifs at hm with h
        · exact hm
        · exact absurd rfl hm) }
  map_add' u v := by ext m; simp only [HahnSeries.coeff_add]; split_ifs <;> simp
  map_smul' c u := by ext m; simp only [HahnSeries.coeff_smul, RingHom.id_apply]; split_ifs <;> simp

theorem truncLS_coeff (N : ℤ) (u : LS) (m : ℤ) :
    (truncLS N u).coeff m = if m < N then u.coeff m else 0 := rfl

theorem truncLS_mem_polyLT (N : ℤ) (u : LS) : truncLS N u ∈ polyLT N := fun m hm => by
  rw [truncLS_coeff, if_neg (by omega)]

theorem sub_truncLS_mem (N : ℤ) (u : LS) : u - truncLS N u ∈ ballLS N := fun m hm => by
  rw [HahnSeries.coeff_sub, truncLS_coeff, if_pos hm, sub_self]

theorem truncLS_mem_ballLS {n : ℤ} (N : ℤ) {u : LS} (hu : u ∈ ballLS n) : truncLS N u ∈ ballLS n :=
  fun m hm => by rw [truncLS_coeff]; split_ifs <;> simp [hu m hm]

/-! ## Scaling `u(ξ) ↦ u(λ ξ)` -/

/-- `(R_λ u)(ξ) = u(λ ξ)`: the coefficient at `n` is multiplied by `λ^n`. -/
def scaleLS (l : ℂ) : LS →ₗ[ℂ] LS where
  toFun u :=
    { coeff := fun n => l ^ n * u.coeff n
      isPWO_support' := u.isPWO_support.mono (fun n hn => by
        simp only [Function.mem_support, ne_eq] at hn ⊢
        exact right_ne_zero_of_mul hn) }
  map_add' u v := by ext n; simp [mul_add]
  map_smul' c u := by ext n; simp; ring

theorem scaleLS_coeff (l : ℂ) (u : LS) (n : ℤ) : (scaleLS l u).coeff n = l ^ n * u.coeff n := rfl

theorem scaleLS_mem_ballLS (l : ℂ) {n : ℤ} {u : LS} (hu : u ∈ ballLS n) : scaleLS l u ∈ ballLS n :=
  fun m hm => by rw [scaleLS_coeff, hu m hm, mul_zero]

theorem scaleLS_truncLS (l : ℂ) (N : ℤ) (u : LS) :
    scaleLS l (truncLS N u) = truncLS N (scaleLS l u) := by
  ext m; simp only [scaleLS_coeff, truncLS_coeff]; split_ifs <;> simp

namespace H1Band

/-! ## Coefficients of products -/

theorem coeff_mul_Ico (f w : LS) {s n : ℤ} (hf : ∀ x < s, f.coeff x = 0)
    (hw : ∀ y < n, w.coeff y = 0) (a : ℤ) :
    (f * w).coeff a = ∑ y ∈ Finset.Ico n (a - s + 1), f.coeff (a - y) * w.coeff y := by
  rw [HahnSeries.coeff_mul]
  symm
  refine Finset.sum_bij_ne_zero (fun y _ _ => (a - y, y)) ?_ ?_ ?_ ?_
  · intro y _ hne
    rw [Finset.mem_antidiagonal]
    exact ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne, by ring⟩
  · intro y₁ _ _ y₂ _ _ h
    exact (Prod.mk.inj h).2
  · intro ij hij hne
    rw [Finset.mem_antidiagonal] at hij
    refine ⟨ij.2, ?_, ?_, ?_⟩
    · rw [Finset.mem_Ico]
      constructor
      · by_contra h
        exact hne (by rw [hw _ (by omega), mul_zero])
      · by_contra h
        exact hne (by rw [hf ij.1 (by omega), zero_mul])
    · rw [show a - ij.2 = ij.1 by rw [← hij.2.2]; ring]; exact hne
    · ext
      · simp only; rw [← hij.2.2]; ring
      · rfl
  · intro y _ _
    simp only

/-! ## The derivation `∂` on `ℂ((ξ))` -/

/-- `∂ u = ξ⁻¹ θ u`. -/
def dLS : LS →ₗ[ℂ] LS := (mulLS tinv).comp (thetaL 0)

theorem dLS_coeff (u : LS) (m : ℤ) : (dLS u).coeff m = ((m : ℂ) + 1) * u.coeff (m + 1) := by
  show (tinv * thetaL 0 u).coeff m = _
  rw [tinv, HahnSeries.coeff_single_mul, one_mul, HalfInt.thetaL_coeff,
    show m - -1 = m + 1 by ring]
  push_cast; ring

theorem dLS_iterate_coeff (j : ℕ) (u : LS) (m : ℤ) :
    ((dLS : LS → LS)^[j] u).coeff m =
      (descPochhammer ℂ j).eval ((m : ℂ) + j) * u.coeff (m + j) := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, dLS_coeff, descPochhammer_succ_left]
    simp only [eval_mul, eval_X, eval_comp, eval_sub, eval_one]
    push_cast
    rw [show m + j + 1 = m + (j + 1) by ring]
    ring_nf

theorem dLS_iterate_mem {n : ℤ} (j : ℕ) {u : LS} (hu : u ∈ ballLS n) :
    (dLS : LS → LS)^[j] u ∈ ballLS (n - j) := fun m hm => by
  rw [dLS_iterate_coeff, hu _ (by omega), mul_zero]

/-! ## The action `actL` -/

theorem dM_Cl (u : LS) : dM 0 (Cl u) = Cl (dLS u) := by
  funext k
  rcases k with _ | k
  · show tinv * (thetaL 0 (Cl u 0) + ((0 : ℕ) + 1 : ℂ) • Cl u (0 + 1)) = Cl (dLS u) 0
    simp [Cl, dLS, mulLS]
  · show tinv * (thetaL 0 (Cl u (k + 1)) + ((k + 1 : ℕ) + 1 : ℂ) • Cl u (k + 1 + 1)) = _
    simp [Cl]

theorem dM_pow_Cl (j : ℕ) (u : LS) : (dM 0 ^ j) (Cl u) = Cl ((dLS : LS → LS)^[j] u) := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, dM_Cl, ih, Function.iterate_succ_apply]

theorem mulM_Cl (c : Kt) (u : LS) : mulM c (Cl u) = Cl (lser c * u) := by
  funext k
  show lser c * Cl u k = Cl (lser c * u) k
  rcases k with _ | k <;> simp [Cl]

theorem actM_Cl_eq (L : Rt) (u : LS) :
    actM 0 L (Cl u) =
      Cl (∑ j ∈ (coeffs L).support, lser ((coeffs L).coeff j) * (dLS : LS → LS)^[j] u) := by
  show (OreDivision.OreAmbient.eval oreD
    (⟨mulM, dM 0, HalfInt.mulM_relation 0⟩ :
      OreDivision.OreAmbient Kt (Module.End ℂ HalfInt.LogSer) oreD) (coeffs L)) (Cl u) = _
  rw [OreDivision.OreAmbient.eval, Polynomial.sum_def, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Module.End.mul_apply]
  show mulM _ ((dM 0 ^ j) (Cl u)) = _
  rw [dM_pow_Cl, mulM_Cl]

end H1Band

open H1Band

/-- The action of `ℂ(ξ)[∂]` on `ℂ((ξ))` (log-free part of `actM 0`). -/
def actL (L : Rt) : LS →ₗ[ℂ] LS :=
  (LinearMap.proj (R := ℂ) (φ := fun _ : ℕ => LS) 0).comp ((actM 0 L).comp Cl)

namespace H1Band

theorem actL_apply (L : Rt) (u : LS) :
    actL L u = ∑ j ∈ (coeffs L).support, lser ((coeffs L).coeff j) * (dLS : LS → LS)^[j] u := by
  show (actM 0 L (Cl u)) 0 = _
  rw [actM_Cl_eq]; simp [Cl]

theorem actM_Cl (L : Rt) (u : LS) : actM 0 L (Cl u) = Cl (actL L u) := by
  rw [actM_Cl_eq, actL_apply]

theorem actL_mul (L L' : Rt) : actL (L * L') = actL L ∘ₗ actL L' := by
  ext u : 1
  show (actM 0 (L * L') (Cl u)) 0 = (actM 0 L (Cl (actL L' u))) 0
  rw [map_mul, Module.End.mul_apply, actM_Cl L']

theorem actL_one : actL 1 = LinearMap.id := by
  ext u : 1
  show (actM 0 1 (Cl u)) 0 = u
  rw [map_one]; simp [Cl]

theorem actL_sub (L L' : Rt) : actL (L - L') = actL L - actL L' := by
  ext u : 1
  show (actM 0 (L - L') (Cl u)) 0 = (actM 0 L (Cl u)) 0 - (actM 0 L' (Cl u)) 0
  rw [map_sub]; rfl

theorem actL_comm {X Y : Rt} (h : X * Y - Y * X = 1) :
    actL X * actL Y - actL Y * actL X = 1 := by
  have := congrArg actL h
  rw [actL_sub, actL_mul, actL_mul, actL_one] at this
  exact this

end H1Band

namespace H1Band

/-! ## Band operators -/

/-- `E` is a band operator of width `r` with diagonals `P`. -/
def IsBand (E : LS →ₗ[ℂ] LS) (r : ℕ) (P : ℤ → ℂ[X]) : Prop :=
  (∀ k < -(r : ℤ), P k = 0) ∧
    ∀ (n : ℤ) (v : LS), v ∈ ballLS n → ∀ a : ℤ,
      (E v).coeff a = ∑ b ∈ Finset.Ico n (a + r + 1), (P (a - b)).eval (b : ℂ) * v.coeff b

theorem IsBand.coeff_of_le {E : LS →ₗ[ℂ] LS} {r : ℕ} {P : ℤ → ℂ[X]} (h : IsBand E r P)
    {n : ℤ} {v : LS} (hv : v ∈ ballLS n) (a U : ℤ) (hU : a + r + 1 ≤ U) :
    (E v).coeff a = ∑ b ∈ Finset.Ico n U, (P (a - b)).eval (b : ℂ) * v.coeff b := by
  rw [h.2 n v hv a]
  apply Finset.sum_subset
  · exact Finset.Ico_subset_Ico le_rfl hU
  · intro b hb hb'
    simp only [Finset.mem_Ico, not_and, not_lt] at hb hb'
    rw [h.1 _ (by have := hb' hb.1; omega), eval_zero, zero_mul]

theorem IsBand.mono {E : LS →ₗ[ℂ] LS} {r r' : ℕ} {P : ℤ → ℂ[X]} (h : IsBand E r P) (hr : r ≤ r') :
    IsBand E r' P :=
  ⟨fun k hk => h.1 k (by omega), fun n v hv a => h.coeff_of_le hv a _ (by omega)⟩

theorem IsBand.mem {E : LS →ₗ[ℂ] LS} {r : ℕ} {P : ℤ → ℂ[X]} (h : IsBand E r P) {n : ℤ} {v : LS}
    (hv : v ∈ ballLS n) : E v ∈ ballLS (n - r) := fun a ha => by
  rw [h.2 n v hv a, Finset.Ico_eq_empty (by omega), Finset.sum_empty]

theorem isBand_zero (r : ℕ) : IsBand 0 r 0 :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => by simp⟩

theorem IsBand.add {E F : LS →ₗ[ℂ] LS} {r : ℕ} {P Q : ℤ → ℂ[X]} (hE : IsBand E r P)
    (hF : IsBand F r Q) : IsBand (E + F) r (P + Q) :=
  ⟨fun k hk => by simp [hE.1 k hk, hF.1 k hk], fun n v hv a => by
    rw [LinearMap.add_apply, HahnSeries.coeff_add, hE.2 n v hv a, hF.2 n v hv a,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.add_apply, eval_add]; ring⟩

theorem isBand_sum {ι : Type*} (s : Finset ι) (E : ι → LS →ₗ[ℂ] LS) (r : ℕ) (P : ι → ℤ → ℂ[X])
    (h : ∀ i ∈ s, IsBand (E i) r (P i)) : IsBand (∑ i ∈ s, E i) r (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBand_zero r
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- `v ↦ f · ∂^j v`. -/
def mulDer (f : LS) (j : ℕ) : LS →ₗ[ℂ] LS := (mulLS f).comp (dLS ^ j)

theorem mulDer_apply (f : LS) (j : ℕ) (v : LS) : mulDer f j v = f * (dLS : LS → LS)^[j] v := by
  show f * (dLS ^ j) v = _
  rw [Module.End.pow_apply]

/-- The width of `mulDer f j`. -/
def mulDerWidth (f : LS) (j : ℕ) : ℕ := ((j : ℤ) - f.order).toNat

theorem isBand_mulDer (f : LS) (j : ℕ) :
    IsBand (mulDer f j) (mulDerWidth f j) (fun k => C (f.coeff (k + j)) * descPochhammer ℂ j) := by
  set s := f.order
  have hr : (j : ℤ) - s ≤ mulDerWidth f j := Int.self_le_toNat _
  have hf : ∀ x < s, f.coeff x = 0 := fun x hx => HahnSeries.coeff_eq_zero_of_lt_order hx
  refine ⟨fun k hk => by
    show C (f.coeff (k + j)) * _ = 0
    rw [hf _ (by omega), map_zero, zero_mul], fun n v hv a => ?_⟩
  rw [mulDer_apply, coeff_mul_Ico f _ hf (n := n - j) (fun y hy => dLS_iterate_mem j hv y hy)]
  have hmap : Finset.Ico n (a - s + 1 + j) =
      (Finset.Ico (n - j) (a - s + 1)).map (addRightEmbedding (j : ℤ)) := by
    rw [Finset.map_add_right_Ico, sub_add_cancel]
  rw [← Finset.sum_subset (Finset.Ico_subset_Ico le_rfl (show a - s + 1 + j ≤ a + _ + 1 by omega)),
    hmap, Finset.sum_map]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [dLS_iterate_coeff]
    simp only [addRightEmbedding_apply, eval_mul, eval_C]
    rw [show a - (y + j) + j = a - y by ring]
    push_cast; ring
  · intro b hb hb'
    simp only [Finset.mem_Ico, not_and, not_lt] at hb hb'
    rw [eval_mul, eval_C, hf _ (by have := hb' hb.1; omega), zero_mul, zero_mul]

theorem actL_eq_sum (L : Rt) :
    actL L = ∑ j ∈ (coeffs L).support, mulDer (lser ((coeffs L).coeff j)) j := by
  ext u : 1
  rw [actL_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => (mulDer_apply _ _ _).symm

/-- Every `actL L` is a band operator. -/
theorem isBand_actL (L : Rt) : ∃ (r : ℕ) (P : ℤ → ℂ[X]), IsBand (actL L) r P := by
  set S := (coeffs L).support
  set r := S.sup fun j => mulDerWidth (lser ((coeffs L).coeff j)) j
  refine ⟨r, ∑ j ∈ S, fun k => C ((lser ((coeffs L).coeff j)).coeff (k + j)) * descPochhammer ℂ j,
    ?_⟩
  rw [actL_eq_sum]
  exact isBand_sum S _ r _ fun j hj => (isBand_mulDer _ j).mono (Finset.le_sup (f := fun j =>
    mulDerWidth (lser ((coeffs L).coeff j)) j) hj)

end H1Band

namespace H1Band

/-! ## Scaling as a ring homomorphism -/

theorem scaleLS_mul (l : ℂ) (hl : l ≠ 0) (u v : LS) :
    scaleLS l (u * v) = scaleLS l u * scaleLS l v := by
  have hu : ∀ x < u.order, u.coeff x = 0 := fun x hx => HahnSeries.coeff_eq_zero_of_lt_order hx
  have hv : ∀ x < v.order, v.coeff x = 0 := fun x hx => HahnSeries.coeff_eq_zero_of_lt_order hx
  have hu' : ∀ x < u.order, (scaleLS l u).coeff x = 0 := fun x hx => by
    rw [scaleLS_coeff, hu x hx, mul_zero]
  have hv' : ∀ x < v.order, (scaleLS l v).coeff x = 0 := fun x hx => by
    rw [scaleLS_coeff, hv x hx, mul_zero]
  ext a
  rw [scaleLS_coeff, coeff_mul_Ico u v hu hv, coeff_mul_Ico _ _ hu' hv', Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [scaleLS_coeff, scaleLS_coeff]
  have : l ^ a = l ^ (a - y) * l ^ y := by rw [← zpow_add₀ hl, sub_add_cancel]
  rw [this]; ring

/-- `u(ξ) ↦ u(λ ξ)` as a ring homomorphism. -/
def scaleRing (l : ℂ) (hl : l ≠ 0) : LS →+* LS where
  toFun := scaleLS l
  map_one' := by
    ext n; rw [scaleLS_coeff, HahnSeries.coeff_one]; split_ifs with h <;> simp [h]
  map_mul' := scaleLS_mul l hl
  map_zero' := map_zero _
  map_add' := map_add _

theorem scaleRing_apply (l : ℂ) (hl : l ≠ 0) (u : LS) : scaleRing l hl u = scaleLS l u := rfl

theorem lser_algebraMap_C (c : ℂ) : lser (algebraMap ℂ Kt c) = HahnSeries.C c := by
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_eq, HalfInt.lser_algebraMap,
    Polynomial.coe_C, HahnSeries.ofPowerSeries_C]

theorem lser_X : lser (algebraMap ℂ[X] Kt X) = HahnSeries.single 1 1 := by
  rw [HalfInt.lser_algebraMap, Polynomial.coe_X, HahnSeries.ofPowerSeries_X]

/-- `lser (f(λ x)) = (lser f)(λ ξ)`. -/
theorem lser_rotK (l : ℂ) (hl : l ≠ 0) (f : Kt) :
    lser (rotK l hl f) = scaleLS l (lser f) := by
  have key : lser.comp ((rotK l hl : Kt →ₐ[ℂ] Kt) : Kt →+* Kt) = (scaleRing l hl).comp lser := by
    apply IsLocalization.ringHom_ext ℂ[X]⁰
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      show lser (rotK l hl (algebraMap ℂ Kt c)) = _
      rw [AlgEquiv.commutes,
        lser_algebraMap_C, scaleRing_apply]
      ext n; rw [scaleLS_coeff, HahnSeries.C_apply, HahnSeries.coeff_single]
      split_ifs with h <;> simp [h]
    · simp only [RingHom.comp_apply]
      show lser (rotK l hl (algebraMap ℂ[X] Kt X)) = _
      rw [rotK_X, map_mul, lser_algebraMap_C, lser_X, scaleRing_apply]
      ext n
      rw [scaleLS_coeff, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single]
      split_ifs with h <;> simp [h]
  exact congrArg (fun φ : Kt →+* LS => φ f) key

theorem scaleLS_dLS_iterate (l : ℂ) (hl : l ≠ 0) (j : ℕ) (v : LS) :
    scaleLS l ((dLS : LS → LS)^[j] v) = l ^ (-(j : ℤ)) • (dLS : LS → LS)^[j] (scaleLS l v) := by
  ext m
  rw [scaleLS_coeff, HahnSeries.coeff_smul, dLS_iterate_coeff, dLS_iterate_coeff, scaleLS_coeff,
    smul_eq_mul]
  have : l ^ m = l ^ (-(j : ℤ)) * l ^ (m + j) := by rw [← zpow_add₀ hl]; ring_nf
  rw [this]; ring

/-- `R_λ` commutes with `actL L` when `ℓ_j(λ x) = λ^j ℓ_j(x)`. -/
theorem scaleLS_actL (l : ℂ) (hl : l ≠ 0) (L : Rt)
    (hinv : ∀ j, rotK l hl ((coeffs L).coeff j) = l ^ j • (coeffs L).coeff j) (v : LS) :
    scaleLS l (actL L v) = actL L (scaleLS l v) := by
  rw [actL_apply, actL_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← scaleRing_apply l hl, map_mul, scaleRing_apply, scaleRing_apply, ← lser_rotK l hl, hinv,
    Algebra.smul_def, map_mul, lser_algebraMap_C, scaleLS_dLS_iterate l hl, HalfInt.ls_smul_eq]
  have : HahnSeries.C (l ^ j) * HahnSeries.C (l ^ (-(j : ℤ))) = (1 : LS) := by
    rw [← map_mul, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hl), map_one]
  calc HahnSeries.C (l ^ j) * lser ((coeffs L).coeff j) *
        (HahnSeries.C (l ^ (-(j : ℤ))) * (dLS : LS → LS)^[j] (scaleLS l v))
      = (HahnSeries.C (l ^ j) * HahnSeries.C (l ^ (-(j : ℤ)))) *
          (lser ((coeffs L).coeff j) * (dLS : LS → LS)^[j] (scaleLS l v)) := by ring
    _ = _ := by rw [this, one_mul]

end H1Band

end DC1
