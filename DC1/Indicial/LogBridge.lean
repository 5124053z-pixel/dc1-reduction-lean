import DC1.Indicial.Fuchs
import DC1.Indicial.Scalar
import DC1.HalfInt.Formal

/-!
# Bridge between the log model `TV ℂ[L]` (`logN β`) and `LogSer = ℕ → LS` of `Formal.lean`

`psiL u j` is the series of the coefficients of `L^j`. It intertwines the actions, and restricts
to an isomorphism `KM β L ≃ kerM β L` (solutions automatically have bounded log degree).
-/

noncomputable section

namespace DC1.Indicial

open DC1 DC1.HalfInt AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity Polynomial

set_option synthInstance.maxHeartbeats 200000

/-- `TV ℂ → LS` (the identity of `HahnSeries ℤ ℂ`). -/
def toLS (u : TV ℂ) : HalfInt.LS := (HahnModule.of ℂ).symm u

/-- `LS → TV ℂ`. -/
def ofLS (v : HalfInt.LS) : TV ℂ := HahnModule.of ℂ v

@[simp] theorem toLS_ofLS (v : HalfInt.LS) : toLS (ofLS v) = v := rfl
@[simp] theorem ofLS_toLS (u : TV ℂ) : ofLS (toLS u) = u := rfl

theorem toLS_smul (a : LS) (u : TV ℂ) : toLS (a • u) = a * toLS u :=
  HahnSeries.of_symm_smul_of_eq_mul

theorem ge_of_bdd (u : TV ℂ[X]) : ∃ a, Ge a u := by
  obtain ⟨a, ha⟩ := bddBelow_support u
  exact ⟨a, fun n hn => by
    show cf u n = 0
    by_contra h'; exact absurd (ha h') (by omega)⟩

/-- The coefficient series of `L^j`. -/
def psiL (u : TV ℂ[X]) : LogSer := fun j =>
  HahnSeries.ofSuppBddBelow (fun n => (cf u n).coeff j)
    ((bddBelow_support u).mono (fun n hn => by
      simp only [Function.mem_support, ne_eq] at hn ⊢
      intro h; apply hn; rw [h, coeff_zero]))

@[simp] theorem psiL_coeff (u : TV ℂ[X]) (j : ℕ) (n : ℤ) :
    (psiL u j).coeff n = (cf u n).coeff j := rfl

theorem psiL_add (u v : TV ℂ[X]) : psiL (u + v) = psiL u + psiL v := by
  funext j; ext n; simp

theorem psiL_smul (c : ℂ) (u : TV ℂ[X]) : psiL (c • u) = c • psiL u := by
  funext j; ext n; simp

theorem psiL_neg (u : TV ℂ[X]) : psiL (-u) = -psiL u := by
  funext j; ext n; simp

theorem psiL_zero : psiL (0 : TV ℂ[X]) = 0 := by
  funext j; ext n; simp

theorem psiL_injective : Function.Injective psiL := by
  intro u v h
  refine TV.ext fun n => Polynomial.ext fun j => ?_
  have := congrArg (fun g : LogSer => (g j).coeff n) h
  simpa using this

theorem ls_mul_coeff_Icc (a b : HalfInt.LS) (A B n : ℤ) (ha : ∀ i < A, a.coeff i = 0)
    (hb : ∀ i < B, b.coeff i = 0) :
    (a * b).coeff n = ∑ i ∈ Finset.Icc A (n - B), a.coeff i * b.coeff (n - i) := by
  have := cf_smul_Icc a (ofLS b) A B n ha hb
  have h2 : (a * b).coeff n = cf (a • ofLS b) n := by
    exact congrArg (fun z : HalfInt.LS => z.coeff n) (toLS_smul a (ofLS b)).symm
  rw [h2, this]; rfl

theorem psiL_mulT (a : LS) (u : TV ℂ[X]) (j : ℕ) : psiL (a • u) j = a * psiL u j := by
  obtain ⟨B, hB⟩ := ge_of_bdd u
  have hA : ∀ i < a.order, a.coeff i = 0 := fun i hi => HahnSeries.coeff_eq_zero_of_lt_order hi
  ext n
  rw [psiL_coeff, cf_smul_Icc a u a.order B n hA hB,
    ls_mul_coeff_Icc a (psiL u j) a.order B n hA (fun i hi => by rw [psiL_coeff, hB i hi,
      coeff_zero]), finsetSum_coeff]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [coeff_smul, smul_eq_mul, psiL_coeff]

theorem psiL_dT (β : ℂ) (u : TV ℂ[X]) (j : ℕ) :
    psiL (dT (logN β) u) j = HalfInt.tinv * (thetaL β (psiL u j) + ((j : ℂ) + 1) • psiL u (j + 1)) := by
  rw [dT, Module.End.mul_apply, mulT_apply, psiL_mulT]
  congr 1
  ext n
  simp only [psiL_coeff, cf_thetaT, logN, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, coeff_add, coeff_smul, smul_eq_mul, coeff_derivative,
    HahnSeries.coeff_add, HahnSeries.coeff_smul]
  simp only [thetaL, LinearMap.coe_mk, AddHom.coe_mk, psiL_coeff]
  ring

/-- `psiL` intertwines the actions. -/
theorem actM_psiL (β : ℂ) (L : Rt) (u : TV ℂ[X]) :
    actM β L (psiL u) = psiL (act (logN β) L u) := by
  let S : Subring Rt :=
    { carrier := {L | ∀ u : TV ℂ[X], actM β L (psiL u) = psiL (act (logN β) L u)}
      mul_mem' := fun {L M} hL hM u => by
        simp only [Set.mem_setOf_eq] at hL hM ⊢
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hM, hL]
      one_mem' := fun u => by simp only [map_one, Module.End.one_apply]
      add_mem' := fun {L M} hL hM u => by
        simp only [Set.mem_setOf_eq] at hL hM ⊢
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hL, hM, psiL_add]
      zero_mem' := fun u => by
        simp only [map_zero, LinearMap.zero_apply]; exact psiL_zero.symm
      neg_mem' := fun {L} hL u => by
        simp only [Set.mem_setOf_eq] at hL ⊢
        rw [map_neg, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, hL, psiL_neg] }
  have hc : ∀ c : Kt, normalCoefficient oreD c ∈ S := by
    intro c u
    show actM β (normalCoefficient oreD c) (psiL u) = psiL (act (logN β) (normalCoefficient oreD c) u)
    rw [act_coefficient, mulT_apply]
    simp only [actM, oreLift_coefficient]
    funext j
    rw [psiL_mulT]; rfl
  have hv : normalVariable oreD ∈ S := by
    intro u
    show actM β (normalVariable oreD) (psiL u) = psiL (act (logN β) (normalVariable oreD) u)
    rw [act_variable]
    simp only [actM, oreLift_variable]
    funext j
    rw [psiL_dT]; rfl
  have hall : ∀ L, L ∈ S := by
    intro L
    obtain ⟨p, rfl⟩ := normalForm_surjective oreD L
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [normalForm_add]; exact S.add_mem hp hq
    | monomial n b =>
      rw [normalForm_monomial]
      exact S.mul_mem (hc b) (S.pow_mem hv n)
  exact hall L u

/-! ## `KM β L ≃ kerM β L` -/

/-- `psiL` as a linear map. -/
def psiLₗ : TV ℂ[X] →ₗ[ℂ] LogSer where
  toFun := psiL
  map_add' := psiL_add
  map_smul' := psiL_smul

theorem Dop_logN (β : ℂ) (v : ℂ[X]) : Dop (logN β v) = logN β (Dop v) := by
  simp [logN, Dop]

theorem DT_mem_KM {β : ℂ} {L : Rt} {u : TV ℂ[X]} (hu : u ∈ KM β L) : mapT Dop u ∈ KM β L := by
  show act (logN β) L (mapT Dop u) = 0
  rw [act_mapT (fun v => Dop_logN β v), show act (logN β) L u = 0 from hu, map_zero]

theorem mapT_pow (ψ : ℂ[X] →ₗ[ℂ] ℂ[X]) (k : ℕ) (u : TV ℂ[X]) (n : ℤ) :
    cf (((mapT ψ) ^ k) u) n = (ψ ^ k) (cf u n) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, cf_mapT, pow_succ, Module.End.mul_apply]

/-- `d/dL` restricted to `KM β L`. -/
def DK (β : ℂ) (L : Rt) : Module.End ℂ (KM β L) := (mapT Dop).restrict (fun _ h => DT_mem_KM h)

theorem DK_sub_pow (β : ℂ) (L : Rt) (c : ℂ) (k : ℕ) (y : KM β L) :
    (((DK β L - c • 1) ^ k) y : TV ℂ[X]) = ((mapT (Dop - c • 1)) ^ k) (y : TV ℂ[X]) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
    rfl

theorem mapT_injective {ψ : ℂ[X] →ₗ[ℂ] ℂ[X]} (h : Function.Injective ψ) :
    Function.Injective (mapT ψ) := by
  intro u v huv
  apply TV.ext
  intro n
  apply h
  have := congrArg (fun z => cf z n) huv
  simpa using this

/-- Elements of `KM β L` have bounded degree in `L` (`d/dL` is nilpotent on the finite-dimensional
space `KM β L`: `d/dL - μ` is injective for `μ ≠ 0`). -/
theorem KM_bdd {β : ℂ} {L : Rt} (s : ℤ) (hL : HasLowestShift L s) (u : TV ℂ[X])
    (hu : u ∈ KM β L) : ∃ k : ℕ, ∀ n : ℤ, ∀ j ≥ k, (cf u n).coeff j = 0 := by
  haveI : FiniteDimensional ℂ (KM β L) := (fuchs_class β L s hL).1
  have hzero : ∀ μ : ℂ, μ ≠ 0 → (DK β L).maxGenEigenspace μ = ⊥ := by
    intro μ hμ
    rw [eq_bot_iff]
    intro x hx
    rw [Module.End.mem_maxGenEigenspace] at hx
    obtain ⟨k, hk⟩ := hx
    rw [Submodule.mem_bot]
    have hinj : Function.Injective (Dop - μ • 1 : Module.End ℂ ℂ[X]) := by
      have h1 : (Dop - μ • 1 : Module.End ℂ ℂ[X]) = aeval Dop (X - C μ) := by
        rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
      rw [h1]
      exact aeval_Dop_injective (by simpa using hμ)
    have hinjT := mapT_injective hinj
    have hk' := DK_sub_pow β L μ k x
    rw [hk, Module.End.pow_apply] at hk'
    apply Subtype.ext
    apply hinjT.iterate k
    rw [← hk']
    simp
  have htop := Module.End.iSup_maxGenEigenspace_eq_top (DK β L)
  have h0 : (DK β L).maxGenEigenspace 0 = ⊤ := by
    rw [eq_top_iff, ← htop]
    refine iSup_le fun μ => ?_
    by_cases hμ : μ = 0
    · rw [hμ]
    · rw [hzero μ hμ]; exact bot_le
  have hx : (⟨u, hu⟩ : KM β L) ∈ (DK β L).maxGenEigenspace 0 := by rw [h0]; trivial
  rw [Module.End.mem_maxGenEigenspace] at hx
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, fun n j hj => ?_⟩
  have h1 := congrArg (fun z : KM β L => cf (z : TV ℂ[X]) n) hk
  simp only [ZeroMemClass.coe_zero, cf_zero] at h1
  rw [DK_sub_pow, mapT_pow, zero_smul, sub_zero] at h1
  have h2 : cf u n ∈ LinearMap.ker (Dop ^ k) := h1
  rw [ker_Dop_pow, mem_degreeLT] at h2
  exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le h2 (by exact_mod_cast hj))

theorem psiL_mapT_monomial (j : ℕ) (v : HalfInt.LS) (j' : ℕ) :
    psiL (mapT (monomial j) (ofLS v)) j' = if j' = j then v else 0 := by
  ext n
  rw [psiL_coeff, cf_mapT, coeff_monomial]
  by_cases h : j' = j
  · subst h; simp; rfl
  · simp [h, Ne.symm h]

theorem kerM_eq_map {β : ℂ} {L : Rt} (s : ℤ) (hL : HasLowestShift L s) :
    kerM β L = (KM β L).map psiLₗ := by
  ext g
  constructor
  · rintro ⟨hg, hfin⟩
    obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ j ≥ K, g j = 0 := by
      obtain ⟨K, hK⟩ := (Set.Finite.bddAbove hfin)
      refine ⟨K + 1, fun j hj => ?_⟩
      by_contra h
      have := hK (show j ∈ Function.support g from h)
      omega
    let u : TV ℂ[X] := ∑ j ∈ Finset.range K, mapT (monomial j) (ofLS (g j))
    have hpu : psiL u = g := by
      funext j'
      have : psiL u j' = ∑ j ∈ Finset.range K, psiL (mapT (monomial j) (ofLS (g j))) j' := by
        show psiLₗ u j' = _
        rw [map_sum, Finset.sum_apply]; rfl
      rw [this]
      simp only [psiL_mapT_monomial]
      rw [Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · rw [hK j' (by simpa using h)]
    refine ⟨u, ?_, hpu⟩
    show act (logN β) L u = 0
    apply psiL_injective
    rw [← actM_psiL, hpu, psiL_zero]
    exact hg
  · rintro ⟨u, hu, rfl⟩
    refine ⟨?_, ?_⟩
    · show actM β L (psiL u) = 0
      rw [actM_psiL, show act (logN β) L u = 0 from hu, psiL_zero]
    · obtain ⟨k, hk⟩ := KM_bdd s hL u hu
      apply (Set.finite_lt_nat k).subset
      intro j hj
      by_contra h
      apply hj
      show psiL u j = 0
      ext n
      rw [psiL_coeff, hk n j (by simpa using h)]
      rfl

theorem finrank_kerM {β : ℂ} {L : Rt} (s : ℤ) (hL : HasLowestShift L s) :
    Module.finrank ℂ (kerM β L) = Module.finrank ℂ (KM β L) := by
  rw [kerM_eq_map s hL]
  exact LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective psiLₗ psiL_injective (KM β L)).symm

end DC1.Indicial
