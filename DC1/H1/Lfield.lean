import DC1.H1.Bridge
import DC1.H1.Cchoice

/-!
# Lemma `lem:Lfield` at `y = 0` (inside `𝒮_x`)

* `periodic_const`: a rational function of `θ` invariant under `θ ↦ θ - n` (`n ≠ 0`) is constant.
-/

noncomputable section

namespace DC1.H1Skew

open Polynomial

/-- Shift of polynomials `p(θ) ↦ p(θ - n)`. -/
abbrev shP (n : ℤ) (p : ℂ[X]) : ℂ[X] := p.comp (C 1 * X + C (-(n : ℂ)))

theorem shP_eval (n : ℤ) (p : ℂ[X]) (a : ℂ) : (shP n p).eval a = p.eval (a - n) := by
  simp [shP, eval_comp, sub_eq_add_neg]

theorem shP_mul (n : ℤ) (p q : ℂ[X]) : shP n (p * q) = shP n p * shP n q := mul_comp _ _ _

theorem shP_natDegree (n : ℤ) (p : ℂ[X]) : (shP n p).natDegree = p.natDegree := by
  rw [shP, natDegree_comp, C_1, one_mul, natDegree_X_add_C, mul_one]

theorem shP_leadingCoeff (n : ℤ) (p : ℂ[X]) : (shP n p).leadingCoeff = p.leadingCoeff := by
  rw [shP, C_1, one_mul, leadingCoeff_comp (by rw [natDegree_X_add_C]; norm_num),
    leadingCoeff_X_add_C, one_pow, mul_one]

/-- A polynomial with `p(a - n) = p(a)` for all `a` (`n ≠ 0`) is constant. -/
theorem poly_periodic_const {n : ℤ} (hn : n ≠ 0) {p : ℂ[X]} (hp : shP n p = p) :
    p = C (p.eval 0) := by
  have hk : ∀ k : ℕ, p.eval (-(k * n : ℂ)) = p.eval 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := congrArg (fun r => r.eval (-((k : ℂ) * n))) hp
      simp only [shP_eval] at h
      rw [← ih, ← h]
      congr 1; push_cast; ring
  have : p - C (p.eval 0) = 0 := by
    apply eq_zero_of_infinite_isRoot
    have hinj : Function.Injective fun k : ℕ => -((k : ℂ) * n) := by
      intro a b h
      simp only [neg_inj] at h
      have := mul_right_cancel₀ (by exact_mod_cast hn) h
      exact_mod_cast this
    refine Set.infinite_of_injective_forall_mem hinj fun k => ?_
    simp [hk]
  exact sub_eq_zero.1 this

/-- A nonzero polynomial with `q(θ - n) = q(θ)` (`n ≠ 0`) is constant. -/
theorem poly_periodic_natDegree {n : ℤ} (hn : n ≠ 0) {q : ℂ[X]} (hq : shP n q = q) :
    q.natDegree = 0 := by
  rw [poly_periodic_const hn hq, natDegree_C]

/-- **`periodic_const`**: `f ∈ ℂ(θ)` with `f(θ - n) = f(θ)`, `n ≠ 0`, is constant. -/
theorem periodic_const {n : ℤ} (hn : n ≠ 0) {f : Kt} (hf : τ n f = f) :
    ∃ c : ℂ, f = algebraMap ℂ Kt c := by
  set p := IsFractionRing.num ℂ[X] f
  set q : ℂ[X] := (IsFractionRing.den ℂ[X] f : ℂ[X])
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den ℂ[X] f).2
  have hrel : IsRelPrime p q := IsFractionRing.num_den_reduced ℂ[X] f
  have hfpq : algebraMap ℂ[X] Kt p / algebraMap ℂ[X] Kt q = f := IsFractionRing.mk'_num_den' ℂ[X] f
  have hinj := IsFractionRing.injective ℂ[X] Kt
  have hqK : algebraMap ℂ[X] Kt q ≠ 0 := fun h => hq0 (hinj (by rw [h, map_zero]))
  have hshq0 : shP n q ≠ 0 := by
    intro h; apply hq0
    have := congrArg natDegree h
    rw [shP_natDegree, natDegree_zero] at this
    have hl := shP_leadingCoeff n q
    rw [h, leadingCoeff_zero] at hl
    exact leadingCoeff_eq_zero.1 hl.symm
  have hshqK : algebraMap ℂ[X] Kt (shP n q) ≠ 0 := fun h => hshq0 (hinj (by rw [h, map_zero]))
  -- the cross-multiplied identity
  have hcross : shP n p * q = p * shP n q := by
    apply hinj
    have := hf
    rw [← hfpq, map_div₀, τ_algebraMap_poly, τ_algebraMap_poly] at this
    rw [map_mul, map_mul]
    field_simp at this
    linear_combination this
  have hdvd : q ∣ shP n q := hrel.symm.dvd_of_dvd_mul_left ⟨shP n p, by rw [← hcross]; ring⟩
  have hqq : shP n q = q := by
    obtain ⟨u, hu⟩ := hdvd
    have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu; exact hshq0 hu
    have hdeg : u.natDegree = 0 := by
      have := congrArg natDegree hu
      rw [shP_natDegree, natDegree_mul hq0 hu0] at this; omega
    have hlc := congrArg leadingCoeff hu
    rw [shP_leadingCoeff, leadingCoeff_mul] at hlc
    have hu1 : u.leadingCoeff = 1 := by
      have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq0
      field_simp at hlc
      exact hlc.symm
    rw [hu, eq_C_of_natDegree_eq_zero hdeg]
    rw [leadingCoeff, hdeg] at hu1
    rw [hu1, C_1, mul_one]
  have hqdeg := poly_periodic_natDegree hn hqq
  have hpp : shP n p = p := by
    rw [hqq] at hcross
    exact mul_right_cancel₀ hq0 hcross
  refine ⟨p.eval 0 / q.coeff 0, ?_⟩
  rw [← hfpq, poly_periodic_const hn hpp, eq_C_of_natDegree_eq_zero hqdeg, map_div₀]
  simp only [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_eq]
  rw [eval_C, coeff_C_zero]

/-! ## The residue field `L` of a subfield `E' ⊂ 𝒮_x` -/

theorem cf_mul_zero {u v : SX} (hu : Low u 0) (hv : Low v 0) : cf (u * v) 0 = cf u 0 * cf v 0 := by
  rw [cf_mul_window hu hv {0} (fun j h1 h2 => by rw [Finset.mem_singleton]; omega),
    Finset.sum_singleton, term, sub_zero, τ_zero]

/-- `L`: leading coefficients at shift `0` of elements of `E'` with shifts `≥ 0`. -/
def resL (E' : Subfield SX) : Subfield Kt where
  carrier := {c | ∃ u ∈ E', Low u 0 ∧ cf u 0 = c}
  zero_mem' := ⟨0, E'.zero_mem, fun _ _ => cf_zero _, cf_zero _⟩
  one_mem' := ⟨1, E'.one_mem, low_one, cf_one_zero⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, hul, rfl⟩ ⟨v, hv, hvl, rfl⟩
    exact ⟨u + v, E'.add_mem hu hv, hul.add hvl, cf_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨u, hu, hul, rfl⟩
    exact ⟨-u, E'.neg_mem hu, hul.neg, cf_neg _ _⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, hul, rfl⟩ ⟨v, hv, hvl, rfl⟩
    exact ⟨u * v, E'.mul_mem hu hv, (hul.mul hvl).mono (by norm_num), cf_mul_zero hul hvl⟩
  inv_mem' := by
    rintro _ ⟨u, hu, hul, rfl⟩
    by_cases hc : cf u 0 = 0
    · rw [hc, inv_zero]; exact ⟨0, E'.zero_mem, fun _ _ => cf_zero _, cf_zero _⟩
    · have hu0 : u ≠ 0 := by rintro rfl; exact hc (cf_zero _)
      have hord : ord u = 0 := ord_of_low hul hc
      have hord' : ord u⁻¹ = 0 := by
        have := ord_mul hu0 (inv_ne_zero hu0)
        rw [mul_inv_cancel₀ hu0, ord_one, hord] at this; omega
      have hil : Low u⁻¹ 0 := hord' ▸ low_ord _
      refine ⟨u⁻¹, E'.inv_mem hu, hil, ?_⟩
      have := cf_mul_zero hul hil
      rw [mul_inv_cancel₀ hu0, cf_one_zero] at this
      exact (eq_inv_of_mul_eq_one_right this.symm)

theorem scal_mem_resL (E' : Subfield SX) (hs : ∀ c : ℂ, scal c ∈ E') (c : ℂ) :
    algebraMap ℂ Kt c ∈ resL E' :=
  ⟨scal c, hs c, fun i hi => by rw [scal, cf_mono, if_neg (by omega)], by rw [scal, cf_mono, if_pos rfl]⟩

/-- Conjugation by an element of order `e` acts on `L` by `τ(-e)`. -/
theorem resL_shift (E' : Subfield SX) {w : SX} (hw : w ∈ E') (hw0 : w ≠ 0) {c : Kt}
    (hc : c ∈ resL E') : τ (-ord w) c ∈ resL E' := by
  obtain ⟨u, hu, hul, rfl⟩ := hc
  set e := ord w
  have hwi : w⁻¹ ≠ 0 := inv_ne_zero hw0
  have hoi : ord w⁻¹ = -e := by
    have := ord_mul hw0 hwi; rw [mul_inv_cancel₀ hw0, ord_one] at this; omega
  refine ⟨w * u * w⁻¹, E'.mul_mem (E'.mul_mem hw hu) (E'.inv_mem hw), ?_, ?_⟩
  · have := ((low_ord w).mul hul).mul (low_ord w⁻¹)
    rw [hoi] at this
    refine this.mono ?_
    simp [e]
  · -- the lowest coefficient
    have h1 : cf (w * u * w⁻¹) (e + 0 + -e) =
        τ (-e) (cf (w * u) (e + 0)) * cf w⁻¹ (-e) := by
      rw [cf_mul_window ((low_ord w).mul hul) (hoi ▸ low_ord w⁻¹) {-e} (fun j h1 h2 => by
        rw [Finset.mem_singleton]; omega), Finset.sum_singleton, term]
      congr 2; ring
    have h2 : cf (w * u) (e + 0) = cf w e * cf u 0 := by
      rw [cf_mul_window (low_ord w) hul {0} (fun j h1 h2 => by
        rw [Finset.mem_singleton]; omega), Finset.sum_singleton, term, τ_zero]
      simp
    have h3 : τ (-e) (cf w e) * cf w⁻¹ (-e) = 1 := by
      have := cf_mul_ord w w⁻¹
      rw [mul_inv_cancel₀ hw0, hoi, show e + -e = 0 by ring, cf_one_zero] at this
      exact this.symm
    calc cf (w * u * w⁻¹) 0 = cf (w * u * w⁻¹) (e + 0 + -e) := by congr 1; ring
      _ = τ (-e) (cf w e) * τ (-e) (cf u 0) * cf w⁻¹ (-e) := by rw [h1, h2, map_mul]
      _ = τ (-e) (cf u 0) * (τ (-e) (cf w e) * cf w⁻¹ (-e)) := by ring
      _ = τ (-e) (cf u 0) := by rw [h3, mul_one]

/-! ## `θ ∈ L` from algebraicity and shift-stability (the trace argument, via the minimal polynomial) -/

theorem comp_X_add_C_coeff_pred {F : Type*} [Field F] [CharZero F] {m : F[X]} (hm : m.Monic)
    (hd : 1 ≤ m.natDegree) (c : F) :
    (m.comp (X + C c)).coeff (m.natDegree - 1) = m.coeff (m.natDegree - 1) + m.natDegree * c := by
  set d := m.natDegree
  rw [← taylor_apply, taylor_coeff]
  have hle : (hasseDeriv (d - 1) m).natDegree ≤ 1 := by
    have h : (hasseDeriv (d - 1) m).natDegree ≤ m.natDegree - (d - 1) :=
      natDegree_hasseDeriv_le m (d - 1)
    have : m.natDegree = d := rfl
    omega
  rw [eq_X_add_C_of_natDegree_le_one hle]
  simp only [eval_add, eval_mul, eval_C, eval_X, hasseDeriv_coeff, zero_add]
  rw [Nat.choose_self, show 1 + (d - 1) = d by omega, Nat.choose_symm_of_eq_add (show d = (d - 1) + 1 by omega),
    Nat.choose_one_right, hm.coeff_natDegree]
  push_cast; ring

theorem theta_mem_of_shift (L : Subfield Kt) (hℂ : ∀ c : ℂ, algebraMap ℂ Kt c ∈ L)
    (halg : IsAlgebraic L θK) {n : ℤ} (hn : n ≠ 0) (hσ : ∀ c ∈ L, τ n c ∈ L) : θK ∈ L := by
  set m := minpoly L θK
  have hint : IsIntegral L θK := halg.isIntegral
  have hm : m.Monic := minpoly.monic hint
  have hd : 1 ≤ m.natDegree := minpoly.natDegree_pos hint
  set d := m.natDegree
  -- `σ` on `L`
  let σL : L →+* L := RingHom.codRestrict ((τ n : Kt →+* Kt).comp L.subtype) L (fun x => hσ x x.2)
  have hσL : ∀ x : L, ((σL x : L) : Kt) = τ n x := fun _ => rfl
  let e' : L := ⟨algebraMap ℂ Kt n, hℂ n⟩
  have hτθ : τ n θK = θK - algebraMap L Kt e' := by rw [τ_X]; rfl
  -- `m^σ (θ - n) = 0`
  have h1 : aeval (τ n θK) (m.map σL) = 0 := by
    rw [aeval_def, eval₂_map]
    have : (algebraMap L Kt).comp σL = (τ n : Kt →+* Kt).comp (algebraMap L Kt) := by
      ext x; rfl
    rw [this]
    calc _ = (τ n : Kt →+* Kt) (m.eval₂ (algebraMap L Kt) θK) := (hom_eval₂ _ _ _ _).symm
      _ = 0 := by rw [← aeval_def, minpoly.aeval, map_zero]
  have h2 : aeval (τ n θK) (m.comp (X + C e')) = 0 := by
    rw [aeval_comp, hτθ]; simp only [map_add, aeval_X, aeval_C, sub_add_cancel]
    exact minpoly.aeval _ _
  have hinjσ : Function.Injective σL := σL.injective
  have hm1 : (m.map σL).Monic := hm.map σL
  have hm2 : (m.comp (X + C e')).Monic := hm.comp_X_add_C e'
  have hd1 : (m.map σL).natDegree = d := natDegree_map_eq_of_injective hinjσ m
  have hd2 : (m.comp (X + C e')).natDegree = d := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  set q := m.map σL - m.comp (X + C e')
  have hq : q = 0 := by
    by_contra hq0
    have hdeg : q.degree < d := by
      have := degree_sub_lt (p := m.map σL) (q := m.comp (X + C e'))
        (by rw [degree_eq_natDegree hm1.ne_zero, degree_eq_natDegree hm2.ne_zero, hd1, hd2])
        hm1.ne_zero (by rw [hm1.leadingCoeff, hm2.leadingCoeff])
      rwa [degree_eq_natDegree hm1.ne_zero, hd1] at this
    set q' := q.comp (X - C e')
    have hq' : q' ≠ 0 := by
      intro h0
      apply hq0
      have : q'.comp (X + C e') = q := by
        rw [comp_assoc]; simp
      rw [← this, h0, zero_comp]
    have hq'0 : aeval θK q' = 0 := by
      rw [aeval_comp]
      simp only [map_sub, aeval_X, aeval_C]
      rw [← hτθ, show q = m.map σL - m.comp (X + C e') from rfl, map_sub, h1, h2, sub_zero]
    have := minpoly.degree_le_of_ne_zero L θK hq' hq'0
    have hq'deg : q'.degree = q.degree := by
      rw [show q' = q.comp (X - C e') from rfl]
      rcases eq_or_ne q 0 with h | h
      · rw [h, zero_comp]
      · rw [degree_eq_natDegree h, degree_eq_natDegree (by exact hq'), natDegree_comp,
          natDegree_X_sub_C, mul_one]
    rw [hq'deg, degree_eq_natDegree hm.ne_zero] at this
    exact absurd (lt_of_le_of_lt this hdeg) (lt_irrefl _)
  -- compare the coefficients at `d - 1`
  have hcoef := congrArg (fun p => p.coeff (d - 1)) (sub_eq_zero.1 hq)
  simp only [coeff_map] at hcoef
  rw [comp_X_add_C_coeff_pred hm hd] at hcoef
  set a := m.coeff (d - 1)
  have hτa : τ n (a : Kt) = a + d * algebraMap ℂ Kt n := by
    have := congrArg (fun x : L => (x : Kt)) hcoef
    simp only [hσL] at this
    push_cast at this
    exact this
  -- `h = -a/d`, `θ - h` is `τ n`-invariant
  have hdK : (d : Kt) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hinv : τ n (θK + (a : Kt) / d) = θK + (a : Kt) / d := by
    have he : algebraMap L Kt e' = algebraMap ℂ Kt n := rfl
    rw [map_add, map_div₀, hτa, hτθ, he, map_natCast]
    field_simp
    ring
  obtain ⟨c, hc⟩ := periodic_const hn hinv
  have : θK = algebraMap ℂ Kt c - (a : Kt) / d := by rw [← hc]; ring
  rw [this]
  exact L.sub_mem (hℂ c) (L.div_mem a.2 (natCast_mem L d))

/-! ## `lem:Lfield` in `𝒮_x` -/

theorem θX_pow (i : ℕ) : θX ^ i = mono 0 (θK ^ i) := by
  induction i with
  | zero => rw [pow_zero, pow_zero, mono_zero_one]
  | succ i ih => rw [pow_succ, ih, θX, mono_mul_mono, τ_zero, add_zero, pow_succ]

/-- `θ` is algebraic over `L` once the powers of `θ` are left dependent over `E'`. -/
theorem theta_algebraic (E' : Subfield SX) {r : ℕ} {u : ℕ → SX} (hu : ∀ i, u i ∈ E')
    (hne : ∃ i ∈ Finset.range (r + 1), u i ≠ 0)
    (hrel : ∑ i ∈ Finset.range (r + 1), u i * θX ^ i = 0) : IsAlgebraic (resL E') θK := by
  classical
  set S := (Finset.range (r + 1)).filter fun i => u i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi, hi0⟩ := hne; exact ⟨i, Finset.mem_filter.2 ⟨hi, hi0⟩⟩
  obtain ⟨i0, hi0S, hmin⟩ := S.exists_min_image (fun i => ord (u i)) hS
  have hi0 : u i0 ≠ 0 := (Finset.mem_filter.1 hi0S).2
  set v : ℕ → SX := fun i => (u i0)⁻¹ * u i
  have hvE : ∀ i, v i ∈ E' := fun i => E'.mul_mem (E'.inv_mem (hu i0)) (hu i)
  have hord_inv : ord (u i0)⁻¹ = -ord (u i0) := by
    have := ord_mul hi0 (inv_ne_zero hi0)
    rw [mul_inv_cancel₀ hi0, ord_one] at this; omega
  have hvl : ∀ i ∈ Finset.range (r + 1), Low (v i) 0 := by
    intro i hi
    by_cases hui : u i = 0
    · intro k _; simp [v, hui]
    · have := hmin i (Finset.mem_filter.2 ⟨hi, hui⟩)
      have hl := (low_ord (u i0)⁻¹).mul (low_ord (u i))
      rw [hord_inv] at hl
      exact hl.mono (by omega)
  have hvrel : ∑ i ∈ Finset.range (r + 1), v i * θX ^ i = 0 := by
    simp only [v, mul_assoc, ← Finset.mul_sum, hrel, mul_zero]
  have hcf := congrArg (fun f => cf f 0) hvrel
  simp only [cf_sum, cf_zero, θX_pow, cf_mul_mono, sub_zero, τ_zero] at hcf
  let ℓ : ℕ → resL E' := fun i =>
    if h : i ∈ Finset.range (r + 1) then ⟨cf (v i) 0, v i, hvE i, hvl i h, rfl⟩ else 0
  set P : (resL E')[X] := ∑ i ∈ Finset.range (r + 1), C (ℓ i) * X ^ i
  have hℓ0 : ℓ i0 = 1 := by
    have hmem := (Finset.mem_filter.1 hi0S).1
    apply Subtype.ext
    simp only [ℓ, dif_pos hmem, v]
    rw [inv_mul_cancel₀ hi0, cf_one_zero]; rfl
  refine ⟨P, ?_, ?_⟩
  · intro hP
    have := congrArg (fun p => p.coeff i0) hP
    simp only [P, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single i0 (fun j _ hj => if_neg (Ne.symm hj))
      (fun h => absurd (Finset.mem_filter.1 hi0S).1 h), if_pos rfl, hℓ0] at this
    exact one_ne_zero this
  · simp only [P, map_sum, map_mul, aeval_C, aeval_X_pow]
    rw [← hcf]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [ℓ, dif_pos hi]
    rfl

/-- **Lemma `lem:Lfield`** (in `𝒮_x`): if `E' ⊂ 𝒮_x` is a subfield containing the scalars, the powers
of `θ` are left dependent over `E'`, and `E'` has an element of nonzero order, then `L = ℂ(θ)`;
in particular there is `ϑ ∈ E'` with `ϑ - θ` of shifts `≥ 1`. -/
theorem exists_vartheta (E' : Subfield SX) (hs : ∀ c : ℂ, scal c ∈ E') {r : ℕ} {u : ℕ → SX}
    (hu : ∀ i, u i ∈ E') (hne : ∃ i ∈ Finset.range (r + 1), u i ≠ 0)
    (hrel : ∑ i ∈ Finset.range (r + 1), u i * θX ^ i = 0) {w : SX} (hw : w ∈ E') (hw0 : w ≠ 0)
    (hwo : ord w ≠ 0) : ∃ ϑ ∈ E', Low (ϑ - θX) 1 := by
  have hθ := theta_mem_of_shift (resL E') (scal_mem_resL E' hs) (theta_algebraic E' hu hne hrel)
    (n := -ord w) (by omega) (fun c hc => resL_shift E' hw hw0 hc)
  obtain ⟨ϑ, hϑ, hl, hc⟩ := hθ
  refine ⟨ϑ, hϑ, fun i hi => ?_⟩
  rw [cf_sub, θX, cf_mono]
  by_cases hi0 : i = 0
  · subst hi0; rw [if_pos rfl, hc, sub_self]
  · rw [if_neg hi0, hl i (by omega), sub_zero]

end DC1.H1Skew
