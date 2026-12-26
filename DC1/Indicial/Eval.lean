import DC1.H1.Skew

/-!
# Evaluation of rational functions of `θ` at a point

`RegAt a c`: `c ∈ ℂ(θ)` is regular at `a` (`c = p/q`, `q(a) ≠ 0`); `evR a c` its value. Used to
specialise the shift series `C`, `P' = C⁻¹PC` (with coefficients in `ℂ(θ)`) at the exponents
`β + n`, `n` large (Remark after Lemma `lem:C`).
-/

noncomputable section

namespace DC1.Indicial

open DC1 Polynomial

/-- `c` is regular at `a`. -/
def RegAt (a : ℂ) (c : Kt) : Prop :=
  ∃ p q : ℂ[X], q.eval a ≠ 0 ∧ c * algebraMap ℂ[X] Kt q = algebraMap ℂ[X] Kt p

open Classical in
/-- The value at `a` (`0` if not regular). -/
def evR (a : ℂ) (c : Kt) : ℂ :=
  if h : RegAt a c then h.choose.eval a / h.choose_spec.choose.eval a else 0

theorem algebraMap_inj_K {p q : ℂ[X]} (h : algebraMap ℂ[X] Kt p = algebraMap ℂ[X] Kt q) : p = q :=
  IsFractionRing.injective ℂ[X] Kt h

theorem evR_eq {a : ℂ} {c : Kt} {p q : ℂ[X]} (hq : q.eval a ≠ 0)
    (h : c * algebraMap ℂ[X] Kt q = algebraMap ℂ[X] Kt p) : evR a c = p.eval a / q.eval a := by
  have hr : RegAt a c := ⟨p, q, hq, h⟩
  rw [evR, dite_cond_eq_true (eq_true hr)]
  obtain ⟨hq', h'⟩ := hr.choose_spec.choose_spec
  set p' := hr.choose
  set q' := hr.choose_spec.choose
  have : p' * q = p * q' := by
    apply algebraMap_inj_K
    rw [map_mul, map_mul, ← h', ← h]; ring
  have := congrArg (eval a) this
  simp only [eval_mul] at this
  field_simp
  linear_combination this

theorem regAt_poly (a : ℂ) (p : ℂ[X]) : RegAt a (algebraMap ℂ[X] Kt p) :=
  ⟨p, 1, by simp, by simp⟩

theorem evR_poly (a : ℂ) (p : ℂ[X]) : evR a (algebraMap ℂ[X] Kt p) = p.eval a := by
  rw [evR_eq (p := p) (q := 1) (by simp) (by simp)]; simp

theorem algebraMap_C_K (c : ℂ) : algebraMap ℂ Kt c = algebraMap ℂ[X] Kt (C c) := by
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_eq]

theorem regAt_const (a c : ℂ) : RegAt a (algebraMap ℂ Kt c) := by
  rw [algebraMap_C_K]; exact regAt_poly a _

theorem evR_const (a c : ℂ) : evR a (algebraMap ℂ Kt c) = c := by
  rw [algebraMap_C_K, evR_poly, eval_C]

theorem regAt_zero (a : ℂ) : RegAt a 0 := by simpa using regAt_poly a 0

theorem regAt_one (a : ℂ) : RegAt a 1 := by simpa using regAt_poly a 1

theorem RegAt.add {a : ℂ} {c d : Kt} (hc : RegAt a c) (hd : RegAt a d) : RegAt a (c + d) := by
  obtain ⟨p, q, hq, h⟩ := hc
  obtain ⟨p', q', hq', h'⟩ := hd
  refine ⟨p * q' + p' * q, q * q', by simp [hq, hq'], ?_⟩
  rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']; ring

theorem RegAt.mul {a : ℂ} {c d : Kt} (hc : RegAt a c) (hd : RegAt a d) : RegAt a (c * d) := by
  obtain ⟨p, q, hq, h⟩ := hc
  obtain ⟨p', q', hq', h'⟩ := hd
  refine ⟨p * p', q * q', by simp [hq, hq'], ?_⟩
  rw [map_mul, map_mul, ← h, ← h']; ring

theorem RegAt.neg {a : ℂ} {c : Kt} (hc : RegAt a c) : RegAt a (-c) := by
  obtain ⟨p, q, hq, h⟩ := hc
  exact ⟨-p, q, hq, by rw [map_neg, ← h]; ring⟩

theorem RegAt.sub {a : ℂ} {c d : Kt} (hc : RegAt a c) (hd : RegAt a d) : RegAt a (c - d) := by
  rw [sub_eq_add_neg]; exact hc.add hd.neg

theorem evR_add {a : ℂ} {c d : Kt} (hc : RegAt a c) (hd : RegAt a d) :
    evR a (c + d) = evR a c + evR a d := by
  obtain ⟨p, q, hq, h⟩ := hc
  obtain ⟨p', q', hq', h'⟩ := hd
  rw [evR_eq hq h, evR_eq hq' h', evR_eq (p := p * q' + p' * q) (q := q * q') (by simp [hq, hq'])
    (by rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']; ring)]
  simp only [eval_add, eval_mul]
  field_simp

theorem evR_mul {a : ℂ} {c d : Kt} (hc : RegAt a c) (hd : RegAt a d) :
    evR a (c * d) = evR a c * evR a d := by
  obtain ⟨p, q, hq, h⟩ := hc
  obtain ⟨p', q', hq', h'⟩ := hd
  rw [evR_eq hq h, evR_eq hq' h', evR_eq (p := p * p') (q := q * q') (by simp [hq, hq'])
    (by rw [map_mul, map_mul, ← h, ← h']; ring)]
  simp only [eval_mul]
  field_simp

theorem evR_neg {a : ℂ} {c : Kt} (hc : RegAt a c) : evR a (-c) = -evR a c := by
  obtain ⟨p, q, hq, h⟩ := hc
  rw [evR_eq hq h, evR_eq (p := -p) (q := q) hq (by rw [map_neg, ← h]; ring)]
  simp only [eval_neg]; ring

theorem evR_sub {a : ℂ} {c d : Kt} (hc : RegAt a c) (hd : RegAt a d) :
    evR a (c - d) = evR a c - evR a d := by
  rw [sub_eq_add_neg, evR_add hc hd.neg, evR_neg hd]; ring

theorem evR_zero (a : ℂ) : evR a 0 = 0 := by simpa using evR_poly a 0

theorem evR_one (a : ℂ) : evR a 1 = 1 := by simpa using evR_poly a 1

theorem RegAt.inv {a : ℂ} {c : Kt} (hc : RegAt a c) (h0 : evR a c ≠ 0) : RegAt a c⁻¹ := by
  obtain ⟨p, q, hq, h⟩ := hc
  rw [evR_eq hq h] at h0
  have hp : p.eval a ≠ 0 := fun h' => h0 (by rw [h', zero_div])
  have hp0 : algebraMap ℂ[X] Kt p ≠ 0 := by
    intro h'; apply hp; rw [show p = 0 from algebraMap_inj_K (by rw [h', map_zero])]; simp
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_mul] at h; exact hp0 h.symm
  exact ⟨q, p, hp, by rw [← h, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]⟩

theorem evR_inv {a : ℂ} {c : Kt} (hc : RegAt a c) (h0 : evR a c ≠ 0) :
    evR a c⁻¹ = (evR a c)⁻¹ := by
  have h1 := evR_mul hc (hc.inv h0)
  have hc0 : c ≠ 0 := by rintro rfl; exact h0 (evR_zero a)
  rw [mul_inv_cancel₀ hc0, evR_one] at h1
  exact (eq_inv_of_mul_eq_one_right h1.symm)

theorem RegAt.sum {ι : Type*} (s : Finset ι) {a : ℂ} {F : ι → Kt} (h : ∀ i ∈ s, RegAt a (F i)) :
    RegAt a (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regAt_zero a
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem evR_sum {ι : Type*} (s : Finset ι) {a : ℂ} {F : ι → Kt} (h : ∀ i ∈ s, RegAt a (F i)) :
    evR a (∑ i ∈ s, F i) = ∑ i ∈ s, evR a (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evR_zero a
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, RegAt a (F j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, evR_add (h i (Finset.mem_insert_self _ _))
      (RegAt.sum s h'), ih h']

/-! ## Shifts `τ n : c(θ) ↦ c(θ - n)` -/

theorem τ_poly (n : ℤ) (p : ℂ[X]) :
    H1Skew.τ n (algebraMap ℂ[X] Kt p) = algebraMap ℂ[X] Kt (p.comp (X - C (n : ℂ))) := by
  rw [H1Skew.τ, affK_algebraMap]
  congr 2
  simp [sub_eq_add_neg]

theorem regAt_τ {a : ℂ} {c : Kt} (n : ℤ) (hc : RegAt a c) : RegAt (a + n) (H1Skew.τ n c) := by
  obtain ⟨p, q, hq, h⟩ := hc
  refine ⟨p.comp (X - C (n : ℂ)), q.comp (X - C (n : ℂ)), by simpa using hq, ?_⟩
  rw [← τ_poly, ← τ_poly, ← h, map_mul]

theorem evR_τ {a : ℂ} {c : Kt} (n : ℤ) (hc : RegAt a c) : evR (a + n) (H1Skew.τ n c) = evR a c := by
  obtain ⟨p, q, hq, h⟩ := hc
  rw [evR_eq hq h, evR_eq (p := p.comp (X - C (n : ℂ))) (q := q.comp (X - C (n : ℂ)))
    (by simpa using hq) (by rw [← τ_poly, ← τ_poly, ← h, map_mul])]
  simp

/-- `c` has only finitely many poles: it is regular at `a + n` for all large `n`. -/
theorem eventually_regAt (c : Kt) (a : ℂ) : ∃ M : ℤ, ∀ n ≥ M, RegAt (a + n) c := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) c
  have hq0 : (q : ℂ[X]) ≠ 0 := nonZeroDivisors.ne_zero hq
  obtain ⟨M, hM⟩ := exists_nonroot' hq0 a
  refine ⟨M, fun n hn => ⟨p, q, hM n hn, ?_⟩⟩
  have : algebraMap ℂ[X] Kt q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] Kt)).2 hq0
  field_simp
where
  exists_nonroot' {f : ℂ[X]} (hf : f ≠ 0) (a : ℂ) : ∃ M : ℤ, ∀ n ≥ M, f.eval (a + n) ≠ 0 := by
    classical
    -- finitely many roots
    have hfin : (f.rootSet ℂ).Finite := Polynomial.rootSet_finite f ℂ
    let S : Finset ℤ := (hfin.toFinset.image fun r => ⌈(r - a).re⌉)
    refine ⟨(∑ x ∈ S, |x|) + 1, fun n hn => ?_⟩
    intro h0
    have hr : a + n ∈ f.rootSet ℂ := by
      rw [Polynomial.mem_rootSet]; exact ⟨hf, by simpa using h0⟩
    have hmem : ⌈((a + n) - a).re⌉ ∈ S :=
      Finset.mem_image.2 ⟨a + n, hfin.mem_toFinset.2 hr, rfl⟩
    have hle : |⌈((a + n) - a).re⌉| ≤ ∑ x ∈ S, |x| :=
      Finset.single_le_sum (f := fun x => |x|) (fun _ _ => abs_nonneg _) hmem
    simp only [add_sub_cancel_left, Complex.intCast_re, Int.ceil_intCast] at hle
    have := le_abs_self n
    omega

end DC1.Indicial
