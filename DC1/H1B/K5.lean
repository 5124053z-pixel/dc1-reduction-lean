import DC1.H1B.K1
import DC1.Indicial.Roots

/-!
# K4, K5 (`C:lem:K45`) for operators preserving a lattice of `ℂ((u))`

`K5_res` : if `P ∈ ℂ(u)[∂]` of order `a ≥ 1` with `m_a(0) ≠ 0` preserves a lattice, then `P` has
no shift below `-a` (so `m_{a-1}` has at most a simple pole) and `Res₀ m_{a-1} ∈ a ℤ · m_a(0)`.
-/

noncomputable section

namespace DC1.H1B

open DC1 DC1.HalfInt DC1.H1Band Polynomial

theorem coeff_mul_ball {x y : LS} {p q : ℤ} (hx : x ∈ ballLS p) (hy : y ∈ ballLS q) :
    (x * y).coeff (p + q) = x.coeff p * y.coeff q := by
  rw [HahnSeries.coeff_mul]
  rw [Finset.sum_eq_single (p, q)]
  · intro ij hij hne
    rw [Finset.mem_addAntidiagonal] at hij
    obtain ⟨h1, h2, h3⟩ := hij
    have a1 : p ≤ ij.1 := by by_contra h; exact h1 (hx _ (by omega))
    have a2 : q ≤ ij.2 := by by_contra h; exact h2 (hy _ (by omega))
    exact absurd (Prod.ext (by omega) (by omega)) hne
  · intro h
    rw [Finset.mem_addAntidiagonal] at h
    by_contra h'
    apply h
    refine ⟨?_, ?_, rfl⟩
    · intro e; exact h' (by rw [show x.coeff (p, q).1 = 0 from e, zero_mul])
    · intro e; exact h' (by rw [show y.coeff (p, q).2 = 0 from e, mul_zero])

/-- The lowest coefficient of `P v`: `(P v)_{n-w} = f_{-w}(n) v_n`. -/
theorem actL_coeff_low {P : Rt} {w : ℤ} (hP : Indicial.LowerBd P (-w)) {n : ℤ} {v : LS}
    (hv : v ∈ ballLS n) :
    (actL P v).coeff (n - w) = (shiftPoly P (-w)).eval (n : ℂ) * v.coeff n := by
  rw [actL_apply, HahnSeries.coeff_sum, shiftPoly, eval_finset_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : lser ((coeffs P).coeff j) ∈ ballLS (-w + j) := fun k hk => hP j k hk
  have h2 : (dLS : LS → LS)^[j] v ∈ ballLS (n - j) := dLS_iterate_mem j hv
  rw [show n - w = (-w + j) + (n - j) by ring, coeff_mul_ball h1 h2, dLS_iterate_coeff,
    eval_mul, eval_C, sub_add_cancel]
  push_cast
  rw [sub_add_cancel, mul_assoc]
  rfl

/-- **K4**: the least order in each class mod `w` is a root of `f_{-w}`. -/
theorem K4_root (P : Rt) (L : Submodule ℂ LS) (M : ℕ) (hlo : ballLS M ≤ L)
    (hhi : L ≤ ballLS (-(M : ℤ))) (hst : ∀ u ∈ L, actL P u ∈ L) {w : ℕ} (hw : 1 ≤ w)
    (hP : Indicial.LowerBd P (-(w : ℤ))) (r : ℕ) (hr : r < w) :
    ∃ n : ℤ, n % w = r ∧ (shiftPoly P (-(w : ℤ))).eval (n : ℂ) = 0 := by
  classical
  set S : ℤ → Prop := fun n => n % w = r ∧ ∃ v ∈ L, v ≠ 0 ∧ v.order = n
  have hbdd : ∃ b : ℤ, ∀ z, S z → b ≤ z := by
    refine ⟨-(M : ℤ), fun z ⟨_, v, hv, hv0, hvo⟩ => ?_⟩
    rw [← hvo]; exact (mem_ballLS_iff hv0).1 (hhi hv)
  have hne : ∃ z, S z := by
    refine ⟨(M : ℤ) * w + r, ?_, HahnSeries.single ((M : ℤ) * w + r) 1, hlo ?_, ?_, ?_⟩
    · rw [show (M : ℤ) * w + r = r + w * M by ring, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · exact single_mem_ballLS (by nlinarith) 1
    · simp
    · exact HahnSeries.order_single one_ne_zero
  obtain ⟨n, ⟨hnr, v, hv, hv0, hvo⟩, hmin⟩ := Int.exists_least_of_bdd hbdd hne
  refine ⟨n, hnr, ?_⟩
  by_contra hf
  have hvn : v ∈ ballLS n := (mem_ballLS_iff hv0).2 hvo.ge
  have hc := actL_coeff_low hP hvn
  have hvc : v.coeff n ≠ 0 := hvo ▸ coeff_order_ne hv0
  have hu : actL P v ∈ ballLS (n - w) := by
    have := actL_ball hP hvn; rwa [← sub_eq_add_neg] at this
  have huc : (actL P v).coeff (n - w) ≠ 0 := by rw [hc]; exact mul_ne_zero hf hvc
  have hu0 : actL P v ≠ 0 := fun h => huc (by rw [h]; rfl)
  have huo : (actL P v).order = n - w :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero huc) ((mem_ballLS_iff hu0).1 hu)
  have := hmin (n - w) ⟨by rw [sub_eq_add_neg, show -(w : ℤ) = w * (-1) by ring,
    Int.add_mul_emod_self_left]; exact hnr, actL P v, hst v hv, hu0, huo⟩
  omega

theorem descPochhammer_coeff_pred (n : ℕ) :
    2 * (descPochhammer ℂ (n + 1)).coeff n = -((n + 1 : ℕ) * n : ℂ) := by
  induction n with
  | zero => simp [descPochhammer_one]
  | succ n ih =>
    rw [descPochhammer_succ_right, show ((n + 1 : ℕ) : ℂ[X]) = C ((n + 1 : ℕ) : ℂ) by simp,
      mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C, mul_sub, ih]
    have hm := monic_descPochhammer ℂ (n + 1)
    have hd := descPochhammer_natDegree ℂ (n + 1)
    have : (descPochhammer ℂ (n + 1)).coeff (n + 1) = 1 := by
      have := hm.coeff_natDegree; rwa [hd] at this
    rw [this]; push_cast; ring

theorem descPochhammer_coeff_self (j : ℕ) : (descPochhammer ℂ j).coeff j = 1 := by
  have := (monic_descPochhammer ℂ j).coeff_natDegree
  rwa [descPochhammer_natDegree] at this

theorem shiftPoly_natDegree_le (P : Rt) (s : ℤ) {a : ℕ} (hord : (coeffs P).natDegree = a) :
    (shiftPoly P s).natDegree ≤ a := by
  rw [Indicial.shiftPoly_eq_range, hord]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [descPochhammer_natDegree]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)

/-- **K5(2)**. -/
theorem K5_res (P : Rt) {a : ℕ} (ha : 1 ≤ a) (hord : (coeffs P).natDegree = a)
    (hlead : IsU0 (lser ((coeffs P).coeff a))) (L : Submodule ℂ LS) (M : ℕ)
    (hlo : ballLS M ≤ L) (hhi : L ≤ ballLS (-(M : ℤ))) (hst : ∀ u ∈ L, actL P u ∈ L) :
    Indicial.LowerBd P (-(a : ℤ)) ∧ ∃ μ : ℤ, (lser ((coeffs P).coeff (a - 1))).coeff (-1) =
      a * μ * (lser ((coeffs P).coeff a)).coeff 0 := by
  classical
  -- Step 1: no shift below `-a`.
  have hLa : Indicial.LowerBd P (-(a : ℤ)) := by
    by_contra hno
    have hex : ∃ w : ℕ, Indicial.LowerBd P (-(w : ℤ)) := Indicial.exists_lowerBd_nat P
    set w0 := Nat.find hex
    have hw0 : Indicial.LowerBd P (-(w0 : ℤ)) := Nat.find_spec hex
    have haw : a < w0 := by
      by_contra h; exact hno (Indicial.lowerBd_mono hw0 (by omega))
    have hmin : ¬Indicial.LowerBd P (-((w0 - 1 : ℕ) : ℤ)) := Nat.find_min hex (by omega)
    set f := shiftPoly P (-(w0 : ℤ))
    have hf0 : f ≠ 0 := by
      intro hf
      apply hmin
      intro j k hk
      rcases (show k < -(w0 : ℤ) + j ∨ k = -(w0 : ℤ) + j by push_cast [Nat.cast_sub (by omega : 1 ≤ w0)] at hk; omega) with h | h
      · exact hw0 j k h
      · rw [h]; exact Indicial.coeff0_eq_zero_of_shiftPoly P _ hf j
    have hdeg : f.natDegree ≤ a - 1 := by
      simp only [f]; rw [Indicial.shiftPoly_eq_range, hord, Finset.sum_range_succ]
      have h0 : coeff0 ((coeffs P).coeff a) (-(w0 : ℤ) + a) = 0 := hlead.1 _ (by omega)
      rw [h0, map_zero, zero_mul, add_zero]
      refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [descPochhammer_natDegree]; have := Finset.mem_range.1 hj; omega
    choose n hn hroot using K4_root P L M hlo hhi hst (w := w0) (by omega) hw0
    set Z : Finset ℂ := (Finset.range w0).attach.image fun r => ((n r.1 (Finset.mem_range.1 r.2) : ℤ) : ℂ)
    have hZ : Z.card = w0 := by
      rw [Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
      intro r s hrs
      have h := Int.cast_injective (α := ℂ) hrs
      have hr := hn r.1 (Finset.mem_range.1 r.2)
      have hs := hn s.1 (Finset.mem_range.1 s.2)
      rw [h] at hr
      exact Subtype.ext (by omega)
    have hsub : Z.val ⊆ f.roots := by
      intro x hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 (show x ∈ Z from hx)
      rw [mem_roots hf0]; exact hroot _ _
    have := card_le_degree_of_subset_roots hsub
    omega
  refine ⟨hLa, ?_⟩
  -- Step 2: the indicial polynomial `f = f_{-a}`.
  set f := shiftPoly P (-(a : ℤ))
  set c : ℕ → ℂ := fun j => coeff0 ((coeffs P).coeff j) (-(a : ℤ) + j)
  have hf : f = ∑ j ∈ Finset.range (a + 1), C (c j) * descPochhammer ℂ j := by
    simp only [f, c]; rw [Indicial.shiftPoly_eq_range, hord]
  have hcoef : ∀ k, f.coeff k = ∑ j ∈ Finset.range (a + 1), c j * (descPochhammer ℂ j).coeff k := by
    intro k; rw [hf, finset_sum_coeff]; simp [coeff_C_mul]
  have hca : c a = (lser ((coeffs P).coeff a)).coeff 0 := by simp [c]; rfl
  have hlam : c a ≠ 0 := by rw [hca]; exact hlead.2
  have hfa : f.coeff a = c a := by
    rw [hcoef, Finset.sum_eq_single a]
    · rw [descPochhammer_coeff_self, mul_one]
    · intro j hj hja
      rw [coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree]; have := Finset.mem_range.1 hj; omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have hfb : 2 * f.coeff b = 2 * c (b + 1) * (descPochhammer ℂ (b + 1)).coeff b + 2 * c b := by
    rw [hcoef, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
    · rw [descPochhammer_coeff_self]; ring
    · intro j hj
      rw [coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree]; have := Finset.mem_range.1 hj; omega), mul_zero]
  have hdeg : f.natDegree = b + 1 :=
    le_antisymm (shiftPoly_natDegree_le P _ hord) (le_natDegree_of_ne_zero (by rw [hfa]; exact hlam))
  have hf0 : f ≠ 0 := fun h => hlam (by rw [← hfa, h, coeff_zero])
  -- Step 3: the `a` roots.
  choose n hn hroot using K4_root P L M hlo hhi hst (w := b + 1) (by omega) hLa
  set Z : Finset ℂ := (Finset.range (b + 1)).attach.image
    fun r => ((n r.1 (Finset.mem_range.1 r.2) : ℤ) : ℂ)
  have hinj : Function.Injective fun r : (Finset.range (b + 1)) =>
      ((n r.1 (Finset.mem_range.1 r.2) : ℤ) : ℂ) := by
    intro r s hrs
    have h := Int.cast_injective (α := ℂ) hrs
    have hr := hn r.1 (Finset.mem_range.1 r.2)
    have hs := hn s.1 (Finset.mem_range.1 s.2)
    rw [h] at hr
    exact Subtype.ext (by omega)
  have hZ : Z.card = b + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_range]
  have hsub : Z.val ⊆ f.roots := by
    intro x hx
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 (show x ∈ Z from hx)
    rw [mem_roots hf0]; exact hroot _ _
  have hroots : f.roots = Z.val := by
    symm
    apply Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset Z.nodup).2 hsub)
    rw [Finset.card_val, hZ, ← hdeg]; exact card_roots' f
  have hcard : Multiset.card f.roots = f.natDegree := by rw [hroots, Finset.card_val, hZ, hdeg]
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hvieta : f.coeff b = c (b + 1) * -Z.sum id := by
    have h1 := multiset_prod_X_sub_C_coeff_card_pred f.roots (by rw [hcard, hdeg]; omega)
    rw [hcard, hdeg, Nat.add_sub_cancel] at h1
    conv_lhs => rw [← hprod]
    rw [coeff_C_mul, h1, leadingCoeff, hdeg, hfa, hroots, Finset.sum_eq_multiset_sum,
      Multiset.map_id]
  -- Step 4: arithmetic.
  have hsum : Z.sum id = ∑ r ∈ (Finset.range (b + 1)).attach,
      ((n r.1 (Finset.mem_range.1 r.2) : ℤ) : ℂ) := by
    rw [Finset.sum_image (fun r _ s _ h => hinj h)]; rfl
  set k : ℤ := ∑ r ∈ (Finset.range (b + 1)).attach, n r.1 (Finset.mem_range.1 r.2) / (b + 1 : ℕ)
  have hdecomp : ∑ r ∈ (Finset.range (b + 1)).attach, n r.1 (Finset.mem_range.1 r.2) =
      ∑ r ∈ Finset.range (b + 1), (r : ℤ) + (b + 1 : ℕ) * k := by
    rw [Finset.mul_sum, ← Finset.sum_attach (Finset.range (b + 1)) (fun r => (r : ℤ)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have := Int.mul_ediv_add_emod (n r.1 (Finset.mem_range.1 r.2)) (b + 1 : ℕ)
    rw [hn] at this; linarith
  have hgauss : (∑ r ∈ Finset.range (b + 1), (r : ℤ)) * 2 = (b + 1 : ℕ) * b := by
    have := Finset.sum_range_id_mul_two (b + 1)
    rw [Nat.add_sub_cancel] at this
    have h := congrArg (Nat.cast (R := ℤ)) this
    push_cast at h ⊢; exact h
  have hsumC : 2 * Z.sum id = ((b + 1 : ℕ) * b : ℂ) + 2 * ((b + 1 : ℕ) * k : ℂ) := by
    rw [hsum, show ∑ r ∈ (Finset.range (b + 1)).attach, ((n r.1 (Finset.mem_range.1 r.2) : ℤ) : ℂ)
      = ((∑ r ∈ (Finset.range (b + 1)).attach, n r.1 (Finset.mem_range.1 r.2) : ℤ) : ℂ) by push_cast; rfl,
      hdecomp]
    have h2 : ((∑ r ∈ Finset.range (b + 1), (r : ℤ) : ℤ) : ℂ) * 2 = ((b + 1 : ℕ) * b : ℂ) := by
      exact_mod_cast hgauss
    push_cast at h2 ⊢
    linear_combination h2
  have hdesc := descPochhammer_coeff_pred b
  refine ⟨-k, ?_⟩
  have hcb : (lser ((coeffs P).coeff (b + 1 - 1))).coeff (-1) = c b := by
    simp only [c, Nat.add_sub_cancel]
    congr 1; push_cast; ring
  rw [hcb, ← hca]
  -- `2 f_b = 2 c_{a} desc + 2 c_b` and `f_b = -c_a Σ n_r`
  have e1 := hfb
  rw [hvieta] at e1
  push_cast at hdesc hsumC ⊢
  linear_combination (-(1 : ℂ) / 2) * e1 + (-(c (b + 1)) / 2) * hsumC + (-(c (b + 1)) / 2) * hdesc

end DC1.H1B
