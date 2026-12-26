import DC1.H1.Skew

/-!
# Units `1 + (positive shifts)` in `𝒮_x`
-/

noncomputable section

namespace DC1.H1Skew

/-- `f` has all shifts `≥ s`. -/
def Low (f : SX) (s : ℤ) : Prop := ∀ i < s, cf f i = 0

theorem low_ord (f : SX) : Low f (ord f) := fun _ hi => cf_lt_ord hi

theorem Low.mono {f : SX} {s t : ℤ} (h : Low f s) (hts : t ≤ s) : Low f t :=
  fun i hi => h i (by omega)

theorem Low.add {f g : SX} {s : ℤ} (hf : Low f s) (hg : Low g s) : Low (f + g) s :=
  fun i hi => by rw [cf_add, hf i hi, hg i hi, add_zero]

theorem Low.neg {f : SX} {s : ℤ} (hf : Low f s) : Low (-f) s :=
  fun i hi => by rw [cf_neg, hf i hi, neg_zero]

theorem Low.mul {f g : SX} {s t : ℤ} (hf : Low f s) (hg : Low g t) : Low (f * g) (s + t) :=
  fun _ hi => cf_mul_lt hf hg hi

theorem low_one : Low 1 0 := fun i hi => cf_one_ne (by omega)

theorem Low.pow {g : SX} {s : ℤ} (hg : Low g s) (n : ℕ) : Low (g ^ n) (n * s) := by
  induction n with
  | zero => simpa using low_one
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul hg).mono (by push_cast; ring_nf; rfl)

theorem Low.sum {ι : Type*} (S : Finset ι) {F : ι → SX} {s : ℤ} (h : ∀ i ∈ S, Low (F i) s) :
    Low (∑ i ∈ S, F i) s := by
  classical
  induction S using Finset.induction_on with
  | empty => intro i _; rw [Finset.sum_empty, cf_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem cf_sum {ι : Type*} (S : Finset ι) (F : ι → SX) (k : ℤ) :
    cf (∑ i ∈ S, F i) k = ∑ i ∈ S, cf (F i) k := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, cf_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cf_add, ih]

/-- `cf (x * y) k` only depends on the coefficients of `y` up to `k - s`. -/
theorem cf_mul_congr_right {f y y' : SX} {s t k : ℤ} (hf : Low f s) (hy : Low y t)
    (hy' : Low y' t) (h : ∀ j ≤ k - s, cf y j = cf y' j) : cf (f * y) k = cf (f * y') k := by
  rw [cf_mul_window hf hy (Finset.Ico t (k - s + 1)) (fun j h1 h2 => by
      rw [Finset.mem_Ico]; omega),
    cf_mul_window hf hy' (Finset.Ico t (k - s + 1)) (fun j h1 h2 => by
      rw [Finset.mem_Ico]; omega)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  rw [term, term, h j (by omega)]

/-- The geometric series `Σ_n (-g)^n` for `g` of shifts `≥ 1`. -/
def geom (g : SX) : SX :=
  mk (fun k => cf (∑ n ∈ Finset.range (k.toNat + 1), (-g) ^ n) k) ⟨0, fun k hk => by
    by_contra hk0
    simp only [Set.mem_setOf_eq, not_le] at hk0
    apply hk
    show cf (∑ n ∈ Finset.range (k.toNat + 1), (-g) ^ n) k = 0
    rw [show k.toNat = 0 by omega, Finset.sum_range_one, pow_zero]
    exact cf_one_ne (by omega)⟩

/-- Truncations of the geometric series. -/
theorem cf_geom {g : SX} (hg : Low g 1) {k : ℤ} {N : ℕ} (hN : k ≤ N) :
    cf (geom g) k = cf (∑ n ∈ Finset.range (N + 1), (-g) ^ n) k := by
  show cf (∑ n ∈ Finset.range (k.toNat + 1), (-g) ^ n) k = _
  rw [cf_sum, cf_sum]
  by_cases hk : k < 0
  · rw [show k.toNat = 0 by omega]
    refine (Finset.sum_subset (by simp) fun n _ hn => ?_)
    rw [Finset.mem_range] at hn
    exact (hg.neg.pow n) k (by nlinarith)
  · refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun n _ hn => ?_
    rw [Finset.mem_range] at hn
    have := (hg.neg.pow n) k
    simp only [mul_one] at this
    exact this (by omega)

theorem low_geom (g : SX) : Low (geom g) 0 := fun k hk => by
  show cf (∑ n ∈ Finset.range (k.toNat + 1), (-g) ^ n) k = 0
  rw [show k.toNat = 0 by omega, Finset.sum_range_one, pow_zero]
  exact cf_one_ne (by omega)

theorem low_partial {g : SX} (hg : Low g 1) (N : ℕ) :
    Low (∑ n ∈ Finset.range (N + 1), (-g) ^ n) 0 :=
  Low.sum _ fun n _ => (hg.neg.pow n).mono (by positivity)

theorem one_add_mul_geom {g : SX} (hg : Low g 1) : (1 + g) * geom g = 1 := by
  ext k
  have hf : Low (1 + g) 0 := low_one.add (hg.mono (by norm_num))
  set N := k.toNat
  have key : ∀ j ≤ k - 0, cf (geom g) j = cf (∑ n ∈ Finset.range (N + 1), (-g) ^ n) j :=
    fun j hj => cf_geom hg (by omega)
  rw [cf_mul_congr_right hf (low_geom g) (low_partial hg N) key]
  have tel : ∀ M : ℕ, (1 + g) * ∑ n ∈ Finset.range (M + 1), (-g) ^ n = 1 - (-g) ^ (M + 1) := by
    intro M
    induction M with
    | zero => simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one, pow_one]; abel
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ' (-g) (M + 1)]
      noncomm_ring
  rw [tel N, cf_sub]
  have := (hg.neg.pow (N + 1)) k
  simp only [mul_one] at this
  rw [this (by push_cast; omega), sub_zero]

theorem geom_mul_one_add {g : SX} (hg : Low g 1) : geom g * (1 + g) = 1 := by
  -- left inverse = right inverse via `geom` of the left side
  have h1 := one_add_mul_geom hg
  -- `geom g` has a right inverse too: write `geom g = 1 + g'` with `g' = geom g - 1`
  set g' := geom g - 1
  have hg' : Low g' 1 := by
    intro i hi
    rw [cf_sub]
    by_cases hi0 : i = 0
    · subst hi0
      rw [cf_geom hg (N := 0) (by norm_num), Finset.sum_range_one, pow_zero, cf_one_zero, sub_self]
    · rw [low_geom g i (by omega), cf_one_ne hi0, sub_zero]
  have h2 : geom g * geom g' = 1 := by
    have e : geom g = 1 + g' := by simp only [g']; abel
    rw [e]; exact one_add_mul_geom hg'
  calc geom g * (1 + g) = geom g * (1 + g) * (geom g * geom g') := by rw [h2, mul_one]
    _ = geom g * ((1 + g) * geom g) * geom g' := by noncomm_ring
    _ = 1 := by rw [h1, mul_one, h2]

/-! ## `𝒮_x` is a skew field -/

theorem mono_zero_one : mono 0 1 = 1 := by
  ext k; rw [cf_mono, cf_one]

theorem τ_inv (k : ℤ) (c : Kt) : τ k (τ (-k) c) = c := by
  rw [← τ_add, add_neg_cancel, τ_zero]

/-- The inverse of the lowest term `x^{-k} c`. -/
def monoInv (k : ℤ) (c : Kt) : SX := mono (-k) (τ (-k) c)⁻¹

theorem mono_mul_monoInv {k : ℤ} {c : Kt} (hc : c ≠ 0) : mono k c * monoInv k c = 1 := by
  have : τ (-k) c ≠ 0 := by
    intro h; exact hc (by rw [← τ_inv k c, h, map_zero])
  rw [monoInv, mono_mul_mono, add_neg_cancel, mul_inv_cancel₀ this, mono_zero_one]

theorem monoInv_mul_mono {k : ℤ} {c : Kt} (hc : c ≠ 0) : monoInv k c * mono k c = 1 := by
  rw [monoInv, mono_mul_mono, neg_add_cancel, map_inv₀, τ_inv, inv_mul_cancel₀ hc,
    mono_zero_one]

theorem cf_ord_ne {f : SX} (hf : f ≠ 0) : cf f (ord f) ≠ 0 :=
  fun h => hf (HahnSeries.coeff_order_eq_zero.1 h)

/-- `x^{k} c⁻¹ f - 1` has shifts `≥ 1` (`k = ord f`, `c` the lowest coefficient). -/
theorem low_normalised {f : SX} (hf : f ≠ 0) :
    Low (monoInv (ord f) (cf f (ord f)) * f - 1) 1 := by
  intro i hi
  rw [cf_sub, monoInv, cf_mono_mul]
  by_cases hi0 : i = 0
  · subst hi0
    rw [cf_one_zero, show (0 : ℤ) - -ord f = ord f by ring, map_inv₀, τ_inv,
      inv_mul_cancel₀ (cf_ord_ne hf), sub_self]
  · rw [cf_one_ne hi0, cf_lt_ord (f := f) (k := i - -ord f) (by omega), mul_zero, sub_zero]

open Classical in
/-- The inverse in `𝒮_x`. -/
def invS (f : SX) : SX :=
  if f = 0 then 0 else
    geom (monoInv (ord f) (cf f (ord f)) * f - 1) * monoInv (ord f) (cf f (ord f))

theorem mul_invS {f : SX} (hf : f ≠ 0) : f * invS f = 1 := by
  set M := mono (ord f) (cf f (ord f))
  set N := monoInv (ord f) (cf f (ord f))
  have hMN : M * N = 1 := mono_mul_monoInv (cf_ord_ne hf)
  have hf' : f = M * (1 + (N * f - 1)) := by
    rw [add_sub_cancel, ← mul_assoc, hMN, one_mul]
  rw [invS, if_neg hf]
  show f * (geom (N * f - 1) * N) = 1
  rw [show f * (geom (N * f - 1) * N) = M * (1 + (N * f - 1)) * (geom (N * f - 1) * N) by
    rw [← hf'], show M * (1 + (N * f - 1)) * (geom (N * f - 1) * N) =
      M * ((1 + (N * f - 1)) * geom (N * f - 1)) * N by noncomm_ring,
    one_add_mul_geom (low_normalised hf), mul_one, hMN]

instance : Nontrivial SX := ⟨⟨0, 1, fun h => by
  have := congrArg (fun f => cf f 0) h
  simp only [cf_zero, cf_one_zero] at this
  exact zero_ne_one this⟩⟩

instance : DivisionRing SX where
  inv := invS
  mul_inv_cancel f hf := mul_invS hf
  inv_zero := by show invS 0 = 0; rw [invS, if_pos rfl]
  nnqsmul := _
  qsmul := _

end DC1.H1Skew
