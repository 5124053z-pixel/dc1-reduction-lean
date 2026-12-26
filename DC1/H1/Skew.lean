import DC1.H1.Rot

/-!
# The skew field of shift series at `x = ∞`: `𝒮_x = ℂ(θ)((x⁻¹))`

An element is `Σ_{k ≥ k₀} x^{-k} c_k(θ)`, `c_k ∈ ℂ(θ)` (`θ = x ∂_x`), stored as a Hahn series
`k ↦ c_k`. Since `θ x^{-j} = x^{-j} (θ - j)`, the product is
`(f g)_m = Σ_{i + j = m} c_i(θ - j) d_j(θ)` — `τ j : c(θ) ↦ c(θ - j)`.

* `SX` with `Ring` structure (`mul_assoc` etc. proved coefficientwise).
* `X⁻¹`-shift `xinv`, `θ`, and `∂_x = x⁻¹ θ` (`dX`).
-/

noncomputable section

namespace DC1.H1Skew

open Polynomial

/-! ## The shift `τ n : c(θ) ↦ c(θ - n)` -/

/-- `τ n : c(θ) ↦ c(θ - n)`. -/
def τ (n : ℤ) : Kt ≃ₐ[ℂ] Kt := affK 1 (-(n : ℂ)) one_ne_zero

theorem τ_X (n : ℤ) :
    τ n (algebraMap ℂ[X] Kt X) = algebraMap ℂ[X] Kt X - algebraMap ℂ Kt (n : ℂ) := by
  rw [τ, affK_algebraMap, X_comp]
  simp only [map_add, map_mul, map_one, one_mul, C_neg, map_neg]
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt (n : ℂ), Polynomial.algebraMap_eq]
  ring

theorem τ_add (a b : ℤ) (f : Kt) : τ (a + b) f = τ a (τ b f) := by
  have : ((τ (a + b) : Kt ≃ₐ[ℂ] Kt) : Kt →ₐ[ℂ] Kt) =
      ((τ a : Kt →ₐ[ℂ] Kt).comp (τ b : Kt →ₐ[ℂ] Kt)) := by
    apply Kt_algHom_ext
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_algHom]
    rw [τ_X, τ_X, map_sub, τ_X, AlgEquiv.commutes]
    push_cast; ring
  exact congrArg (fun φ : Kt →ₐ[ℂ] Kt => φ f) this

theorem τ_zero (f : Kt) : τ 0 f = f := by
  have : ((τ 0 : Kt ≃ₐ[ℂ] Kt) : Kt →ₐ[ℂ] Kt) = AlgHom.id ℂ Kt := by
    apply Kt_algHom_ext
    simp only [AlgEquiv.coe_algHom, AlgHom.id_apply]
    rw [τ_X]; simp
  exact congrArg (fun φ : Kt →ₐ[ℂ] Kt => φ f) this

/-! ## The additive group -/

/-- `𝒮_x`: shift series `Σ x^{-k} c_k(θ)`. -/
def SX : Type := HahnSeries ℤ Kt

instance : AddCommGroup SX := inferInstanceAs (AddCommGroup (HahnSeries ℤ Kt))
instance : Module ℂ SX := inferInstanceAs (Module ℂ (HahnSeries ℤ Kt))

/-- The coefficient `c_k`. -/
def cf (f : SX) (k : ℤ) : Kt := HahnSeries.coeff (show HahnSeries ℤ Kt from f) k

/-- The lowest shift (`0` for `f = 0`). -/
def ord (f : SX) : ℤ := HahnSeries.order (show HahnSeries ℤ Kt from f)

theorem cf_lt_ord {f : SX} {k : ℤ} (h : k < ord f) : cf f k = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order h

@[ext] theorem ext {f g : SX} (h : ∀ k, cf f k = cf g k) : f = g :=
  HahnSeries.ext (funext h)

@[simp] theorem cf_add (f g : SX) (k : ℤ) : cf (f + g) k = cf f k + cf g k := rfl
@[simp] theorem cf_sub (f g : SX) (k : ℤ) : cf (f - g) k = cf f k - cf g k := rfl
@[simp] theorem cf_neg (f : SX) (k : ℤ) : cf (-f) k = -cf f k := rfl
@[simp] theorem cf_zero (k : ℤ) : cf (0 : SX) k = 0 := rfl

/-- Build an element from coefficients with support bounded below. -/
def mk (g : ℤ → Kt) (hg : BddBelow (Function.support g)) : SX := HahnSeries.ofSuppBddBelow g hg

@[simp] theorem cf_mk (g : ℤ → Kt) (hg) (k : ℤ) : cf (mk g hg) k = g k := rfl

/-! ## The product -/

theorem sum_eq_of_support {ι : Type*} (F : ι → Kt) (W W' : Finset ι)
    (h : ∀ j, F j ≠ 0 → j ∈ W ∧ j ∈ W') : ∑ j ∈ W, F j = ∑ j ∈ W', F j := by
  classical
  rw [← Finset.sum_filter_ne_zero, ← Finset.sum_filter_ne_zero (s := W')]
  congr 1
  ext j
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨_, hj⟩; exact ⟨(h j hj).2, hj⟩
  · rintro ⟨_, hj⟩; exact ⟨(h j hj).1, hj⟩

/-- The term `c_{m-j}(θ - j) d_j(θ)` of `(f g)_m`. -/
def term (f g : SX) (m j : ℤ) : Kt := τ j (cf f (m - j)) * cf g j

theorem term_ne {f g : SX} {s t m j : ℤ} (hf : ∀ i < s, cf f i = 0) (hg : ∀ i < t, cf g i = 0)
    (h : term f g m j ≠ 0) : t ≤ j ∧ j + s ≤ m := by
  unfold term at h
  constructor
  · by_contra h'; exact h (by rw [hg j (by omega), mul_zero])
  · by_contra h'; exact h (by rw [hf (m - j) (by omega), map_zero, zero_mul])

/-- `(f g)_m`. -/
def mulCoeff (f g : SX) (m : ℤ) : Kt := ∑ j ∈ Finset.Ico (ord g) (m - ord f + 1), term f g m j

theorem mulCoeff_window {f g : SX} {s t m : ℤ} (hf : ∀ i < s, cf f i = 0)
    (hg : ∀ i < t, cf g i = 0) (W : Finset ℤ) (hW : ∀ j, t ≤ j → j + s ≤ m → j ∈ W) :
    mulCoeff f g m = ∑ j ∈ W, term f g m j := by
  refine sum_eq_of_support _ _ _ fun j hj => ⟨?_, ?_⟩
  · have := term_ne (fun i hi => cf_lt_ord hi) (fun i hi => cf_lt_ord hi) hj
    rw [Finset.mem_Ico]; omega
  · have := term_ne hf hg hj
    exact hW j this.1 this.2

theorem mulCoeff_lt {f g : SX} {s t m : ℤ} (hf : ∀ i < s, cf f i = 0)
    (hg : ∀ i < t, cf g i = 0) (hm : m < s + t) : mulCoeff f g m = 0 := by
  rw [mulCoeff_window hf hg ∅ (fun j h1 h2 => by omega), Finset.sum_empty]

instance : Mul SX :=
  ⟨fun f g => mk (mulCoeff f g) ⟨ord f + ord g, fun m hm => by
    by_contra h
    exact hm (mulCoeff_lt (fun i hi => cf_lt_ord hi) (fun i hi => cf_lt_ord hi) (by
      simp only [Set.mem_setOf_eq, not_le] at h; omega))⟩⟩

theorem cf_mul_window {f g : SX} {s t m : ℤ} (hf : ∀ i < s, cf f i = 0)
    (hg : ∀ i < t, cf g i = 0) (W : Finset ℤ) (hW : ∀ j, t ≤ j → j + s ≤ m → j ∈ W) :
    cf (f * g) m = ∑ j ∈ W, term f g m j :=
  mulCoeff_window hf hg W hW

theorem cf_mul_lt {f g : SX} {s t m : ℤ} (hf : ∀ i < s, cf f i = 0)
    (hg : ∀ i < t, cf g i = 0) (hm : m < s + t) : cf (f * g) m = 0 :=
  mulCoeff_lt hf hg hm

instance : One SX := ⟨(1 : HahnSeries ℤ Kt)⟩

theorem cf_one (k : ℤ) : cf (1 : SX) k = if k = 0 then 1 else 0 := by
  show HahnSeries.coeff (1 : HahnSeries ℤ Kt) k = _
  simp [HahnSeries.coeff_one]

/-- A window `[-B, B)` containing all indices relevant for `f, g, h` at `m`. -/
def bigW (a b c m : ℤ) : Finset ℤ :=
  Finset.Ico (-(|a| + |b| + |c| + |m| + 1)) (|a| + |b| + |c| + |m| + 1)

theorem mem_bigW {a b c m j : ℤ} : j ∈ bigW a b c m ↔
    -(|a| + |b| + |c| + |m| + 1) ≤ j ∧ j < |a| + |b| + |c| + |m| + 1 := Finset.mem_Ico

theorem sum_shift (G : ℤ → Kt) (L U k : ℤ) :
    ∑ n ∈ Finset.Ico L U, G n = ∑ j ∈ Finset.Ico (L - k) (U - k), G (j + k) := by
  rw [show Finset.Ico L U = (Finset.Ico (L - k) (U - k)).map (addRightEmbedding k) by
    rw [Finset.map_add_right_Ico]; simp, Finset.sum_map]
  rfl

theorem mul_assoc' (f g h : SX) : f * g * h = f * (g * h) := by
  ext m
  set a := ord f
  set b := ord g
  set c := ord h
  have hf : ∀ i < a, cf f i = 0 := fun i hi => cf_lt_ord hi
  have hg : ∀ i < b, cf g i = 0 := fun i hi => cf_lt_ord hi
  have hh : ∀ i < c, cf h i = 0 := fun i hi => cf_lt_ord hi
  have hfg : ∀ i < a + b, cf (f * g) i = 0 := fun i hi => cf_mul_lt hf hg hi
  have hgh : ∀ i < b + c, cf (g * h) i = 0 := fun i hi => cf_mul_lt hg hh hi
  set W := bigW a b c m
  have ha := abs_nonneg a; have hb := abs_nonneg b; have hc := abs_nonneg c
  have hm := abs_nonneg m
  have la := le_abs_self a; have lb := le_abs_self b; have lc := le_abs_self c
  have lm := le_abs_self m
  have na := neg_abs_le a; have nb := neg_abs_le b; have nc := neg_abs_le c
  have nm := neg_abs_le m
  -- the common double sum
  let G : ℤ → ℤ → Kt := fun j k => τ (j + k) (cf f (m - k - j)) * τ k (cf g j) * cf h k
  -- left side
  have hL : cf (f * g * h) m = ∑ k ∈ W, ∑ j ∈ W, G j k := by
    rw [cf_mul_window hfg hh W (fun j h1 h2 => by rw [mem_bigW]; omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : cf h k = 0
    · simp only [term, G, hk, mul_zero, Finset.sum_const_zero]
    · have hck : c ≤ k := by by_contra h'; exact hk (hh k (by omega))
      rw [term, cf_mul_window hf hg W (fun j h1 h2 => by rw [mem_bigW]; omega), map_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [term, G, map_mul, ← τ_add, show m - k - j = m - k - j from rfl]
      rw [add_comm k j]
  -- right side
  have hR : cf (f * (g * h)) m = ∑ k ∈ W, ∑ j ∈ W, G j k := by
    rw [cf_mul_window hf hgh W (fun j h1 h2 => by rw [mem_bigW]; omega)]
    have step : ∀ n ∈ W, term f (g * h) m n = ∑ k ∈ W, (τ n (cf f (m - n)) *
        (τ k (cf g (n - k)) * cf h k)) := by
      intro n _
      by_cases hn : τ n (cf f (m - n)) = 0
      · simp only [term, hn, zero_mul, Finset.sum_const_zero]
      · have hna : n + a ≤ m := by
          by_contra h'; exact hn (by rw [hf (m - n) (by omega), map_zero])
        rw [term, cf_mul_window hg hh W (fun j h1 h2 => by rw [mem_bigW]; omega), Finset.mul_sum]
        rfl
    rw [Finset.sum_congr rfl step, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hkW => ?_
    by_cases hk : cf h k = 0
    · simp only [G, hk, mul_zero, Finset.sum_const_zero]
    · have hck : c ≤ k := by by_contra h'; exact hk (hh k (by omega))
      have hkW' := mem_bigW.1 hkW
      -- reindex `n = j + k`
      unfold W bigW
      rw [sum_shift _ _ _ k]
      refine Eq.trans (sum_eq_of_support _ _ (bigW a b c m) fun j hj => ⟨?_, ?_⟩) ?_
      · have h1 : cf g j ≠ 0 := by
          intro h0; apply hj; rw [show j + k - k = j by ring, h0, map_zero, zero_mul, mul_zero]
        have h2 : cf f (m - (j + k)) ≠ 0 := by
          intro h0; apply hj; rw [h0, map_zero, zero_mul]
        have : b ≤ j := by by_contra h'; exact h1 (hg j (by omega))
        have : a ≤ m - (j + k) := by by_contra h'; exact h2 (hf _ (by omega))
        rw [Finset.mem_Ico]; omega
      · have h1 : cf g j ≠ 0 := by
          intro h0; apply hj; rw [show j + k - k = j by ring, h0, map_zero, zero_mul, mul_zero]
        have h2 : cf f (m - (j + k)) ≠ 0 := by
          intro h0; apply hj; rw [h0, map_zero, zero_mul]
        have : b ≤ j := by by_contra h'; exact h1 (hg j (by omega))
        have : a ≤ m - (j + k) := by by_contra h'; exact h2 (hf _ (by omega))
        rw [mem_bigW]; omega
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [G]
      rw [show j + k - k = j by ring, show m - (j + k) = m - k - j by ring]
      ring
  rw [hL, hR]


theorem cf_one_ne {k : ℤ} (hk : k ≠ 0) : cf (1 : SX) k = 0 := by rw [cf_one, if_neg hk]

theorem cf_one_zero : cf (1 : SX) 0 = 1 := by rw [cf_one, if_pos rfl]

theorem one_mul' (f : SX) : 1 * f = f := by
  ext m
  show mulCoeff 1 f m = cf f m
  unfold mulCoeff
  rw [sum_eq_of_support _ _ {m} fun j hj => ⟨?_, ?_⟩]
  · rw [Finset.sum_singleton, term, sub_self, cf_one_zero, map_one, one_mul]
  · have := term_ne (fun i hi => cf_lt_ord hi) (fun i hi => cf_lt_ord hi) hj
    rw [Finset.mem_Ico]; omega
  · rw [Finset.mem_singleton]
    by_contra h
    exact hj (by rw [term, cf_one_ne (by omega), map_zero, zero_mul])

theorem mul_one' (f : SX) : f * 1 = f := by
  ext m
  show mulCoeff f 1 m = cf f m
  unfold mulCoeff
  rw [sum_eq_of_support _ _ {0} fun j hj => ⟨?_, ?_⟩]
  · rw [Finset.sum_singleton, term, sub_zero, cf_one_zero, mul_one, τ_zero]
  · have := term_ne (fun i hi => cf_lt_ord hi) (fun i hi => cf_lt_ord hi) hj
    rw [Finset.mem_Ico]; omega
  · rw [Finset.mem_singleton]
    by_contra h
    exact hj (by rw [term, cf_one_ne h, mul_zero])

theorem left_distrib' (f g h : SX) : f * (g + h) = f * g + f * h := by
  ext m
  set t := min (ord g) (ord h)
  have hf : ∀ i < ord f, cf f i = 0 := fun i hi => cf_lt_ord hi
  have hg : ∀ i < t, cf g i = 0 := fun i hi => cf_lt_ord (by omega)
  have hh : ∀ i < t, cf h i = 0 := fun i hi => cf_lt_ord (by omega)
  have hgh : ∀ i < t, cf (g + h) i = 0 := fun i hi => by rw [cf_add, hg i hi, hh i hi, add_zero]
  set W := Finset.Ico t (m - ord f + 1)
  have hW : ∀ j, t ≤ j → j + ord f ≤ m → j ∈ W := fun j h1 h2 => by
    rw [Finset.mem_Ico]; omega
  rw [cf_add, cf_mul_window hf hgh W hW, cf_mul_window hf hg W hW, cf_mul_window hf hh W hW,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [term, cf_add, mul_add]

theorem right_distrib' (f g h : SX) : (f + g) * h = f * h + g * h := by
  ext m
  set s := min (ord f) (ord g)
  have hf : ∀ i < s, cf f i = 0 := fun i hi => cf_lt_ord (by omega)
  have hg : ∀ i < s, cf g i = 0 := fun i hi => cf_lt_ord (by omega)
  have hh : ∀ i < ord h, cf h i = 0 := fun i hi => cf_lt_ord hi
  have hfg : ∀ i < s, cf (f + g) i = 0 := fun i hi => by rw [cf_add, hf i hi, hg i hi, add_zero]
  set W := Finset.Ico (ord h) (m - s + 1)
  have hW : ∀ j, ord h ≤ j → j + s ≤ m → j ∈ W := fun j h1 h2 => by
    rw [Finset.mem_Ico]; omega
  rw [cf_add, cf_mul_window hfg hh W hW, cf_mul_window hf hh W hW, cf_mul_window hg hh W hW,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [term, cf_add, map_add, add_mul]

theorem zero_mul' (f : SX) : 0 * f = 0 := by
  ext m
  show mulCoeff 0 f m = 0
  unfold mulCoeff
  exact Finset.sum_eq_zero fun j _ => by simp [term]

theorem mul_zero' (f : SX) : f * 0 = 0 := by
  ext m
  show mulCoeff f 0 m = 0
  unfold mulCoeff
  exact Finset.sum_eq_zero fun j _ => by simp [term]

instance : Ring SX where
  __ := (inferInstance : AddCommGroup SX)
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  left_distrib := left_distrib'
  right_distrib := right_distrib'
  zero_mul := zero_mul'
  mul_zero := mul_zero'

/-! ## Generators -/

/-- `x^{-k} c(θ)`. -/
def mono (k : ℤ) (c : Kt) : SX := HahnSeries.single k c

theorem cf_mono (k : ℤ) (c : Kt) (n : ℤ) : cf (mono k c) n = if n = k then c else 0 := by
  show HahnSeries.coeff (HahnSeries.single k c) n = _
  simp [HahnSeries.coeff_single]

/-- `θ = x ∂_x`. -/
def θX : SX := mono 0 (algebraMap ℂ[X] Kt X)

/-- `x`. -/
def xX : SX := mono (-1) 1

/-- `∂_x = x⁻¹ θ`. -/
def dX : SX := mono 1 (algebraMap ℂ[X] Kt X)

theorem mono_mul_mono (i j : ℤ) (c d : Kt) : mono i c * mono j d = mono (i + j) (τ j c * d) := by
  ext m
  show mulCoeff _ _ m = _
  unfold mulCoeff
  rw [sum_eq_of_support _ _ {j} fun n hn => ⟨?_, ?_⟩]
  · rw [Finset.sum_singleton, term, cf_mono, cf_mono, cf_mono, if_pos rfl]
    by_cases h : m = i + j
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h, map_zero, zero_mul]
  · have := term_ne (fun i hi => cf_lt_ord hi) (fun i hi => cf_lt_ord hi) hn
    rw [Finset.mem_Ico]; omega
  · rw [Finset.mem_singleton]
    by_contra h
    exact hn (by rw [term, cf_mono j d n, if_neg h, mul_zero])


theorem cf_mono_mul (k : ℤ) (c : Kt) (f : SX) (m : ℤ) :
    cf (mono k c * f) m = τ (m - k) c * cf f (m - k) := by
  show mulCoeff _ _ m = _
  unfold mulCoeff
  rw [sum_eq_of_support _ _ {m - k} fun n hn => ⟨?_, ?_⟩]
  · rw [Finset.sum_singleton, term, cf_mono, if_pos (by ring)]
  · have := term_ne (fun i hi => cf_lt_ord hi) (fun i hi => cf_lt_ord hi) hn
    rw [Finset.mem_Ico]; omega
  · rw [Finset.mem_singleton]
    by_contra h
    exact hn (by rw [term, cf_mono, if_neg (by omega), map_zero, zero_mul])

theorem cf_mul_mono (k : ℤ) (c : Kt) (f : SX) (m : ℤ) :
    cf (f * mono k c) m = τ k (cf f (m - k)) * c := by
  show mulCoeff _ _ m = _
  unfold mulCoeff
  rw [sum_eq_of_support _ _ {k} fun n hn => ⟨?_, ?_⟩]
  · rw [Finset.sum_singleton, term, cf_mono, if_pos rfl]
  · have := term_ne (fun i hi => cf_lt_ord hi) (fun i hi => cf_lt_ord hi) hn
    rw [Finset.mem_Ico]; omega
  · rw [Finset.mem_singleton]
    by_contra h
    exact hn (by rw [term, cf_mono k c n, if_neg h, mul_zero])

end DC1.H1Skew
