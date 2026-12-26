import DC1.H1.SkewEmb

/-!
# Lemma `lem:C` (triangular conjugation) inside `𝒮_x`

* `cf_mul_ord`, `ord_mul`: the lowest term of a product.
* `shifts_dvd_of_theta`: a subring of `𝒮_x` containing `θ` and `ℂ`, all of whose nonzero
  elements have lowest shift in `eℤ`, has all shifts of all elements in `eℤ` (second half of
  `lem:C`, via `ad θ`).
-/

noncomputable section

namespace DC1.H1Skew

open Polynomial

theorem cf_mul_ord (f g : SX) :
    cf (f * g) (ord f + ord g) = τ (ord g) (cf f (ord f)) * cf g (ord g) := by
  rw [cf_mul_window (low_ord f) (low_ord g) {ord g} (fun j h1 h2 => by
    rw [Finset.mem_singleton]; omega), Finset.sum_singleton, term,
    show ord f + ord g - ord g = ord f by ring]

theorem τ_ne_zero {n : ℤ} {c : Kt} (hc : c ≠ 0) : τ n c ≠ 0 := by
  intro h; exact hc (by
    have := congrArg (τ (-n)) h
    rwa [← τ_add, neg_add_cancel, τ_zero, map_zero] at this)

theorem ord_of_low {f : SX} {s : ℤ} (hl : Low f s) (hs : cf f s ≠ 0) : ord f = s := by
  have hf : f ≠ 0 := by rintro rfl; exact hs (cf_zero s)
  apply le_antisymm
  · exact HahnSeries.order_le_of_coeff_ne_zero hs
  · by_contra h
    exact cf_ord_ne hf (hl _ (by omega))

theorem ord_mul {f g : SX} (hf : f ≠ 0) (hg : g ≠ 0) : ord (f * g) = ord f + ord g :=
  ord_of_low ((low_ord f).mul (low_ord g)) (by
    rw [cf_mul_ord]; exact mul_ne_zero (τ_ne_zero (cf_ord_ne hf)) (cf_ord_ne hg))

/-- `θ` as an element of `Kt`. -/
abbrev θK : Kt := algebraMap ℂ[X] Kt X

/-- `ad θ` acts on shift `i` by `-i`. -/
theorem cf_adθ (z : SX) (i : ℤ) :
    cf (θX * z - z * θX) i = algebraMap ℂ Kt (-(i : ℂ)) * cf z i := by
  rw [cf_sub, θX, cf_mono_mul, cf_mul_mono, sub_zero, τ_zero, τ_X]
  simp only [map_neg, map_intCast]
  ring

/-- Scalars in `𝒮_x`. -/
def scal (c : ℂ) : SX := mono 0 (algebraMap ℂ Kt c)

theorem cf_scal_mul (c : ℂ) (z : SX) (i : ℤ) : cf (scal c * z) i = algebraMap ℂ Kt c * cf z i := by
  rw [scal, cf_mono_mul, sub_zero, τ_algebraMap]

/-- The operator `z ↦ (ad θ + i) z`, i.e. `θz - zθ + i z`. -/
def adθ (i : ℤ) (z : SX) : SX := θX * z - z * θX + scal (i : ℂ) * z

theorem cf_adθ' (i : ℤ) (z : SX) (k : ℤ) :
    cf (adθ i z) k = algebraMap ℂ Kt ((i : ℂ) - k) * cf z k := by
  rw [adθ, cf_add, cf_adθ, cf_scal_mul, ← add_mul, ← map_add]
  ring_nf

theorem adθ_mem (S : Subring SX) (hθ : θX ∈ S) (hs : ∀ c : ℂ, scal c ∈ S) (i : ℤ) {z : SX}
    (hz : z ∈ S) : adθ i z ∈ S :=
  S.add_mem (S.sub_mem (S.mul_mem hθ hz) (S.mul_mem hz hθ)) (S.mul_mem (hs _) hz)

/-- Iterated `Π_{i ∈ l} (ad θ + i)`. -/
def adθList : List ℤ → SX → SX
  | [] => id
  | i :: l => fun z => adθ i (adθList l z)

theorem cf_adθList' (l : List ℤ) (z : SX) (k : ℤ) :
    cf (adθList l z) k = algebraMap ℂ Kt ((l.map fun i : ℤ => ((i : ℂ) - (k : ℂ))).prod) * cf z k := by
  induction l with
  | nil => simp [adθList]
  | cons i l ih =>
    rw [adθList, cf_adθ', ih, List.map_cons, List.prod_cons, map_mul, mul_assoc]

theorem adθList_mem (S : Subring SX) (hθ : θX ∈ S) (hs : ∀ c : ℂ, scal c ∈ S) (l : List ℤ)
    {z : SX} (hz : z ∈ S) : adθList l z ∈ S := by
  induction l with
  | nil => exact hz
  | cons i l ih => exact adθ_mem S hθ hs i ih

/-- **`lem:C`, second half.** -/
theorem shifts_dvd_of_theta (S : Subring SX) (hθ : θX ∈ S) (hs : ∀ c : ℂ, scal c ∈ S) (e : ℤ)
    (he : ∀ z ∈ S, z ≠ 0 → e ∣ ord z) : ∀ z ∈ S, ∀ k, ¬ e ∣ k → cf z k = 0 := by
  intro z hz
  by_contra hcon
  push_neg at hcon
  -- the smallest bad shift
  have hex : ∃ n : ℕ, ∃ k, k = ord z + n ∧ ¬ e ∣ k ∧ cf z k ≠ 0 := by
    obtain ⟨k, hk, hck⟩ := hcon
    have : ord z ≤ k := by by_contra h; exact hck (cf_lt_ord (by omega))
    exact ⟨(k - ord z).toNat, k, by omega, hk, hck⟩
  classical
  set n := Nat.find hex
  obtain ⟨j, hj, hej, hcj⟩ := Nat.find_spec hex
  set l : List ℤ := (List.range (j - ord z).toNat).map fun m : ℕ => ord z + (m : ℤ)
  set z' := adθList l z
  have hz' : z' ∈ S := adθList_mem S hθ hs l hz
  have hcf : ∀ k, cf z' k = algebraMap ℂ Kt ((l.map fun i : ℤ => ((i : ℂ) - (k : ℂ))).prod) * cf z k :=
    cf_adθList' l z
  have hlow : Low z' j := by
    intro k hk
    rw [hcf]
    by_cases hk0 : k < ord z
    · rw [cf_lt_ord hk0, mul_zero]
    · have : (l.map fun i : ℤ => ((i : ℂ) - (k : ℂ))).prod = 0 := by
        rw [List.prod_eq_zero_iff, List.mem_map]
        refine ⟨k, ?_, by ring⟩
        rw [List.mem_map]
        exact ⟨(k - ord z).toNat,
          List.mem_range.2 (show (k - ord z).toNat < (j - ord z).toNat by omega), by omega⟩
      rw [this, map_zero, zero_mul]
  have hj' : cf z' j ≠ 0 := by
    rw [hcf]
    refine mul_ne_zero ?_ hcj
    rw [_root_.map_ne_zero]
    intro h0
    rw [List.prod_eq_zero_iff, List.mem_map] at h0
    obtain ⟨i, hi, hi0⟩ := h0
    rw [List.mem_map] at hi
    obtain ⟨m, hm, rfl⟩ := hi
    rw [List.mem_range] at hm
    have : ((ord z + m : ℤ) : ℂ) = (j : ℂ) := by linear_combination hi0
    have := Int.cast_injective (α := ℂ) this
    omega
  have hord := ord_of_low hlow hj'
  have hz0 : z' ≠ 0 := by rintro h; rw [h, cf_zero] at hj'; exact hj' rfl
  exact hej (hord ▸ he z' hz' hz0)

/-! ## `lem:C`, first half: `ϑ C = C θ` -/

/-- The coefficients `c_m` of `C = 1 + Σ_{m ≥ 1} x^{-m} c_m`, solved shift by shift. -/
def dSeq (g : SX) : ℕ → Kt
  | 0 => 0
  | m + 1 => algebraMap ℂ Kt (((m + 1 : ℕ) : ℂ)⁻¹) *
      (cf g (m + 1) + ∑ j ∈ (Finset.range (m + 1)).attach,
        τ (j : ℕ) (cf g ((m + 1 : ℕ) - (j : ℕ))) * dSeq g j)
decreasing_by
  have := Finset.mem_range.1 j.2; omega

theorem dSeq_succ (g : SX) (m : ℕ) : dSeq g (m + 1) = algebraMap ℂ Kt (((m + 1 : ℕ) : ℂ)⁻¹) *
    (cf g (m + 1) + ∑ j ∈ Finset.range (m + 1), τ (j : ℤ) (cf g ((m + 1 : ℕ) - (j : ℤ))) *
      dSeq g j) := by
  rw [dSeq, ← Finset.sum_attach (Finset.range (m + 1))]

/-- `D = Σ_{m ≥ 1} x^{-m} c_m`. -/
def Dser (g : SX) : SX :=
  mk (fun k => if 0 < k then dSeq g k.toNat else 0) ⟨1, fun k hk => by
    by_contra h
    exact hk (show (if 0 < k then dSeq g k.toNat else 0) = 0 by
      rw [if_neg (by simp only [Set.mem_setOf_eq, not_le] at h; omega)])⟩

theorem cf_Dser (g : SX) (k : ℤ) : cf (Dser g) k = if 0 < k then dSeq g k.toNat else 0 := rfl

theorem cf_Dser_nat (g : SX) (m : ℕ) : cf (Dser g) (m : ℤ) = dSeq g m := by
  rw [cf_Dser]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [if_neg (by norm_num), dSeq]
  · rw [if_pos (by omega), Int.toNat_natCast]

theorem low_Dser (g : SX) : Low (Dser g) 1 := fun k hk => by rw [cf_Dser, if_neg (by omega)]

/-- **`lem:C`, first half.** If `ϑ - θ` has shifts `≥ 1`, there is `C = 1 + (shifts ≥ 1)` with
`ϑ C = C θ`. -/
theorem lemC_solve {ϑ : SX} (hϑ : Low (ϑ - θX) 1) :
    ϑ * (1 + Dser (ϑ - θX)) = (1 + Dser (ϑ - θX)) * θX := by
  set g := ϑ - θX
  set D := Dser g
  have hϑ' : ϑ = θX + g := by simp only [g]; abel
  rw [← sub_eq_zero]
  have hrw : ϑ * (1 + D) - (1 + D) * θX = (θX * D - D * θX) + g + g * D := by
    rw [hϑ']; noncomm_ring
  rw [hrw]
  ext m
  rw [cf_add, cf_add, cf_adθ, cf_zero]
  by_cases hm : m ≤ 0
  · rw [cf_Dser, if_neg (by omega), mul_zero, zero_add, hϑ m (by omega), zero_add]
    exact cf_mul_lt hϑ (low_Dser g) (by omega)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = ((n + 1 : ℕ) : ℤ) := ⟨(m - 1).toNat, by omega⟩
    rw [cf_mul_window hϑ (low_Dser g) ((Finset.range (n + 1)).map Nat.castEmbedding)
      (fun j h1 h2 => by
        rw [Finset.mem_map]
        exact ⟨j.toNat, Finset.mem_range.2 (by omega), by simp; omega⟩),
      Finset.sum_map]
    simp only [Nat.castEmbedding_apply, term]
    rw [cf_Dser_nat, dSeq_succ]
    simp only [cf_Dser_nat]
    rw [← mul_assoc, ← map_mul, show (-(((n + 1 : ℕ) : ℤ) : ℂ)) * (((n + 1 : ℕ) : ℂ))⁻¹ = -1 by
      push_cast; field_simp, map_neg, map_one]
    push_cast
    ring

/-! ## `lem:C` -/

/-- Conjugation `z ↦ C⁻¹ z C` by a unit. -/
def conjS (C : SX) (hC : C ≠ 0) : SX →+* SX where
  toFun z := C⁻¹ * z * C
  map_one' := by rw [mul_one, inv_mul_cancel₀ hC]
  map_mul' a b := by
    rw [show C⁻¹ * (a * b) * C = C⁻¹ * a * (C * C⁻¹) * b * C by
      rw [mul_inv_cancel₀ hC]; noncomm_ring]
    noncomm_ring
  map_zero' := by simp
  map_add' a b := by noncomm_ring

theorem scal_comm (c : ℂ) (z : SX) : scal c * z = z * scal c := by
  ext k
  rw [cf_scal_mul, scal, cf_mul_mono, sub_zero, τ_zero, mul_comm]

theorem conjS_scal (C : SX) (hC : C ≠ 0) (c : ℂ) : conjS C hC (scal c) = scal c := by
  show C⁻¹ * scal c * C = scal c
  rw [mul_assoc, scal_comm, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]

theorem ord_one : ord (1 : SX) = 0 := ord_of_low low_one (by rw [cf_one_zero]; exact one_ne_zero)

theorem ord_one_add {D : SX} (hD : Low D 1) : ord (1 + D) = 0 :=
  ord_of_low (low_one.add (hD.mono (by norm_num))) (by
    rw [cf_add, cf_one_zero, hD 0 (by norm_num), add_zero]; exact one_ne_zero)

theorem ord_conjS {C : SX} (hC : C ≠ 0) (hC0 : ord C = 0) {z : SX} (hz : z ≠ 0) :
    ord (conjS C hC z) = ord z := by
  show ord (C⁻¹ * z * C) = ord z
  have hCi : C⁻¹ ≠ 0 := inv_ne_zero hC
  have h1 : ord C⁻¹ = 0 := by
    have := ord_mul hCi hC
    rw [inv_mul_cancel₀ hC, ord_one, hC0] at this; omega
  rw [ord_mul (mul_ne_zero hCi hz) hC, ord_mul hCi hz, h1, hC0]; ring

/-- **Lemma `lem:C`** in `𝒮_x`: for a subring `E'` containing the scalars and `ϑ = θ + (shifts ≥ 1)`,
whose nonzero elements have lowest shift in `eℤ`, the element `C = 1 + Dser (ϑ - θ)` satisfies
`ϑ C = C θ`, and all shifts of all elements of `C⁻¹ E' C` lie in `eℤ`. -/
theorem lemC (E' : Subring SX) (hs : ∀ c : ℂ, scal c ∈ E') {ϑ : SX} (hϑE : ϑ ∈ E')
    (hϑ : Low (ϑ - θX) 1) (e : ℤ) (he : ∀ z ∈ E', z ≠ 0 → e ∣ ord z) :
    ∀ z ∈ E', ∀ k, ¬ e ∣ k →
      cf ((1 + Dser (ϑ - θX))⁻¹ * z * (1 + Dser (ϑ - θX))) k = 0 := by
  set C := 1 + Dser (ϑ - θX)
  have hC0 : ord C = 0 := ord_one_add (low_Dser _)
  have hC : C ≠ 0 := by
    intro h; have := congrArg (fun f => cf f 0) h
    simp only [C, cf_add, cf_one_zero, low_Dser _ 0 (by norm_num), add_zero, cf_zero] at this
    exact one_ne_zero this
  set S := E'.map (conjS C hC)
  have hθ : θX ∈ S := ⟨ϑ, hϑE, by
    show C⁻¹ * ϑ * C = θX
    rw [mul_assoc, lemC_solve hϑ, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]⟩
  have hsS : ∀ c : ℂ, scal c ∈ S := fun c => ⟨scal c, hs c, conjS_scal C hC c⟩
  have heS : ∀ z ∈ S, z ≠ 0 → e ∣ ord z := by
    rintro _ ⟨z, hz, rfl⟩ h0
    have hz0 : z ≠ 0 := by rintro rfl; exact h0 (map_zero _)
    rw [ord_conjS hC hC0 hz0]; exact he z hz hz0
  intro z hz k hk
  exact shifts_dvd_of_theta S hθ hsS e heS (conjS C hC z) ⟨z, hz, rfl⟩ k hk

end DC1.H1Skew
