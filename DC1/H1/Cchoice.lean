import DC1.H1.LemC

/-!
# Lemma `rot:lem:Cchoice` inside `𝒮_x`

From `C_I = 1 + (shifts ≥ 1)` with all shifts of `C_I⁻¹ E' C_I` in `eℤ`, the factorisation
`C_I = C · D_e` (`C` supported on `0` and shifts `∉ eℤ`, `D_e ∈ 1 + 𝒮_e^{>0}`) gives `C` with all
shifts of `C⁻¹ E' C` in `eℤ`.
-/

noncomputable section

namespace DC1.H1Skew

/-- All shifts of `f` lie in `eℤ`. -/
def ShiftsIn (e : ℤ) (f : SX) : Prop := ∀ k, ¬ e ∣ k → cf f k = 0

theorem ShiftsIn.add {e : ℤ} {f g : SX} (hf : ShiftsIn e f) (hg : ShiftsIn e g) :
    ShiftsIn e (f + g) := fun k hk => by rw [cf_add, hf k hk, hg k hk, add_zero]

theorem ShiftsIn.sub {e : ℤ} {f g : SX} (hf : ShiftsIn e f) (hg : ShiftsIn e g) :
    ShiftsIn e (f - g) := fun k hk => by rw [cf_sub, hf k hk, hg k hk, sub_zero]

theorem shiftsIn_one (e : ℤ) : ShiftsIn e 1 := fun k hk =>
  cf_one_ne (by rintro rfl; exact hk (dvd_zero e))

theorem ShiftsIn.mul {e : ℤ} {f g : SX} (hf : ShiftsIn e f) (hg : ShiftsIn e g) :
    ShiftsIn e (f * g) := by
  intro k hk
  rw [cf_mul_window (low_ord f) (low_ord g) (Finset.Ico (ord g) (k - ord f + 1)) (fun j h1 h2 => by
    rw [Finset.mem_Ico]; omega)]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : e ∣ j
  · rw [term, hf (k - j) (fun h => hk (by have := dvd_add h hj; simpa using this)), map_zero,
      zero_mul]
  · rw [term, hg j hj, mul_zero]

theorem ShiftsIn.pow {e : ℤ} {f : SX} (hf : ShiftsIn e f) (n : ℕ) : ShiftsIn e (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact shiftsIn_one e
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem ShiftsIn.neg {e : ℤ} {f : SX} (hf : ShiftsIn e f) : ShiftsIn e (-f) := fun k hk => by
  rw [cf_neg, hf k hk, neg_zero]

theorem ShiftsIn.sum {e : ℤ} (S : Finset ℕ) {F : ℕ → SX} (h : ∀ i ∈ S, ShiftsIn e (F i)) :
    ShiftsIn e (∑ i ∈ S, F i) := fun k hk => by
  rw [cf_sum]; exact Finset.sum_eq_zero fun i hi => h i hi k hk

theorem ShiftsIn.geom {e : ℤ} {g : SX} (hg : ShiftsIn e g) (hl : Low g 1) :
    ShiftsIn e (geom g) := fun k hk => by
  rw [cf_geom hl (N := k.toNat) (by omega)]
  exact ShiftsIn.sum _ (fun n _ => hg.neg.pow n) k hk

/-- The inverse of `D = 1 + (shifts ≥ 1)` with `D ∈ 𝒮_e` lies in `𝒮_e`. -/
theorem ShiftsIn.inv_one_add {e : ℤ} {D : SX} (hD : Low D 1) (hDe : ShiftsIn e (1 + D)) :
    ShiftsIn e (1 + D)⁻¹ := by
  have h : (1 + D)⁻¹ = DC1.H1Skew.geom D := by
    rw [inv_eq_of_mul_eq_one_right (one_add_mul_geom hD)]
  rw [h]
  have hD' : ShiftsIn e D := by
    have := hDe.sub (shiftsIn_one e); simpa using this
  exact hD'.geom hD

/-! ## The factorisation `C_I = C · D_e` -/

/-- Pairs `(c_k, d_k)`, `k ≥ 1`. -/
def cdSeq (CI : SX) (e : ℤ) : ℕ → Kt × Kt
  | 0 => (1, 1)
  | k + 1 =>
    let r := cf CI (k + 1) - ∑ j ∈ (Finset.range (k + 1)).attach,
      if (j : ℕ) = 0 then 0 else
        τ (j : ℕ) (cdSeq CI e (k + 1 - (j : ℕ))).1 * (cdSeq CI e j).2
    if e ∣ ((k + 1 : ℕ) : ℤ) then (0, r) else (r, 0)
decreasing_by
  all_goals
    have := Finset.mem_range.1 j.2
    omega

theorem cdSeq_succ (CI : SX) (e : ℤ) (k : ℕ) :
    cdSeq CI e (k + 1) =
      let r := cf CI (k + 1) - ∑ j ∈ Finset.range (k + 1),
        if j = 0 then 0 else τ (j : ℤ) (cdSeq CI e (k + 1 - j)).1 * (cdSeq CI e j).2
      if e ∣ ((k + 1 : ℕ) : ℤ) then (0, r) else (r, 0) := by
  rw [cdSeq, ← Finset.sum_attach (Finset.range (k + 1))]

/-- Build a series from a sequence on `ℕ`. -/
def ofNatSeq (u : ℕ → Kt) : SX :=
  mk (fun k => if 0 ≤ k then u k.toNat else 0) ⟨0, fun k hk => by
    by_contra h
    exact hk (show (if 0 ≤ k then u k.toNat else 0) = 0 by
      rw [if_neg (by simp only [Set.mem_setOf_eq, not_le] at h; omega)])⟩

theorem cf_ofNatSeq (u : ℕ → Kt) (k : ℤ) : cf (ofNatSeq u) k = if 0 ≤ k then u k.toNat else 0 :=
  rfl

theorem cf_ofNatSeq_nat (u : ℕ → Kt) (n : ℕ) : cf (ofNatSeq u) (n : ℤ) = u n := by
  rw [cf_ofNatSeq, if_pos (by omega), Int.toNat_natCast]

theorem cf_ofNatSeq_zero (u : ℕ → Kt) : cf (ofNatSeq u) 0 = u 0 := cf_ofNatSeq_nat u 0

theorem cdSeq_zero (CI : SX) (e : ℤ) : cdSeq CI e 0 = (1, 1) := by rw [cdSeq]

theorem low_ofNatSeq (u : ℕ → Kt) : Low (ofNatSeq u) 0 := fun k hk => by
  rw [cf_ofNatSeq, if_neg (by omega)]

/-- `C` and `D_e`. -/
def Cpart (CI : SX) (e : ℤ) : SX := ofNatSeq fun k => (cdSeq CI e k).1
def Dpart (CI : SX) (e : ℤ) : SX := ofNatSeq fun k => (cdSeq CI e k).2

theorem cf_mul_nat (f g : SX) (hf : Low f 0) (hg : Low g 0) (n : ℕ) :
    cf (f * g) (n : ℤ) = ∑ j ∈ Finset.range (n + 1), τ (j : ℤ) (cf f ((n : ℤ) - j)) * cf g j := by
  rw [cf_mul_window hf hg ((Finset.range (n + 1)).map Nat.castEmbedding) (fun j h1 h2 => by
    rw [Finset.mem_map]
    exact ⟨j.toNat, Finset.mem_range.2 (by omega), by simp; omega⟩), Finset.sum_map]
  rfl

theorem Cpart_mul_Dpart {CI : SX} (e : ℤ) (hCI : Low (CI - 1) 1) :
    Cpart CI e * Dpart CI e = CI := by
  have hCI0 : Low CI 0 := fun k hk => by
    have := hCI k (by omega); rw [cf_sub, cf_one_ne (by omega), sub_zero] at this; exact this
  ext m
  by_cases hm : m < 0
  · rw [Cpart, Dpart, cf_mul_lt (low_ofNatSeq _) (low_ofNatSeq _) (m := m) (by omega), hCI0 m hm]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n := ⟨m.toNat, by omega⟩
  rw [Cpart, Dpart, cf_mul_nat _ _ (low_ofNatSeq _) (low_ofNatSeq _)]
  rcases n with _ | n
  · simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, sub_zero, τ_zero]
    rw [cf_ofNatSeq_zero, cf_ofNatSeq_zero, cdSeq_zero, mul_one]
    have := hCI 0 (by norm_num)
    rw [cf_sub, cf_one_zero, sub_eq_zero] at this
    exact this.symm
  · rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.cast_zero, sub_zero, τ_zero, show ((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) = 0 by ring]
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl]
    simp only [cf_ofNatSeq_nat]
    have hmid : ∀ i ∈ Finset.range n,
        τ ((i + 1 : ℕ) : ℤ) (cf (ofNatSeq fun k => (cdSeq CI e k).1) (((n + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)))
          * (cdSeq CI e (i + 1)).2 =
        τ ((i + 1 : ℕ) : ℤ) (cdSeq CI e (n + 1 - (i + 1))).1 * (cdSeq CI e (i + 1)).2 := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [show ((n + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) = ((n + 1 - (i + 1) : ℕ) : ℤ) by omega,
        cf_ofNatSeq_nat]
    rw [Finset.sum_congr rfl hmid]
    have hsum : ∑ j ∈ Finset.range (n + 1),
        (if j = 0 then 0 else τ (j : ℤ) (cdSeq CI e (n + 1 - j)).1 * (cdSeq CI e j).2) =
        ∑ i ∈ Finset.range n, τ ((i + 1 : ℕ) : ℤ) (cdSeq CI e (n + 1 - (i + 1))).1 *
          (cdSeq CI e (i + 1)).2 := by
      rw [Finset.sum_range_succ']; simp
    have hc0 : (cdSeq CI e 0).1 = 1 := by rw [cdSeq_zero]
    have hd0 : (cdSeq CI e 0).2 = 1 := by rw [cdSeq_zero]
    simp only [hc0, hd0, map_one, one_mul, mul_one]
    rw [cdSeq_succ]
    simp only
    rw [hsum]
    push_cast
    split_ifs <;> simp only [] <;> ring

theorem shiftsIn_Dpart (CI : SX) (e : ℤ) : ShiftsIn e (Dpart CI e) := by
  intro k hk
  rw [Dpart, cf_ofNatSeq]
  split_ifs with h0
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, by omega⟩
    rw [Int.toNat_natCast]
    rcases n with _ | n
    · exact absurd (dvd_zero e) (by simpa using hk)
    · rw [cdSeq_succ]; simp only; rw [if_neg hk]
  · rfl

theorem Cpart_vanish (CI : SX) (e : ℤ) {k : ℤ} (hk : e ∣ k) (hk0 : k ≠ 0) : cf (Cpart CI e) k = 0 := by
  rw [Cpart, cf_ofNatSeq]
  split_ifs with h0
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, by omega⟩
    rw [Int.toNat_natCast]
    rcases n with _ | n
    · exact absurd rfl hk0
    · rw [cdSeq_succ]; simp only; rw [if_pos hk]
  · rfl

theorem low_Cpart_sub_one {CI : SX} (e : ℤ) (hCI : Low (CI - 1) 1) :
    Low (Cpart CI e - 1) 1 := by
  intro k hk
  rw [cf_sub]
  by_cases hk0 : k = 0
  · subst hk0; rw [Cpart, cf_ofNatSeq_zero, cf_one_zero, cdSeq_zero, sub_self]
  · rw [Cpart, low_ofNatSeq _ k (by omega), cf_one_ne hk0, sub_zero]

/-- **Lemma `rot:lem:Cchoice`** in `𝒮_x`. -/
theorem cchoice (E' : Subring SX) {CI : SX} (e : ℤ) (hCI : Low (CI - 1) 1)
    (h : ∀ z ∈ E', ShiftsIn e (CI⁻¹ * z * CI)) :
    Low (Cpart CI e - 1) 1 ∧ (∀ k, e ∣ k → k ≠ 0 → cf (Cpart CI e) k = 0) ∧
      ∀ z ∈ E', ShiftsIn e ((Cpart CI e)⁻¹ * z * Cpart CI e) := by
  refine ⟨low_Cpart_sub_one e hCI, fun k hk hk0 => Cpart_vanish CI e hk hk0, fun z hz => ?_⟩
  set C := Cpart CI e
  set D := Dpart CI e
  have hCD := Cpart_mul_Dpart e hCI
  have hDl : Low (D - 1) 1 := by
    intro k hk
    rw [cf_sub]
    by_cases hk0 : k = 0
    · subst hk0; rw [show D = Dpart CI e from rfl, Dpart, cf_ofNatSeq_zero, cf_one_zero,
        cdSeq_zero, sub_self]
    · rw [show D = Dpart CI e from rfl, Dpart, low_ofNatSeq _ k (by omega), cf_one_ne hk0, sub_zero]
  have hD0 : D ≠ 0 := by
    intro h0; have := hDl 0 (by norm_num)
    rw [h0, cf_sub, cf_zero, cf_one_zero, zero_sub, neg_eq_zero] at this
    exact one_ne_zero this
  have hC : C = CI * D⁻¹ := by rw [← hCD, mul_assoc, mul_inv_cancel₀ hD0, mul_one]
  have hDe : ShiftsIn e D := shiftsIn_Dpart CI e
  have hDi : ShiftsIn e D⁻¹ := by
    have := ShiftsIn.inv_one_add (e := e) hDl (by rw [add_sub_cancel]; exact hDe)
    rwa [add_sub_cancel] at this
  rw [hC, mul_inv_rev, inv_inv]
  have : D * CI⁻¹ * z * (CI * D⁻¹) = D * (CI⁻¹ * z * CI) * D⁻¹ := by noncomm_ring
  rw [this]
  exact (hDe.mul (h z hz)).mul hDi

/-- **`C_x` from its inputs** (Lemma `lem:C` + `rot:lem:Cchoice`): given a subring `E' ⊂ 𝒮_x`
containing the scalars and some `ϑ = θ + (shifts ≥ 1)`, with lowest shifts of nonzero elements in
`eℤ`, there is `C = 1 + Σ_{e ∤ k, k > 0} x^{-k} c_k` with all shifts of `C⁻¹ E' C` in `eℤ`. -/
theorem Cx_of_inputs (E' : Subring SX) (hs : ∀ c : ℂ, scal c ∈ E') {ϑ : SX} (hϑE : ϑ ∈ E')
    (hϑ : Low (ϑ - θX) 1) (e : ℤ) (he : ∀ z ∈ E', z ≠ 0 → e ∣ ord z) :
    ∃ C : SX, Low (C - 1) 1 ∧ (∀ k, e ∣ k → k ≠ 0 → cf C k = 0) ∧
      ∀ z ∈ E', ShiftsIn e (C⁻¹ * z * C) := by
  have hCI : Low ((1 + Dser (ϑ - θX)) - 1) 1 := by
    rw [add_sub_cancel_left]; exact low_Dser _
  exact ⟨_, cchoice E' e hCI (fun z hz k hk => lemC E' hs hϑE hϑ e he z hz k hk)⟩

end DC1.H1Skew
