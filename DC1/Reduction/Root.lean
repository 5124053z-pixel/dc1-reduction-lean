import DC1.Reduction.Symbol

/-!
# Approximate `n`-th roots and commutators in `𝒟` (for Lemma `lem:G`)

* `exists_root`: if `Y ∈ 𝒟` has order `n j` and symbol `vⁿ ξ^{nj}`, then for every `K` there is
  `W` of order `j`, symbol `v ξ^j`, with `ord (Wⁿ - Y) ≤ K` (successive correction of the top
  coefficient; the unknown is multiplied by `n vⁿ⁻¹`).
* `comm_pow_symbol`: the symbol of `[S, Wᵏ]` is `k vᵏ⁻¹` times that of `[S, W]`.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial

attribute [local instance 10000] Found.ringD

theorem Le_cf_ne_zero {d : ℤ} {x : 𝒟} (h : Le d x) (hc : cf d x ≠ 0) :
    x ≠ 0 ∧ ordD x = d ∧ leadD x = cf d x := by
  have hx : x ≠ 0 := by rintro rfl; exact hc (cf_zero d)
  rcases h with h | h
  · exact absurd h hx
  rcases lt_or_eq_of_le h with h | h
  · exact absurd (cf_of_lt h) hc
  · exact ⟨hx, h, by rw [← h, cf_self hx]⟩

theorem Le_pow {j : ℤ} {X : 𝒟} (hX : Le j X) (k : ℕ) :
    Le (k * j) (X ^ k) ∧ cf (k * j) (X ^ k) = cf j X ^ k := by
  induction k with
  | zero =>
    have : (1 : 𝒟) ≠ 0 := one_ne_zero
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    refine ⟨Or.inr (by rw [ordD_one]), ?_⟩
    rw [← ordD_one, cf_self this, map_one]
  | succ k ih =>
    obtain ⟨h1, c1⟩ := Le_mul ih.1 hX
    rw [show ((k + 1 : ℕ) : ℤ) * j = k * j + j by push_cast; ring, pow_succ, pow_succ]
    exact ⟨h1, by rw [c1, ih.2]⟩

/-- `(X+δ)ᵏ - Xᵏ` to first order in `δ`. -/
theorem Le_pow_add {j e : ℤ} {X δ : 𝒟} (hX : Le j X) (hδ : Le e δ) (he : e < j) (k : ℕ)
    (hk : 1 ≤ k) :
    Le ((k - 1) * j + e) ((X + δ) ^ k - X ^ k) ∧
      cf ((k - 1) * j + e) ((X + δ) ^ k - X ^ k) = k * cf j X ^ (k - 1) * cf e δ := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [pow_one, add_sub_cancel_left, Nat.cast_one, sub_self, zero_mul, zero_add,
      Nat.sub_self, pow_zero, mul_one, one_mul]
    exact ⟨hδ, trivial⟩
  | succ k hk ih =>
    have hXδ : Le j (X + δ) ∧ cf j (X + δ) = cf j X := by
      obtain ⟨h1, c1⟩ := Le_add hX (hδ.mono he.le)
      exact ⟨h1, by rw [c1, cf_le_lt (hδ.mono (by omega)), add_zero]⟩
    obtain ⟨h1, c1⟩ := Le_mul ih.1 hXδ.1
    obtain ⟨h2, c2⟩ := Le_mul (Le_pow hX k).1 hδ
    have e1 : ((k : ℤ) - 1) * j + e + j = ((k + 1 : ℕ) - 1 : ℤ) * j + e := by push_cast; ring
    have e2 : (k : ℤ) * j + e = ((k + 1 : ℕ) - 1 : ℤ) * j + e := by push_cast; ring
    rw [e1] at h1 c1
    rw [e2] at h2 c2
    have hid : (X + δ) ^ (k + 1) - X ^ (k + 1) =
        ((X + δ) ^ k - X ^ k) * (X + δ) + X ^ k * δ := by
      rw [pow_succ, pow_succ]; noncomm_ring
    obtain ⟨h3, c3⟩ := Le_add h1 h2
    rw [← hid] at h3 c3
    refine ⟨h3, ?_⟩
    rw [c3, c1, c2, ih.2, hXδ.2, (Le_pow hX k).2]
    obtain ⟨k₁, rfl⟩ : ∃ k₁, k = k₁ + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

/-- `c ∂^k`. -/
def mono (c : Kt) (k : ℤ) : 𝒟 := ιR (ncR c) * ιR dR ^ k

theorem coeffs_dR' : coeffs dR = Polynomial.monomial 1 1 := by
  have : normalForm oreD (Polynomial.monomial 1 (1 : Kt)) = dR := by
    rw [normalForm_monomial, map_one, one_mul, pow_one]; rfl
  rw [← this, coeffs_normalForm]

theorem dR_ne_zero : dR ≠ 0 := by
  intro h
  have := coeffs_dR'
  rw [h, coeffs_zero'] at this
  exact one_ne_zero ((Polynomial.monomial_eq_zero_iff _ _).1 this.symm)

theorem ordR_dR : ordR dR = 1 := by
  rw [ordR, coeffs_dR', Polynomial.natDegree_monomial, if_neg one_ne_zero]

theorem lead_dR : lead dR = 1 := by
  rw [lead, coeffs_dR', Polynomial.leadingCoeff_monomial]

theorem Le_mono (c : Kt) (k : ℤ) : Le k (mono c k) ∧ cf k (mono c k) = c := by
  by_cases hc : c = 0
  · subst hc
    simp only [mono, map_zero, zero_mul]
    exact ⟨Or.inl rfl, cf_zero k⟩
  have h0 : ncR c ≠ 0 := fun e => hc (ncR_injective (by rw [e, map_zero]))
  have h1 : ιR (ncR c) ≠ 0 := ιR_ne_zero h0
  have h2 : ιR dR ≠ 0 := ιR_ne_zero dR_ne_zero
  have hne : mono c k ≠ 0 := mul_ne_zero h1 (zpow_ne_zero k h2)
  have ho : ordD (mono c k) = k := by
    rw [mono, ordD_mul h1 (zpow_ne_zero k h2), ordD_zpow h2, ordD_ιR h0,
      ordD_ιR dR_ne_zero, ordR_ncR, ordR_dR]
    simp
  refine ⟨Or.inr ho.le, ?_⟩
  nth_rewrite 1 [← ho]
  rw [cf_self hne, mono, map_mul, map_zpow₀, leadD_ιR, leadD_ιR, lead_ncR hc, lead_dR,
    one_zpow, mul_one]

/-- Approximate `n`-th roots. -/
theorem exists_root {n : ℕ} (hn : 1 ≤ n) {Y : 𝒟} {j : ℤ} {v : Kt} (hv : v ≠ 0)
    (hY : Le (n * j) Y) (hcY : cf (n * j) Y = v ^ n) (K : ℤ) :
    ∃ W : 𝒟, W ≠ 0 ∧ ordD W = j ∧ leadD W = v ∧ Le K (W ^ n - Y) := by
  have hn' : (n : Kt) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have step : ∀ s : ℕ, ∃ W : 𝒟, W ≠ 0 ∧ ordD W = j ∧ leadD W = v ∧
      Le (n * j - 1 - s) (W ^ n - Y) := by
    intro s
    induction s with
    | zero =>
      obtain ⟨hW, cW⟩ := Le_mono v j
      obtain ⟨hW0, oW, lW⟩ := Le_cf_ne_zero hW (by rw [cW]; exact hv)
      refine ⟨mono v j, hW0, oW, by rw [lW, cW], ?_⟩
      obtain ⟨hP, cP⟩ := Le_pow hW n
      obtain ⟨hE, cE⟩ := Le_sub hP hY
      have := hE.pred (by rw [cE, cP, cW, hcY, sub_self])
      simpa using this
    | succ s ih =>
      obtain ⟨W, hW0, oW, lW, hE⟩ := ih
      set d := (n : ℤ) * j - 1 - s
      set e₀ := cf d (W ^ n - Y)
      set δ := mono (-e₀ / (n * v ^ (n - 1))) (d - (n - 1) * j)
      have hWj : Le j W ∧ cf j W = v := ⟨oW ▸ Le_self W, by rw [← oW, cf_self hW0, lW]⟩
      obtain ⟨hδ, cδ⟩ := Le_mono (-e₀ / (n * v ^ (n - 1))) (d - (n - 1) * j)
      have he : d - (n - 1) * j < j := by
        have : (n : ℤ) * j - 1 - s - (n - 1) * j = j - 1 - s := by ring
        simp only [d]; omega
      obtain ⟨hD, cD⟩ := Le_pow_add hWj.1 hδ he n hn
      have hlev : ((n : ℤ) - 1) * j + (d - (n - 1) * j) = d := by ring
      rw [hlev] at hD cD
      obtain ⟨hF, cF⟩ := Le_add hE hD
      have hid : W ^ n - Y + ((W + δ) ^ n - W ^ n) = (W + δ) ^ n - Y := by abel
      rw [hid] at hF cF
      have hc0 : cf d ((W + δ) ^ n - Y) = 0 := by
        rw [cF, cD, hWj.2, cδ]
        have : v ^ (n - 1) ≠ 0 := pow_ne_zero _ hv
        field_simp
        ring
      obtain ⟨hS, cS⟩ := Le_add hWj.1 (hδ.mono he.le)
      have cS' : cf j (W + δ) = v := by
        rw [cS, hWj.2, cf_le_lt (hδ.mono (by omega)), add_zero]
      obtain ⟨hS0, oS, lS⟩ := Le_cf_ne_zero hS (by rw [cS']; exact hv)
      refine ⟨W + δ, hS0, oS, by rw [lS, cS'], ?_⟩
      have := hF.pred hc0
      have e3 : d - 1 = (n : ℤ) * j - 1 - ((s + 1 : ℕ) : ℤ) := by simp only [d]; push_cast; ring
      rwa [e3] at this
  obtain ⟨W, h1, h2, h3, h4⟩ := step ((n * j - 1 - K).toNat)
  exact ⟨W, h1, h2, h3, h4.mono (by omega)⟩

/-- The symbol of `[S, Wᵏ]`. -/
theorem comm_pow_symbol {S W : 𝒟} (hW : W ≠ 0) (hc : S * W - W * S ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    Le (ordD (S * W - W * S) + (k - 1) * ordD W) (S * W ^ k - W ^ k * S) ∧
      cf (ordD (S * W - W * S) + (k - 1) * ordD W) (S * W ^ k - W ^ k * S) =
        k * leadD W ^ (k - 1) * leadD (S * W - W * S) := by
  set r := ordD (S * W - W * S)
  set j := ordD W
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [pow_one, Nat.cast_one, sub_self, zero_mul, add_zero, Nat.sub_self, pow_zero,
      mul_one, one_mul]
    exact ⟨Le_self _, cf_self hc⟩
  | succ k hk ih =>
    obtain ⟨h1, c1⟩ := Le_mul ih.1 (Le_self W)
    obtain ⟨h2, c2⟩ := Le_mul (Le_pow (Le_self W) k).1 (Le_self (S * W - W * S))
    have e1 : r + ((k : ℤ) - 1) * j + j = r + ((k + 1 : ℕ) - 1 : ℤ) * j := by push_cast; ring
    have e2 : (k : ℤ) * j + r = r + ((k + 1 : ℕ) - 1 : ℤ) * j := by push_cast; ring
    rw [e1] at h1 c1
    rw [e2] at h2 c2
    have hid : S * W ^ (k + 1) - W ^ (k + 1) * S =
        (S * W ^ k - W ^ k * S) * W + W ^ k * (S * W - W * S) := by
      rw [pow_succ]; noncomm_ring
    obtain ⟨h3, c3⟩ := Le_add h1 h2
    rw [← hid] at h3 c3
    refine ⟨h3, ?_⟩
    rw [c3, c1, c2, ih.2, (Le_pow (Le_self W) k).2, cf_self hW, cf_self hc]
    obtain ⟨k₁, rfl⟩ : ∃ k₁, k = k₁ + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

/-- Constants commute with `ℂ(t)[∂]`. -/
theorem ncR_const_comm (c : ℂ) (L : Rt) :
    ncR (algebraMap ℂ Kt c) * L = L * ncR (algebraMap ℂ Kt c) := by
  set k := ncR (algebraMap ℂ Kt c)
  have hd : ∀ m : ℕ, dR ^ m * k = k * dR ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_assoc, show dR * k = k * dR by
        rw [dR, normalVariable_mul_coefficient, Found.oreD_algebraMap, map_zero, add_zero],
        ← mul_assoc, ih, mul_assoc]
  induction L using Found.Rt_induction with
  | hadd L M hL hM => rw [mul_add, add_mul, hL, hM]
  | hmono m b =>
    rw [mul_assoc, hd, ← mul_assoc, ← mul_assoc, show k * normalCoefficient oreD b =
      normalCoefficient oreD b * k from by rw [← map_mul, ← map_mul, mul_comm]]

end DC1
