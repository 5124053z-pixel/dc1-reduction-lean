import DC1.Reduction.LemmaGCore

/-!
# Lemmas `lem:propor` and `lem:G` in `𝒞` (Lemma `C:lem:G`), and the single-root consequence

`lemmaG_exists` is the existence of `G` (`lemmaG_rat` in `LemmaGCore.lean`, then the pole argument
`rat_sol_poly`);
`single_root` is the polynomial consequence used in Proposition `prop:singleroot` and
Theorem `C:thm:reduction`; `propor` is Lemma `lem:propor`.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial

theorem X_sub_mul_derivative (r : ℂ) (k : ℕ) (q : ℂ[X]) :
    (X - C r) * derivative ((X - C r) ^ k * q) =
      (X - C r) ^ k * (C (k : ℂ) * q + (X - C r) * derivative q) := by
  rw [derivative_mul, derivative_X_sub_C_pow]
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]; push_cast; ring

/-- The pole argument: a rational solution of `n p G' - p' G = n p` (`p ∈ ℂ[t]`) is a polynomial. -/
theorem rat_sol_poly {p : ℂ[X]} (hp : p ≠ 0) {n : ℕ} (hn : 1 ≤ n) {G : Kt}
    (h : (n : Kt) * algebraMap ℂ[X] Kt p * dKt G - dKt (algebraMap ℂ[X] Kt p) * G =
      (n : Kt) * algebraMap ℂ[X] Kt p) : ∃ G₁ : ℂ[X], G = algebraMap ℂ[X] Kt G₁ := by
  set u := IsFractionRing.num ℂ[X] G
  set w := (IsFractionRing.den ℂ[X] G : ℂ[X])
  have hf : algebraMap ℂ[X] Kt u / algebraMap ℂ[X] Kt w = G := IsFractionRing.mk'_num_den' ℂ[X] G
  have hrel : IsRelPrime u w := IsFractionRing.num_den_reduced ℂ[X] G
  have hw0 : w ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den ℂ[X] G).2
  have inj := IsFractionRing.injective ℂ[X] Kt
  have hwK : algebraMap ℂ[X] Kt w ≠ 0 := (map_ne_zero_iff _ inj).2 hw0
  -- the polynomial identity
  have E : C (n : ℂ) * p * (derivative u * w - u * derivative w) - derivative p * u * w =
      C (n : ℂ) * p * w ^ 2 := by
    apply inj
    rw [← hf, Derivation.leibniz_div, dKt_algMap, dKt_algMap, dKt_algMap] at h
    simp only [smul_eq_mul] at h
    simp only [map_sub, map_mul, map_pow, show algebraMap ℂ[X] Kt (C (n : ℂ)) = (n : Kt) by simp]
    field_simp at h
    linear_combination h
  -- `w` has no root
  have hroot : ∀ r, ¬ w.IsRoot r := by
    intro r hr
    obtain ⟨w1, hw, hw1⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd w hw0 r
    obtain ⟨p1, hpp, hp1⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp r
    set k := w.rootMultiplicity r
    set m := p.rootMultiplicity r
    have hk : 1 ≤ k := (rootMultiplicity_pos hw0).2 hr
    have hu : ¬ (X - C r) ∣ u := by
      intro hd
      have hdw : (X - C r) ∣ w := dvd_iff_isRoot.2 hr
      exact not_isUnit_X_sub_C r (hrel hd hdw)
    have hw' := X_sub_mul_derivative r k w1
    have hp' := X_sub_mul_derivative r m p1
    rw [← hw] at hw'
    rw [← hpp] at hp'
    set B := (X - C r) * C (n : ℂ) * p1 * derivative u * w1 -
      C (n : ℂ) * p1 * u * (C (k : ℂ) * w1 + (X - C r) * derivative w1) -
      (C (m : ℂ) * p1 + (X - C r) * derivative p1) * u * w1 -
      (X - C r) ^ (k + 1) * C (n : ℂ) * p1 * w1 ^ 2
    have hB : (X - C r) ^ (m + k) * B = 0 := by
      have E' := E
      rw [hw, hpp] at E'
      rw [hw] at hw'
      rw [hpp] at hp'
      linear_combination (X - C r) * E' + (C (n : ℂ) * ((X - C r) ^ m * p1) * u) * hw' +
        (u * ((X - C r) ^ k * w1)) * hp'
    have hB0 : B = 0 := (mul_eq_zero.1 hB).resolve_left (pow_ne_zero _ (X_sub_C_ne_zero r))
    have ev := congrArg (eval r) hB0
    simp only [B, eval_sub, eval_mul, eval_add, eval_C, eval_X, sub_self, zero_mul, mul_zero,
      eval_pow, zero_pow (show k + 1 ≠ 0 by omega), add_zero, zero_add, eval_zero] at ev
    have hu0 : u.eval r ≠ 0 := fun e => hu (dvd_iff_isRoot.2 e)
    have hw10 : w1.eval r ≠ 0 := fun e => hw1 (dvd_iff_isRoot.2 e)
    have hp10 : p1.eval r ≠ 0 := fun e => hp1 (dvd_iff_isRoot.2 e)
    have hnk : ((n : ℂ) * k + m) ≠ 0 := by
      have : (0 : ℝ) < n * k + m := by positivity
      exact_mod_cast (show n * k + m ≠ 0 by
        have : 1 ≤ n * k := Nat.one_le_iff_ne_zero.2 (by positivity)
        omega)
    have : ((n : ℂ) * k + m) * (p1.eval r * u.eval r * w1.eval r) = 0 := by
      linear_combination -ev
    exact mul_ne_zero hnk (mul_ne_zero (mul_ne_zero hp10 hu0) hw10) this
  have hdeg : w.natDegree = 0 := by
    by_contra hd
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root w (by rw [degree_eq_natDegree hw0]; exact_mod_cast hd)
    exact hroot r hr
  rw [eq_C_of_natDegree_eq_zero hdeg] at hf hw0
  have hc : w.coeff 0 ≠ 0 := fun e => hw0 (by rw [e, C_0])
  refine ⟨C (w.coeff 0)⁻¹ * u, ?_⟩
  have hcK : algebraMap ℂ[X] Kt (C (w.coeff 0)) ≠ 0 :=
    (map_ne_zero_iff _ inj).2 (by rwa [Ne, C_eq_zero])
  rw [← hf, div_eq_iff hcK, ← map_mul, mul_comm, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1,
    one_mul]

/-- Lemma `C:lem:G` (existence part of Lemma `lem:G`): for `T, V ∈ ℂ(t)[∂]` with `[T,V] = 1`,
`ord T = n ≥ 1` and polynomial leading coefficient `A_T`, there is `G ∈ ℂ[t]` with
`G' - A_T'/(n A_T) G = 1`, i.e. `n A_T G' - A_T' G = n A_T`. -/
theorem lemmaG_exists (T V : Rt) (hTV : T * V - V * T = 1) (hn : 1 ≤ ordR T) (p : ℂ[X])
    (hp : lead T = algebraMap ℂ[X] Kt p) :
    ∃ G : ℂ[X], C (ordR T : ℂ) * p * derivative G - derivative p * G = C (ordR T : ℂ) * p := by
  have hT : T ≠ 0 := by rintro rfl; simp at hTV
  have hp0 : p ≠ 0 := by
    rintro rfl; rw [map_zero] at hp; exact lead_ne_zero hT hp
  obtain ⟨G, hG⟩ := lemmaG_rat T V hTV hn
  rw [hp] at hG
  obtain ⟨G₁, rfl⟩ := rat_sol_poly hp0 hn hG
  refine ⟨G₁, IsFractionRing.injective ℂ[X] Kt ?_⟩
  simp only [map_sub, map_mul, ← dKt_algMap]
  rw [show algebraMap ℂ[X] Kt (C (ordR T : ℂ)) = (ordR T : Kt) by simp]
  exact hG

/-- Proposition `prop:singleroot` (polynomial part): if `0 < deg A < n` and
`n A G' - A' G = n A`, then `A = c (t - r)^{deg A}`. -/
theorem single_root (n : ℕ) (p G : ℂ[X]) (hn : p.natDegree < n) (hp0 : 0 < p.natDegree)
    (hG : C (n : ℂ) * p * derivative G - derivative p * G = C (n : ℂ) * p) :
    ∃ c r : ℂ, c ≠ 0 ∧ p = C c * (X - C r) ^ p.natDegree := by
  have hp : p ≠ 0 := by rintro rfl; simp at hp0
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hG0 : G ≠ 0 := by
    rintro rfl
    simp only [derivative_zero, mul_zero, sub_zero] at hG
    exact mul_ne_zero (C_ne_zero.2 hn0) hp hG.symm
  -- every root of `p` is a root of `G`
  have hroot : ∀ r, p.IsRoot r → G.IsRoot r := by
    intro r hr
    obtain ⟨q, hpq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp r
    set m := p.rootMultiplicity r
    have hm : 0 < m := (rootMultiplicity_pos hp).2 hr
    obtain ⟨m₁, hm₁⟩ : ∃ m₁, m = m₁ + 1 := ⟨m - 1, by omega⟩
    rw [hm₁] at hpq
    have hq : q.eval r ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
    have hder : derivative p = (X - C r) ^ m₁ * (C ((m₁ : ℂ) + 1) * q + (X - C r) * derivative q) := by
      rw [hpq, derivative_mul, derivative_X_sub_C_pow]
      simp only [C_add, C_1, map_natCast]
      push_cast
      ring
    have key : (X - C r) ^ m₁ * (C (n : ℂ) * ((X - C r) * q) * derivative G -
        (C ((m₁ : ℂ) + 1) * q + (X - C r) * derivative q) * G - C (n : ℂ) * ((X - C r) * q)) = 0 := by
      rw [← sub_eq_zero] at hG
      rw [← hG, hder, hpq]; ring
    have hX : (X - C r) ^ m₁ ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero r)
    have k2 := congrArg (eval r) ((mul_eq_zero.1 key).resolve_left hX)
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_add, eval_zero] at k2
    have k3 : ((m₁ : ℂ) + 1) * q.eval r * G.eval r = 0 := by linear_combination -k2
    rcases mul_eq_zero.1 k3 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (by exact_mod_cast Nat.succ_ne_zero m₁)
      · exact absurd h hq
    · exact h
  -- `deg G ≤ 1`
  have hdeg : G.natDegree ≤ 1 := by
    by_contra hl
    push Not at hl
    set l := G.natDegree
    set α := p.natDegree
    have e := congrArg (fun f => f.coeff (α + (l - 1))) hG
    have h1 : (C (n : ℂ) * p * derivative G).coeff (α + (l - 1)) =
        n * (p.leadingCoeff * (G.leadingCoeff * ((l - 1 : ℕ) + 1 : ℂ))) := by
      rw [mul_assoc, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le le_rfl
        ((natDegree_derivative_le G).trans le_rfl), coeff_derivative]
      simp only [leadingCoeff, l, show G.natDegree - 1 + 1 = G.natDegree by omega]
    have h2 : (derivative p * G).coeff (α + (l - 1)) =
        p.leadingCoeff * ((α - 1 : ℕ) + 1 : ℂ) * G.leadingCoeff := by
      rw [show α + (l - 1) = (α - 1) + l by omega, coeff_mul_add_eq_of_natDegree_le
        ((natDegree_derivative_le p).trans le_rfl) le_rfl, coeff_derivative,
        show α - 1 + 1 = α by omega]
      rfl
    have h3 : (C (n : ℂ) * p).coeff (α + (l - 1)) = 0 := by
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    rw [coeff_sub, h1, h2, h3] at e
    have hl1 : ((l - 1 : ℕ) : ℂ) + 1 = l := by exact_mod_cast (show l - 1 + 1 = l by omega)
    have hα1 : ((α - 1 : ℕ) : ℂ) + 1 = α := by exact_mod_cast (show α - 1 + 1 = α by omega)
    rw [hl1, hα1] at e
    have hlc : p.leadingCoeff * G.leadingCoeff ≠ 0 :=
      mul_ne_zero (leadingCoeff_ne_zero.2 hp) (leadingCoeff_ne_zero.2 hG0)
    have e2 : p.leadingCoeff * G.leadingCoeff * ((n : ℂ) * l - α) = 0 := by
      linear_combination e
    have e3 : ((n * l : ℕ) : ℂ) = α := by
      push_cast; linear_combination (mul_eq_zero.1 e2).resolve_left hlc
    have e4 : n * l = α := by exact_mod_cast e3
    have : n ≤ n * l := Nat.le_mul_of_pos_right n (by omega)
    omega
  -- `G` has degree exactly one
  obtain ⟨r₀, hr₀⟩ := IsAlgClosed.exists_root p (by
    rw [degree_eq_natDegree hp]; exact_mod_cast (show p.natDegree ≠ 0 by omega))
  have hG1 : G.natDegree = 1 := by
    rcases Nat.lt_or_ge G.natDegree 1 with h | h
    · exfalso
      have hc : G = C (G.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
      have := hroot r₀ hr₀
      rw [hc, IsRoot, eval_C] at this
      exact hG0 (by rw [hc, this, C_0])
    · omega
  -- all roots of `p` are the root of `G`
  have hGlin : G = C (G.coeff 1) * X + C (G.coeff 0) := by
    conv_lhs => rw [as_sum_range' G 2 (by omega)]
    simp [Finset.sum_range_succ]
    rw [← C_mul_X_pow_eq_monomial, pow_one, add_comm]
  have hg1 : G.coeff 1 ≠ 0 := by
    have := leadingCoeff_ne_zero.2 hG0
    rwa [leadingCoeff, hG1] at this
  set ρ := -G.coeff 0 / G.coeff 1
  have huniq : ∀ r, p.IsRoot r → r = ρ := by
    intro r hr
    have := hroot r hr
    rw [hGlin, IsRoot, eval_add, eval_mul, eval_C, eval_X, eval_C] at this
    simp only [ρ]; field_simp; linear_combination this
  refine ⟨p.leadingCoeff, ρ, leadingCoeff_ne_zero.2 hp, ?_⟩
  have hcard : Multiset.card p.roots = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hrep : p.roots = Multiset.replicate p.natDegree ρ := by
    rw [← hcard]
    apply Multiset.eq_replicate_card.2
    intro b hb
    exact huniq b ((mem_roots hp).1 hb)
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
  rw [hrep, Multiset.map_replicate, Multiset.prod_replicate]

/-- Lemma `lem:propor`: `ℓ_b^{b'} = λ ℓ'_{b'}^{b}` for `[T,V] = 1`, `b + b' ≥ 2`. -/
theorem propor_rel (T V : Rt) (hTV : T * V - V * T = 1) (h2 : 2 ≤ ordR T + ordR V) :
    (ordR T : Kt) * lead T * dKt (lead V) = (ordR V : Kt) * lead V * dKt (lead T) := by
  have hT : T ≠ 0 := by rintro rfl; simp at hTV
  have hV : V ≠ 0 := by rintro rfl; simp at hTV
  have h := coeff_commutator_top T V hT hV (by omega)
  rw [hTV, show (1 : Rt) = ncR 1 from (map_one _).symm, coeffs_ncR, Polynomial.coeff_C,
    if_neg (by omega)] at h
  exact sub_eq_zero.1 h.symm

theorem propor (T V : Rt) (hTV : T * V - V * T = 1) (h2 : 2 ≤ ordR T + ordR V) :
    ∃ c : ℂ, c ≠ 0 ∧ lead T ^ ordR V = algebraMap ℂ Kt c * lead V ^ ordR T := by
  have hT : T ≠ 0 := by rintro rfl; simp at hTV
  have hV : V ≠ 0 := by rintro rfl; simp at hTV
  have rel := propor_rel T V hTV h2
  set n := ordR T
  set m := ordR V
  set a := lead T
  set b := lead V
  have ha : a ≠ 0 := lead_ne_zero hT
  have hb : b ≠ 0 := lead_ne_zero hV
  have key : b ^ n * dKt (a ^ m) = a ^ m * dKt (b ^ n) := by
    rw [Derivation.leibniz_pow, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [hm] at rel ⊢
      have hn : (n : Kt) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have : dKt b = 0 := by
        simpa [hn, ha] using rel
      simp [this]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hn] at rel ⊢
      have hm' : (m : Kt) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have : dKt a = 0 := by
        simpa [hm', hb] using rel.symm
      simp [this]
    obtain ⟨m₁, hm₁⟩ : ∃ m₁, m = m₁ + 1 := ⟨m - 1, by omega⟩
    obtain ⟨n₁, hn₁⟩ : ∃ n₁, n = n₁ + 1 := ⟨n - 1, by omega⟩
    rw [hm₁, hn₁] at rel ⊢
    simp only [Nat.add_sub_cancel, pow_succ]
    push_cast at rel ⊢
    linear_combination (a ^ m₁ * b ^ n₁) * rel.symm
  have hd : dKt (a ^ m / b ^ n) = 0 := by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, key, sub_self, mul_zero]
  obtain ⟨c, hc⟩ := dKt_eq_zero hd
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, div_eq_zero_iff] at hc
    rcases hc with h | h
    · exact pow_ne_zero _ ha h
    · exact pow_ne_zero _ hb h
  refine ⟨c, hc0, ?_⟩
  rw [← hc, div_mul_cancel₀ _ (pow_ne_zero _ hb)]

end DC1
