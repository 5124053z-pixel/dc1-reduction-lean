import DC1.HalfInt.IndicialExt

/-!
# The counting argument of Lemma `C:lem:halfint` (`e = 2`)

Paper `dc1_paper_C.tex`, proof of Lemma `C:lem:halfint` (l. 2727–2737). From the §5 inputs of
`IndicialExt.lean`:

* every root of `f` lies in `ℤ ∪ (½ + ℤ)` (`(*)` with `e = 2`);
* `U_2(0) = 0` and `U_2(½) = 0` (Proposition `prop:log` and `(*)`), so there are no logarithmic
  solutions in these two classes (Lemma `lem:logU2`);
* `dim ker(P|T_0) = w`, `dim ker(P|T_{1/2}) ∈ {0, w/2}` (Lemma `lem:surj`);
* Fuchs (Lemma `lem:fuchs`(2)): `ord P = w + dim ker(P|T_{1/2})`.
-/

noncomputable section

namespace DC1.HalfInt

open DC1 Polynomial

theorem sub_range_two (I : Finset ℕ) (h : I ⊆ Finset.range 2) :
    I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = {0, 1} := by
  have hI : I ∈ (Finset.range 2).powerset := Finset.mem_powerset.2 h
  have hp : (Finset.range 2).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  rw [hp] at hI
  simpa using hI

theorem half_ne_int (n : ℤ) : (1 / 2 : ℂ) ≠ (n : ℂ) := by
  intro h
  have h2 : ((1 : ℤ) : ℂ) = ((2 * n : ℤ) : ℂ) := by
    push_cast; linear_combination 2 * h
  have : (1 : ℤ) = 2 * n := by exact_mod_cast h2
  omega

/-- `(*)` for `e = 2`, written out for the four possible class sets. -/
theorem star_two {β : ℂ} {I : Finset ℕ} (hI : I ⊆ Finset.range 2)
    (hm : ∃ m : ℤ, (I.card : ℂ) * β + (∑ i ∈ I, (i : ℂ)) - (I.card : ℂ) * (((2 : ℕ) : ℂ) - 1) / 2 =
      ((2 : ℕ) : ℂ) * m) :
    I = ∅ ∨ (I.card = 1 ∧ ∃ n : ℤ, β = 1 / 2 + n) ∨ (I = {0, 1} ∧ ∃ n : ℤ, β = n) := by
  obtain ⟨m, hm⟩ := hm
  rcases sub_range_two I hI with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · refine Or.inr (Or.inl ⟨rfl, 2 * m, ?_⟩)
    simp only [Finset.card_singleton, Finset.sum_singleton] at hm
    push_cast at hm ⊢
    linear_combination hm
  · refine Or.inr (Or.inl ⟨rfl, 2 * m - 1, ?_⟩)
    simp only [Finset.card_singleton, Finset.sum_singleton] at hm
    push_cast at hm ⊢
    linear_combination hm
  · refine Or.inr (Or.inr ⟨rfl, m, ?_⟩)
    rw [Finset.card_pair (by norm_num), Finset.sum_pair (by norm_num)] at hm
    push_cast at hm
    linear_combination hm / 2

variable {x : CElt} {Pt Qt : Rt} {w : ℕ}

/-- The roots of `f` lie in `ℤ ∪ (½ + ℤ)`. -/
theorem roots_e2 (h : At0 x Pt Qt w 2) (z : ℂ) (hz : (indic Pt w).eval z = 0) :
    (∃ n : ℤ, z = n) ∨ ∃ n : ℤ, z = 1 / 2 + n := by
  obtain ⟨I, hI, hne⟩ := exists_classSet_U1 h z
  have hne := hne (U1_ne_bot_of_root h z hz)
  rcases star_two hI.1 (star_U1 h z I hI) with rfl | ⟨-, hn⟩ | ⟨-, hn⟩
  · exact absurd hne Finset.not_nonempty_empty
  · exact Or.inr hn
  · exact Or.inl hn

/-- `U_2(0) = 0`. -/
theorem U2_zero_eq_bot (h : At0 x Pt Qt w 2) : U2 0 Pt = ⊥ := by
  by_contra hU
  obtain ⟨I, hI, hne⟩ := exists_classSet_U2 h 0
  have hlt : I.card < 2 := card_classSet_U2_lt_full h 0 hU I (classSet_U1_zero h) hI
  rcases star_two hI.1 (star_U2 h 0 I hI) with rfl | ⟨-, n, hn⟩ | ⟨rfl, -⟩
  · exact absurd (hne hU) Finset.not_nonempty_empty
  · exact half_ne_int (-n) (by push_cast; linear_combination -hn)
  · simp at hlt

/-- If `U_1(½) ≠ 0`, its class set has one element. -/
theorem card_classSet_U1_half (h : At0 x Pt Qt w 2) (I : Finset ℕ)
    (hI : IsClassSet (U1 (1 / 2) Pt) 2 I) (hne : I.Nonempty) : I.card = 1 := by
  rcases star_two hI.1 (star_U1 h (1 / 2) I hI) with rfl | ⟨hc, -⟩ | ⟨-, n, hn⟩
  · exact absurd hne Finset.not_nonempty_empty
  · exact hc
  · exact absurd hn (half_ne_int n)

/-- `U_2(½) = 0`. -/
theorem U2_half_eq_bot (h : At0 x Pt Qt w 2) : U2 (1 / 2) Pt = ⊥ := by
  by_contra hU
  have hU1 : U1 (1 / 2) Pt ≠ ⊥ := fun h1 => hU (le_bot_iff.1 (h1 ▸ U2_le_U1 (1 / 2) Pt))
  obtain ⟨I₁, hI₁, hne₁⟩ := exists_classSet_U1 h (1 / 2)
  exact hU (U2_half_eq_bot_of_card h I₁ hI₁ (card_classSet_U1_half h I₁ hI₁ (hne₁ hU1)))

/-- No logarithmic solutions in a class with `U_2 = 0` (Lemma `lem:logU2`). -/
theorem noLog_of_U2 {β : ℂ} {P : Rt} (hU : U2 β P = ⊥) :
    ∀ g ∈ kerM β P, ∀ j, j ≠ 0 → g j = 0 := by
  intro g hg j hj
  by_contra hgj
  exact logU2 β P g hg j hj hgj hU

/-- **The count** (proof of Lemma `C:lem:halfint`): `ord P = w + d` with `d = 0` or `2d = w`. -/
theorem count_e2 (h : At0 x Pt Qt w 2) (hreg : RegSingFull Pt (w : ℤ)) :
    ∃ d : ℕ, ordR Pt = w + d ∧ (d = 0 ∨ 2 * d = w) := by
  -- the class `ℤ`
  have h0 : Module.finrank ℂ (kerM 0 Pt) = w := by
    rw [finrank_kerM_eq 0 Pt (noLog_of_U2 (U2_zero_eq_bot h))]
    have := finrank_kerT h 0 _ (classSet_U1_zero h)
    rw [Finset.card_range] at this
    omega
  -- the class `½ + ℤ`
  have hhalf : Module.finrank ℂ (kerM (1 / 2) Pt) = 0 ∨
      2 * Module.finrank ℂ (kerM (1 / 2) Pt) = w := by
    rw [finrank_kerM_eq _ Pt (noLog_of_U2 (U2_half_eq_bot h))]
    by_cases hU1 : U1 (1 / 2) Pt = ⊥
    · left
      have hk : kerT (1 / 2) Pt = ⊥ := le_bot_iff.1 (hU1 ▸ kerT_le_U1 (1 / 2) Pt)
      rw [hk, finrank_bot]
    · right
      obtain ⟨I, hI, hne⟩ := exists_classSet_U1 h (1 / 2)
      have := finrank_kerT h _ I hI
      rw [card_classSet_U1_half h I hI (hne hU1)] at this
      omega
  -- Fuchs
  have h12 : (0 : ℂ) ≠ 1 / 2 := by norm_num
  have hF := fuchs_full Pt (w : ℤ) hreg {0, 1 / 2}
    (by
      intro β hβ β' hβ' n hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hβ hβ'
      rcases hβ with rfl | rfl <;> rcases hβ' with rfl | rfl
      · rfl
      · exact absurd (show (1 / 2 : ℂ) = ((-n : ℤ) : ℂ) by push_cast; linear_combination -hn)
          (half_ne_int _)
      · exact absurd (show (1 / 2 : ℂ) = (n : ℂ) by linear_combination hn) (half_ne_int n)
      · rfl)
    (by
      intro z hz
      rcases roots_e2 h z hz with ⟨n, hn⟩ | ⟨n, hn⟩
      · exact ⟨0, by simp, n, by simp [hn]⟩
      · exact ⟨1 / 2, by simp, n, hn⟩)
  rw [Finset.sum_pair h12, h0] at hF
  exact ⟨_, hF.symm, hhalf⟩

end DC1.HalfInt
