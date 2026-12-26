import Mathlib

/-!
# Elementary steps of Corollary `C:cor:H1`

* `b_eq_of_H1` : `H = ea/(b-a) = 1` gives `b = a(e+1)`.
* Counting from Lemma G (`C:lem:G`, `roots:lem:R`): if `a σ G' - σ' G = a σ` with `deg σ = b ≥ 1`, then
  every root of `σ` is a root of `G`, `deg G ≤ 1` or `a · deg G = b`, and the number of distinct roots of
  `σ` is at most `deg G` (proof of `C:cor:H1`, lines 4085–4089, and of `C:thm:reduction`).
-/

namespace DC1.H1Poly

open Polynomial

/-- `H = 1` means `b = a (e+1)` (proof of `C:cor:H1`: `w = ea`, `b = a + w`). -/
theorem b_eq_of_H1 {a b e : ℕ} (hab : a < b) (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) :
    b = a * (e + 1) := by
  have hlt : (a : ℚ) < b := by exact_mod_cast hab
  have hne : ((b : ℚ) - a) ≠ 0 := by linarith
  rw [div_eq_one_iff_eq hne] at hH
  have : (b : ℚ) = a * (e + 1) := by linarith
  exact_mod_cast this

variable {σ G : ℂ[X]} {a : ℕ}

/-- The equation of Lemma G: `a σ G' - σ' G = a σ` (i.e. `G' - σ'/(aσ) G = 1`). -/
def LemGEq (σ G : ℂ[X]) (a : ℕ) : Prop :=
  C (a : ℂ) * σ * derivative G - derivative σ * G = C (a : ℂ) * σ

theorem G_ne_zero (ha : a ≠ 0) (hσ : σ ≠ 0) (hG : LemGEq σ G a) : G ≠ 0 := by
  rintro rfl
  unfold LemGEq at hG
  simp only [derivative_zero, mul_zero, sub_zero] at hG
  have : C (a : ℂ) * σ ≠ 0 := mul_ne_zero (by simpa using ha) hσ
  exact this hG.symm

/-- Every root of `σ` is a root of `G` (Lemma `roots:lem:R`). -/
theorem root_of_lemG (ha : a ≠ 0) (hσ : 0 < σ.natDegree) (hG : LemGEq σ G a) {c : ℂ}
    (hc : σ.IsRoot c) : G.IsRoot c := by
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
  have hG0 := G_ne_zero ha hσ0 hG
  have hd : derivative σ ≠ 0 := by
    intro h
    have := derivative_eq_zero.1 h
    omega
  -- `σ' G = a σ (G' - 1)`
  have h2 : derivative σ * G = C (a : ℂ) * σ * (derivative G - 1) := by
    unfold LemGEq at hG; rw [mul_sub, mul_one]; linear_combination -hG
  have hl : derivative σ * G ≠ 0 := mul_ne_zero hd hG0
  have hr : C (a : ℂ) * σ * (derivative G - 1) ≠ 0 := h2 ▸ hl
  have hM : 0 < rootMultiplicity c σ := (rootMultiplicity_pos hσ0).2 hc
  by_contra hGc
  have e1 : rootMultiplicity c (derivative σ * G) = rootMultiplicity c σ - 1 := by
    rw [rootMultiplicity_mul hl, derivative_rootMultiplicity_of_root hc,
      rootMultiplicity_eq_zero hGc, add_zero]
  have e2 : rootMultiplicity c σ ≤ rootMultiplicity c (C (a : ℂ) * σ * (derivative G - 1)) := by
    rw [rootMultiplicity_mul hr, rootMultiplicity_mul (left_ne_zero_of_mul hr), rootMultiplicity_C]
    omega
  rw [← h2, e1] at e2
  omega

/-- `deg G ≤ 1`, or `a · deg G = b` (Lemma `roots:lem:R`: `deg G > 1 ⇒ deg G = b/a`). -/
theorem natDegree_of_lemG (ha : a ≠ 0) (hb : 1 ≤ σ.natDegree) (hG : LemGEq σ G a) :
    G.natDegree ≤ 1 ∨ a * G.natDegree = σ.natDegree := by
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hb
  have hG0 := G_ne_zero ha hσ0 hG
  by_contra hcon
  push Not at hcon
  obtain ⟨hg, hne⟩ := hcon
  set b := σ.natDegree with hbdef
  set g := G.natDegree with hgdef
  unfold LemGEq at hG
  have hcoef := congrArg (fun p => p.coeff (b + (g - 1))) hG
  have k1 : (C (a : ℂ) * σ * derivative G).coeff (b + (g - 1)) =
      a * (σ.coeff b * (G.coeff g * g)) := by
    rw [mul_assoc, coeff_C_mul,
      coeff_mul_add_eq_of_natDegree_le le_rfl ((natDegree_derivative_le G).trans (le_of_eq rfl)),
      coeff_derivative]
    have : g - 1 + 1 = g := by omega
    rw [this]
    congr 3
    have h' : ((G.natDegree - 1 : ℕ) : ℂ) = (g : ℂ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ G.natDegree by omega), Nat.cast_one]
    rw [h']; ring
  have k2 : (derivative σ * G).coeff (b + (g - 1)) = (σ.coeff b * b) * G.coeff g := by
    have : b + (g - 1) = (b - 1) + g := by omega
    rw [this, coeff_mul_add_eq_of_natDegree_le (natDegree_derivative_le σ) le_rfl,
      coeff_derivative]
    have : b - 1 + 1 = b := by omega
    rw [this]
    congr 2
    have h' : ((σ.natDegree - 1 : ℕ) : ℂ) = (b : ℂ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ σ.natDegree by omega), Nat.cast_one]
    rw [h']; ring
  have k3 : (C (a : ℂ) * σ).coeff (b + (g - 1)) = 0 := by
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [coeff_sub, k1, k2, k3] at hcoef
  have hσb : σ.coeff b ≠ 0 := by rw [hbdef]; exact leadingCoeff_ne_zero.2 hσ0
  have hGg : G.coeff g ≠ 0 := by rw [hgdef]; exact leadingCoeff_ne_zero.2 hG0
  have hag : ((a : ℂ) * g - b) ≠ 0 := by
    intro h
    apply hne
    have : ((a * g : ℕ) : ℂ) = (b : ℂ) := by push_cast; linear_combination h
    exact_mod_cast this
  have : σ.coeff b * G.coeff g * ((a : ℂ) * g - b) = 0 := by linear_combination hcoef
  exact mul_ne_zero (mul_ne_zero hσb hGg) hag this

/-- The number of distinct roots of `σ` is at most `deg G`. -/
theorem nRoots_le_of_lemG (ha : a ≠ 0) (hσ : 0 < σ.natDegree) (hG : LemGEq σ G a) :
    σ.roots.toFinset.card ≤ G.natDegree := by
  classical
  apply card_le_degree_of_subset_roots
  intro c hc
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
  have hG0 := G_ne_zero ha hσ0 hG
  rw [Finset.mem_val, Multiset.mem_toFinset, mem_roots hσ0] at hc
  exact (mem_roots hG0).2 (root_of_lemG ha hσ hG hc)

/-- `σ` of positive degree has at least one root (`ℂ` is algebraically closed). -/
theorem one_le_nRoots (hσ : 0 < σ.natDegree) : 1 ≤ σ.roots.toFinset.card := by
  classical
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root σ (by
    rw [degree_eq_natDegree hσ0]; exact_mod_cast hσ.ne')
  apply Finset.card_pos.2
  exact ⟨c, by rw [Multiset.mem_toFinset, mem_roots hσ0]; exact hc⟩

/-- The count of `C:cor:H1`: with `deg σ = a (e+1)`, `1 ≤ n ≤ e + 1`. -/
theorem nRoots_bounds {e : ℕ} (ha : a ≠ 0) (hσdeg : σ.natDegree = a * (e + 1))
    (hG : LemGEq σ G a) :
    1 ≤ σ.roots.toFinset.card ∧ σ.roots.toFinset.card ≤ e + 1 := by
  have hpos : 0 < σ.natDegree := by rw [hσdeg]; positivity
  refine ⟨one_le_nRoots hpos, ?_⟩
  have h1 := nRoots_le_of_lemG ha hpos hG
  rcases natDegree_of_lemG ha hpos hG with h | h
  · omega
  · rw [hσdeg] at h
    have : G.natDegree = e + 1 := by
      have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) h
      exact this
    omega

end DC1.H1Poly
