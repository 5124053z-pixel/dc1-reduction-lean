import DC1.H1B.ChangeVar
import DC1.H1B.Data

/-!
# The point `g₀` and the local coordinate `ξ̃` with `z = ξ̃^ℓ`

* `G_simple_root` : all roots of `G` are simple (`a σ G' - σ' G = a σ`).
* `exists_g0` : in case (A) (`2 ≤ n ≤ e`) `G` has a root `g₀` with `σ(g₀) ≠ 0`.
* `exists_eta` : `η ∈ ξ ℂ[[ξ]]`, `η'(0) ≠ 0`, `η^ℓ = lser (z(x + g₀))`.
-/

noncomputable section

namespace DC1.H1B

open DC1 DC1.HalfInt DC1.H1Band DC1.H1Poly Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

variable {σ G : ℂ[X]} {a : ℕ}

theorem G_simple_root (ha : a ≠ 0) (hσ : σ ≠ 0) (hG : LemGEq σ G a) (hG0 : G ≠ 0) (c : ℂ) :
    rootMultiplicity c G ≤ 1 := by
  by_contra hk
  push Not at hk
  set k := rootMultiplicity c G
  have hGk : (X - C c) ^ k ∣ G := pow_rootMultiplicity_dvd G c
  have hG' : (X - C c) ^ (k - 1) ∣ derivative G := pow_sub_one_dvd_derivative_of_pow_dvd hGk
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  by_cases hσc : σ.IsRoot c
  · set M := rootMultiplicity c σ
    have hσM : (X - C c) ^ M ∣ σ := pow_rootMultiplicity_dvd σ c
    have hσ' : (X - C c) ^ (M - 1) ∣ derivative σ := pow_sub_one_dvd_derivative_of_pow_dvd hσM
    have hM : 1 ≤ M := (rootMultiplicity_pos hσ).2 hσc
    have h1 : (X - C c) ^ (M + 1) ∣ C (a : ℂ) * σ * derivative G := by
      have : (X - C c) ^ (M + 1) ∣ (X - C c) ^ M * (X - C c) ^ (k - 1) := by
        rw [← pow_add]; exact pow_dvd_pow _ (by omega)
      exact this.trans (by
        rw [mul_assoc]; exact dvd_mul_of_dvd_right (mul_dvd_mul hσM hG') _)
    have h2 : (X - C c) ^ (M + 1) ∣ derivative σ * G := by
      have : (X - C c) ^ (M + 1) ∣ (X - C c) ^ (M - 1) * (X - C c) ^ k := by
        rw [← pow_add]; exact pow_dvd_pow _ (by omega)
      exact this.trans (mul_dvd_mul hσ' hGk)
    have h3 : (X - C c) ^ (M + 1) ∣ C (a : ℂ) * σ := by
      have := dvd_sub h1 h2; unfold LemGEq at hG; rwa [hG] at this
    have h4 : (X - C c) ^ (M + 1) ∣ σ :=
      (IsUnit.dvd_mul_left (isUnit_C.2 (IsUnit.mk0 _ ha'))).1 h3
    exact pow_rootMultiplicity_not_dvd hσ c h4
  · have hd : (derivative G).IsRoot c := by
      have : (X - C c) ∣ derivative G :=
        (dvd_pow_self _ (by omega : k - 1 ≠ 0)).trans hG'
      exact dvd_iff_isRoot.1 this
    have hGc : G.IsRoot c := by
      have : (X - C c) ∣ G := (dvd_pow_self _ (by omega : k ≠ 0)).trans hGk
      exact dvd_iff_isRoot.1 this
    have := congrArg (eval c) hG
    simp only [eval_sub, eval_mul, eval_C, hd.eq_zero, hGc.eq_zero, mul_zero, sub_zero] at this
    exact hσc (by
      rw [IsRoot.def]
      have h := this.symm
      exact (mul_eq_zero.1 h).resolve_left ha')

/-- At a root `g₀` of `G` with `σ(g₀) ≠ 0`: `G'(g₀) = 1`. -/
theorem G_deriv_root (ha : a ≠ 0) (hG : LemGEq σ G a) {g₀ : ℂ} (hg : G.IsRoot g₀)
    (hσg : ¬σ.IsRoot g₀) : (derivative G).eval g₀ = 1 := by
  have := congrArg (eval g₀) hG
  simp only [eval_sub, eval_mul, eval_C, hg.eq_zero, mul_zero, sub_zero] at this
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hs : σ.eval g₀ ≠ 0 := hσg
  have h : (a : ℂ) * σ.eval g₀ * ((derivative G).eval g₀ - 1) = 0 := by
    linear_combination this
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h (mul_ne_zero ha' hs)
  · exact sub_eq_zero.1 h

/-- Case (A): a root `g₀` of `G` with `σ(g₀) ≠ 0`. -/
theorem exists_g0 {e : ℕ} (ha : a ≠ 0) (hσdeg : σ.natDegree = a * (e + 1)) (hG : LemGEq σ G a)
    (h2 : 2 ≤ nRoots σ) (he : nRoots σ ≤ e) : ∃ g₀ : ℂ, G.IsRoot g₀ ∧ ¬σ.IsRoot g₀ := by
  classical
  have hpos : 0 < σ.natDegree := by rw [hσdeg]; positivity
  have hσ : σ ≠ 0 := by rintro rfl; simp at hpos
  have hG0 := G_ne_zero ha hσ hG
  have hdeg : G.natDegree = e + 1 := by
    rcases natDegree_of_lemG ha hpos hG with h | h
    · have := nRoots_le_of_lemG ha hpos hG
      unfold nRoots at h2; omega
    · rw [hσdeg] at h
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) h
  have hnd : G.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro c; rw [count_roots]; exact G_simple_root ha hσ hG hG0 c
  have hcard : G.roots.toFinset.card = e + 1 := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hlt : σ.roots.toFinset.card < G.roots.toFinset.card := by
    unfold nRoots at he; omega
  obtain ⟨g₀, hg, hgσ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Multiset.mem_toFinset, mem_roots hG0] at hg
  refine ⟨g₀, hg, fun h => hgσ ?_⟩
  rw [Multiset.mem_toFinset, mem_roots hσ]; exact h

theorem rho_eval_ne_zero {g₀ : ℂ} (hσg : ¬σ.IsRoot g₀) : (rho σ a).eval g₀ ≠ 0 := by
  classical
  rw [rho, eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun c hc => ?_
  rw [eval_pow]; refine pow_ne_zero _ ?_
  simp only [eval_sub, eval_X, eval_C]
  intro h
  rw [sub_eq_zero.1 h] at hσg
  have hσ : σ ≠ 0 := by rintro rfl; simp at hc
  rw [Multiset.mem_toFinset, mem_roots hσ] at hc
  exact hσg hc

theorem lser_ι_coeff (p : ℂ[X]) (m : ℤ) :
    (lser (ι p)).coeff m = if m < 0 then 0 else p.coeff m.natAbs := by
  rw [lser_algebraMap, PowerSeries.coeff_coe, Polynomial.coeff_coe]

theorem lser_ι_mem (p : ℂ[X]) : lser (ι p) ∈ ballLS 0 := fun m hm => by
  rw [lser_ι_coeff, if_pos hm]

theorem coeff_comp_zero (p : ℂ[X]) (g₀ : ℂ) : (p.comp (X + C g₀)).coeff 0 = p.eval g₀ := by
  rw [coeff_zero_eq_eval_zero, eval_comp]; simp

theorem coeff_comp_one (p : ℂ[X]) (g₀ : ℂ) :
    (p.comp (X + C g₀)).coeff 1 = (derivative p).eval g₀ := by
  have h := coeff_derivative (p.comp (X + C g₀)) 0
  rw [derivative_comp, coeff_zero_eq_eval_zero, eval_mul, eval_comp] at h
  simp at h
  rw [← h]

/-- The local coordinate: `η^ℓ = lser (z(x + g₀))`, `η ∈ ξ ℂ[[ξ]]`, `η'(0) ≠ 0`. -/
theorem exists_eta (ha : a ≠ 0) (hG : LemGEq σ G a) {g₀ : ℂ} (hg : G.IsRoot g₀)
    (hσg : ¬σ.IsRoot g₀) :
    ∃ η : LS, η ∈ ballLS 1 ∧ η.coeff 1 ≠ 0 ∧
      η ^ ell σ a = lser (transK g₀ (zfun G σ a)) := by
  set G₀ := G.comp (X + C g₀)
  set ρ₀ := (rho σ a).comp (X + C g₀)
  set U : LS := HahnSeries.single (-1) 1 * lser (ι G₀)
  have hsU : (HahnSeries.single 1 (1 : ℂ) : LS) * U = lser (ι G₀) := by
    simp only [U]; rw [← mul_assoc, HahnSeries.single_mul_single]; simp
  have hUc : ∀ m, U.coeff m = (lser (ι G₀)).coeff (m + 1) := by
    intro m; simp only [U]; rw [HahnSeries.coeff_single_mul]; simp
  have hU : IsU0 U := by
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [hUc, lser_ι_coeff]
      split_ifs with h
      · rfl
      · have : m + 1 = 0 := by omega
        rw [this]; simp only [Int.natAbs_zero, G₀]; rw [coeff_comp_zero]; exact hg
    · rw [hUc, lser_ι_coeff, if_neg (by norm_num)]
      simp only [zero_add, Int.natAbs_one, G₀]
      rw [coeff_comp_one, G_deriv_root ha hG hg hσg]; exact one_ne_zero
  have hρ : IsU0 (lser (ι ρ₀)) := by
    refine ⟨lser_ι_mem _, ?_⟩
    rw [lser_ι_coeff, if_neg (lt_irrefl 0)]
    simp only [Int.natAbs_zero, ρ₀]; rw [coeff_comp_zero]; exact rho_eval_ne_zero hσg
  have hl : 0 < ell σ a := ell_pos (Nat.pos_of_ne_zero ha)
  obtain ⟨r, hr, hrl⟩ := exists_root hρ.inv hl
  have hUr := hU.mul hr
  refine ⟨HahnSeries.single 1 1 * (U * r), ?_, ?_, ?_⟩
  · have := mul_mem_ballLS (single_mem_ballLS (le_refl (1 : ℤ)) 1) hUr.1
    rwa [add_zero] at this
  · rw [HahnSeries.coeff_single_mul]; simpa using hUr.2
  · rw [zfun, map_div₀, map_pow, transK_ι, transK_ι, map_div₀, map_pow, ← hsU, mul_pow, mul_pow,
      hrl, div_eq_mul_inv, show (rho σ a).comp (X + C g₀) = ρ₀ from rfl]
    ring

end DC1.H1B
