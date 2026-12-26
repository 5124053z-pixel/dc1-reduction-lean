import DC1.H1B.ChangeVar
import DC1.Aprime.K4
import DC1.Indicial.Shift

/-!
# K1 at a point: lattices in `ℂ((u))` from `W = {L(1) : L ∈ I}`; gauge transformations of lattices
-/

noncomputable section

namespace DC1.H1B

open DC1 DC1.HalfInt DC1.H1Band AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity
  OreLocalization Polynomial

theorem lser_act (P : Rt) (g : Kt) : lser (act P g) = actL P (lser g) := by
  induction P using Found.Rt_induction generalizing g with
  | hadd L M hL hM => rw [map_add, actL_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hL, hM]
  | hmono n c =>
    rw [map_mul, actL_mul, LinearMap.comp_apply, Module.End.mul_apply, Aprime.act_coeff, map_mul,
      actL_ncR]
    congr 1
    induction n generalizing g with
    | zero => simp [actL_one]
    | succ n ih =>
      rw [pow_succ, map_mul, actL_mul, LinearMap.comp_apply, Module.End.mul_apply, ih,
        Aprime.act_dR, lser_dKt, actL_dR]

theorem lser_smul (c : ℂ) (f : Kt) : lser (c • f) = c • lser f := by
  rw [Algebra.smul_def, map_mul, lser_algebraMap_C, ls_smul_eq]

/-- `lser` as a `ℂ`-linear map. -/
def lserL : Kt →ₗ[ℂ] LS where
  toFun := lser
  map_add' := map_add lser
  map_smul' := lser_smul

/-- `actL P` lowers the order by at most `-s₀` if `P` has no shift below `s₀`. -/
theorem actL_ball {P : Rt} {s₀ : ℤ} (hP : Indicial.LowerBd P s₀) {N : ℤ} {v : LS}
    (hv : v ∈ ballLS N) : actL P v ∈ ballLS (N + s₀) := by
  rw [actL_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h1 : lser ((coeffs P).coeff j) ∈ ballLS (s₀ + j) := fun k hk => hP j k hk
  have := mul_mem_ballLS h1 (dLS_iterate_mem j hv)
  rwa [show s₀ + (j : ℤ) + (N - j) = N + s₀ by ring] at this

/-- Density: if `W` has elements of every order `≥ K`, then `ξ^{K'} ℂ[[ξ]] ⊂ lser W + ξ^N ℂ[[ξ]]`
for `K' ≥ K`. -/
theorem ball_le_map_sup {W : Submodule ℂ Kt} {K : ℤ}
    (hW : ∀ k ≥ K, ∃ g ∈ W, g ≠ 0 ∧ ord0 g = k) (N : ℤ) :
    ∀ (d : ℕ) (K' : ℤ), K ≤ K' → N - K' ≤ d → ballLS K' ≤ W.map lserL ⊔ ballLS N := by
  intro d
  induction d with
  | zero =>
    intro K' _ hK' v hv
    exact Submodule.mem_sup_right (ballLS_mono (by omega) hv)
  | succ d ih =>
    intro K' hK hK' v hv
    obtain ⟨g, hgW, hg0, hgo⟩ := hW K' hK
    have hl0 : lser g ≠ 0 := (_root_.map_ne_zero lser).2 hg0
    have hlo : (lser g).order = K' := hgo
    have hc : (lser g).coeff K' ≠ 0 := hlo ▸ coeff_order_ne hl0
    set c := v.coeff K' / (lser g).coeff K'
    have hr : v - c • lser g ∈ ballLS (K' + 1) := by
      intro m hm
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
      rcases (show m < K' ∨ m = K' by omega) with h | h
      · rw [hv m h, (mem_ballLS_iff hl0).2 hlo.ge m h, mul_zero, sub_zero]
      · subst h; simp only [c]; field_simp; ring
    have := ih (K' + 1) (by omega) (by omega) hr
    have e : v = c • lser g + (v - c • lser g) := by abel
    rw [e]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) this
    exact ⟨c • g, W.smul_mem c hgW, by simp [lserL, lser_smul]⟩

/-- **K1**: a lattice in `ℂ((u))` stable under two operators, from `W ⊂ ℂ(u)`. -/
theorem lattice_of_W (W : Submodule ℂ Kt) {B K : ℤ} (hB : ∀ g ∈ W, Aprime.Van B g)
    (hK : ∀ k ≥ K, ∃ g ∈ W, g ≠ 0 ∧ ord0 g = k) (P Q : Rt)
    (hP : ∀ g ∈ W, act P g ∈ W) (hQ : ∀ g ∈ W, act Q g ∈ W) :
    ∃ (L : Submodule ℂ LS) (M : ℕ), ballLS M ≤ L ∧ L ≤ ballLS (-(M : ℤ)) ∧
      (∀ u ∈ L, actL P u ∈ L) ∧ (∀ u ∈ L, actL Q u ∈ L) := by
  obtain ⟨s₁, hs₁⟩ := Indicial.exists_lowerBd P
  obtain ⟨s₂, hs₂⟩ := Indicial.exists_lowerBd Q
  set N : ℤ := max (max K (K - s₁)) (K - s₂)
  have hN0 : K ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN1 : K - s₁ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN2 : K - s₂ ≤ N := le_max_right _ _
  clear_value N
  set L := W.map lserL ⊔ ballLS N
  have dens : ∀ K' ≥ K, ballLS K' ≤ L := fun K' hK' =>
    ball_le_map_sup hK N (N - K').toNat K' hK' (by omega)
  have stab : ∀ (R : Rt) (s : ℤ), Indicial.LowerBd R s → K ≤ N + s →
      (∀ g ∈ W, act R g ∈ W) → ∀ u ∈ L, actL R u ∈ L := by
    intro R s hs hNs hR u hu
    obtain ⟨y, hy, r, hr, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨g, hg, rfl⟩ := hy
    rw [map_add]
    refine L.add_mem (Submodule.mem_sup_left ⟨act R g, hR g hg, ?_⟩) (dens _ hNs (actL_ball hs hr))
    exact lser_act R g
  set M : ℕ := (max (max N (-N)) (-B)).toNat
  have hM : max (max N (-N)) (-B) ≤ (M : ℤ) := Int.self_le_toNat _
  have hM1 : N ≤ (M : ℤ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hM3 : -N ≤ (M : ℤ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM2 : -B ≤ (M : ℤ) := le_trans (le_max_right _ _) hM
  clear_value M
  refine ⟨L, M, ?_, ?_, stab P s₁ hs₁ (by omega) hP, stab Q s₂ hs₂ (by omega) hQ⟩
  · exact le_trans (fun v hv => ballLS_mono (by omega) hv) le_sup_right
  · refine sup_le ?_ (fun v hv => ballLS_mono (by omega) hv)
    rintro _ ⟨g, hg, rfl⟩
    exact fun m hm => hB g hg m (by omega)

/-- Gauge: if `h' = lser(μ) h`, then `h⁻¹ L` is stable under `gaugeR μ P` when `L` is stable
under `P`. Stated for `P ↦ transR g₀ (gaugeR μ P)` vs `P ↦ transR g₀ P`. -/
theorem actL_gauge (g₀ : ℂ) (μ : Kt) {h : LS} (h0 : h ≠ 0)
    (hd : dLS h = lser (transK g₀ μ) * h) (P : Rt) (v : LS) :
    actL (transR g₀ (gaugeR μ P)) (h⁻¹ * v) = h⁻¹ * actL (transR g₀ P) v := by
  induction P using Found.Rt_induction generalizing v with
  | hadd L M hL hM => simp only [map_add, actL_add, LinearMap.add_apply, hL, hM, mul_add]
  | hmono n c =>
    have hg : gaugeR μ (ncR c) = ncR c := by rw [gaugeR]; exact oreLift_coefficient oreD _ c
    have hgd : gaugeR μ dR = dR + ncR μ := by rw [gaugeR]; exact oreLift_variable oreD _
    rw [map_mul (gaugeR μ), map_mul (transR g₀), map_mul (transR g₀), hg, actL_mul, actL_mul,
      LinearMap.comp_apply, LinearMap.comp_apply, transR_ncR, actL_ncR, actL_ncR]
    suffices H : actL (transR g₀ ((dR + ncR μ) ^ n)) (h⁻¹ * v) = h⁻¹ * actL (transR g₀ (dR ^ n)) v by
      rw [map_pow (gaugeR μ), hgd, H]; ring
    induction n generalizing v with
    | zero => simp [actL_one]
    | succ n ih =>
      rw [pow_succ, pow_succ, map_mul (transR g₀), map_mul (transR g₀), actL_mul, actL_mul, LinearMap.comp_apply,
        LinearMap.comp_apply, map_add, transR_dR, transR_ncR, actL_add, LinearMap.add_apply,
        actL_dR, actL_ncR, actL_dR, dLS_mul, dLS_inv h0, hd]
      rw [show h⁻¹ * dLS v + v * -(h⁻¹ ^ 2 * (lser (transK g₀ μ) * h)) +
          lser (transK g₀ μ) * (h⁻¹ * v) = h⁻¹ * dLS v by field_simp; ring]
      exact ih (dLS v)

end DC1.H1B
