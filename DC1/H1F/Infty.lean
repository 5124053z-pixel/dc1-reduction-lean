import DC1.H1B.Descent

/-!
# N8 `z_infty'`: `z(∞) ∈ ℂ*` and `z - z(∞)` has order `e` at `∞`

With `u = Ψ z` and `g = Ψ G` (order `-(e+1)`), `z' = ℓ z / G` reads `Dinf u · g = ℓ u`,
`Dinf = -y² d/dy`. If `ord u = n ≠ 0` then `ord Dinf u = n + 1`, forcing `e = 0`; so `n = 0`.
For `w = u - u(0)` (order `N ≥ 1`), `Dinf u = Dinf w` has order `N + 1 = e + 1`.
-/

noncomputable section

namespace DC1.H1F

open DC1 DC1.HalfInt DC1.H1Band DC1.H1B DC1.H1Poly Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

theorem ord_mul {x y : LS} (hx : x ≠ 0) (hy : y ≠ 0) : (x * y).order = x.order + y.order :=
  HahnSeries.order_mul_of_ne_zero (mul_ne_zero (by simpa using hx) (by simpa using hy))

theorem ord_Dinf {F : LS} (hF : F ≠ 0) (hn : F.order ≠ 0) :
    Dinf F ≠ 0 ∧ (Dinf F).order = F.order + 1 := by
  have hc : (Dinf F).coeff (F.order + 1) ≠ 0 := by
    rw [Dinf_coeff, show F.order + 1 - 1 = F.order by ring, neg_ne_zero]
    exact mul_ne_zero (by exact_mod_cast hn) (coeff_order_ne hF)
  have h0 : Dinf F ≠ 0 := fun h => hc (by rw [h]; rfl)
  refine ⟨h0, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ?_⟩
  rw [← mem_ballLS_iff h0]
  intro k hk
  rw [Dinf_coeff, HahnSeries.coeff_eq_zero_of_lt_order (by omega : k - 1 < F.order), mul_zero,
    neg_zero]

theorem Dinf_sub_C (u : LS) (c : ℂ) : Dinf (u - HahnSeries.C c) = Dinf u := by
  ext k
  rw [Dinf_coeff, Dinf_coeff, HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs with h
  · rw [h]; simp
  · rw [sub_zero]

theorem Dinf_C (c : ℂ) : Dinf (HahnSeries.C c) = 0 := by
  have := Dinf_sub_C (HahnSeries.C c) c
  rw [sub_self] at this
  rw [← this]; ext k; rw [Dinf_coeff]; simp

theorem ord_φinf {p : ℂ[X]} (hp : p ≠ 0) : φinf p ≠ 0 ∧ (φinf p).order = -(p.natDegree : ℤ) := by
  have hc : (φinf p).coeff (-(p.natDegree : ℤ)) ≠ 0 := by
    rw [φinf_coeff]; exact leadingCoeff_ne_zero.mpr hp
  have h0 : φinf p ≠ 0 := fun h => hc (by rw [h]; rfl)
  refine ⟨h0, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ?_⟩
  rw [← mem_ballLS_iff h0]
  intro k hk
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
  rw [φinf_coeff]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem z_infty' {σ G : ℂ[X]} {a e : ℕ} (ha : a ≠ 0) (hσdeg : σ.natDegree = a * (e + 1))
    (hG : LemGEq σ G a) (h2 : 2 ≤ nRoots σ) :
    IsU0 (Ψ (zfun G σ a)) ∧
      (Ψ (zfun G σ a) - HahnSeries.C ((Ψ (zfun G σ a)).coeff 0)).order = (e : ℤ) := by
  have ha' : 0 < a := Nat.pos_of_ne_zero ha
  have hpos : 0 < σ.natDegree := by rw [hσdeg]; positivity
  have hσ : σ ≠ 0 := by rintro rfl; simp at hpos
  have hG0 := G_ne_zero ha hσ hG
  have hroots := nRoots_le_of_lemG ha hpos hG
  have hdeg : G.natDegree = e + 1 := by
    rcases natDegree_of_lemG ha hpos hG with h | h
    · unfold nRoots at h2; omega
    · rw [hσdeg] at h
      exact Nat.eq_of_mul_eq_mul_left ha' h
  have he : 1 ≤ e := by unfold nRoots at h2; omega
  set u := Ψ (zfun G σ a) with hu
  have hu0 : u ≠ 0 := (_root_.map_ne_zero _).mpr (zfun_ne_zero ha' hσ hG)
  obtain ⟨hg0, hgo⟩ := ord_φinf hG0
  rw [hdeg] at hgo
  have hℓ : (ell σ a : ℂ) ≠ 0 := by exact_mod_cast (ell_pos (σ := σ) ha').ne'
  have hιG : ι G ≠ 0 := Found.algebraMap_ne_zero hG0
  -- `Dinf u · g = ℓ u`
  have hrel : Dinf u * φinf G = HahnSeries.C (ell σ a : ℂ) * u := by
    have h1 : Ψ (dKt (zfun G σ a)) * Ψ (ι G) = Ψ ((ell σ a : ℕ) : Kt) * u := by
      rw [← map_mul, ← map_mul, dKt_zfun ha' hσ hG, div_mul_cancel₀ _ hιG, mul_comm]
    rw [show dKt (zfun G σ a) = oreD (zfun G σ a) from rfl, Ψ_oreD, Ψ_poly, map_natCast] at h1
    rw [h1, map_natCast]
  have hCℓ : HahnSeries.C (ell σ a : ℂ) ≠ (0 : LS) := by
    intro h; apply hℓ
    have := congrArg (fun x : LS => x.coeff 0) h
    simp only [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at this
    exact_mod_cast this
  have hrhs : (HahnSeries.C (ell σ a : ℂ) * u).order = u.order := by
    rw [ord_mul hCℓ hu0, HahnSeries.order_C, zero_add]
  -- the order of `u`
  have hn : u.order = 0 := by
    by_contra hn
    obtain ⟨hD0, hDo⟩ := ord_Dinf hu0 hn
    have := congrArg HahnSeries.order hrel
    rw [ord_mul hD0 hg0, hDo, hgo, hrhs] at this
    push_cast at this
    omega
  have hU : IsU0 u := isU0_iff.mpr ⟨hu0, hn⟩
  refine ⟨hU, ?_⟩
  set w := u - HahnSeries.C (u.coeff 0) with hw
  have hDw : Dinf u = Dinf w := by rw [hw, Dinf_sub_C]
  have hw0 : w ≠ 0 := by
    intro h0
    have hD : Dinf u = 0 := by rw [hDw, h0]; ext k; rw [Dinf_coeff]; simp
    rw [hD, zero_mul] at hrel
    exact mul_ne_zero hCℓ hu0 hrel.symm
  have hwc : w.coeff 0 = 0 := by
    rw [hw, HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
  have hwB : w ∈ ballLS 0 := by
    rw [hw]
    exact Submodule.sub_mem _ hU.1 (by rw [HahnSeries.C_apply]; exact single_mem_ballLS le_rfl _)
  have hwo0 : 0 ≤ w.order := (mem_ballLS_iff hw0).mp hwB
  have hwn : w.order ≠ 0 := by
    intro h; have := coeff_order_ne hw0; rw [h] at this; exact this hwc
  obtain ⟨hD0, hDo⟩ := ord_Dinf hw0 hwn
  have := congrArg HahnSeries.order hrel
  rw [hDw, ord_mul hD0 hg0, hDo, hgo, hrhs, hn] at this
  push_cast at this
  omega

end DC1.H1F
