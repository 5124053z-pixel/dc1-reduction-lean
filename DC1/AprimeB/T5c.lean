import DC1.Aprime.Power
import DC1.AprimeB.PolyId

/-!
# T5c of `DC1/Aprime/PLAN.md`: exactness of `F₀^{s*}` (Lemmas 4, 5 + Lemma 3 ⇒ Prop. 3.1)

`exact_sstar'` is `DC1.Aprime.exact_sstar` (`DC1/Aprime/T5c.lean`), same statement.

Route (PLAN "Handed to AprimeB", using `Power.lean`):
(i) `g N := ev_N G` satisfies `g 0 = 1`, `g (N+1) = jj⁻¹ (p ⋆_{0,N} g N)` (from `PD.A_eq`);
(ii) `σ(P^N) = jj^[N] (g N)` (`σ_mul`, `star_jj_iter_right`);
(iii) `Z := jj (q ⋆_{0,s+1} G' - G' ⋆_{s+1,0} q) + (s+1) G = 0` over `Kt[s]`, `G' = G(s+1)`:
  at `s = N` it is `jj^{-N}` of `σ(Q P^{N+1} - P^{N+1} Q + (N+1) P^N) = 0`, and a polynomial
  vanishing at all `N ∈ ℕ` is zero (Lemma 5);
(iv) at `s = s*` the `τ⁰` coefficient of `Z` is `F₀ · c + (s*+1) = 0`, where `c` is a
  `τ^{Wq}`-coefficient of a commutator, `∇`-exact by Lemma 3 (`Model.Ctx.lemma3`).
-/

set_option maxHeartbeats 800000

noncomputable section

namespace DC1.AprimeB

open Polynomial HahnSeries DC1.Aprime DC1.Aprime.Model AlgebraicAnalysis

local notation "ι" => algebraMap ℂ[X] Kt

instance : CharZero Kt :=
  charZero_of_injective_algebraMap (algebraMap ℂ Kt).injective

theorem ev_shift (c : ℂ) (r : Kt[X]) : ev c (shiftHom r) = ev (c + 1) r := by
  rw [ev_apply, ev_apply, shiftHom_apply, eval_comp, eval_add, eval_X, eval_one, map_add, map_one]

theorem mapS_ev_shift (c : ℂ) (x : LaurentSeries Kt[X]) :
    mapS (ev c) (mapS shiftHom x) = mapS (ev (c + 1)) x := by
  ext K; rw [mapS_coeff, mapS_coeff, mapS_coeff, ev_shift]

/-- `P^{N+1} Q - Q P^{N+1} = (N+1) P^N`. -/
theorem pow_comm {P Q : Rt} (hPQ : P * Q - Q * P = 1) (N : ℕ) :
    P ^ (N + 1) * Q - Q * P ^ (N + 1) = (N + 1) • P ^ N := by
  induction N with
  | zero => simp [hPQ]
  | succ N ih =>
    calc P ^ (N + 1 + 1) * Q - Q * P ^ (N + 1 + 1)
        = P * (P ^ (N + 1) * Q - Q * P ^ (N + 1)) + (P * Q - Q * P) * P ^ (N + 1) := by
          rw [pow_succ' P (N + 1)]; noncomm_ring
      _ = (N + 1 + 1) • P ^ (N + 1) := by
          rw [ih, hPQ, mul_smul_comm, ← pow_succ', one_mul]; exact (succ_nsmul _ _).symm

theorem single_zero_natCast_mul (n : ℕ) (x : LaurentSeries Kt) :
    single (0 : ℤ) (n : Kt) * x = n • x := by
  rw [nsmul_eq_mul, ← map_natCast (HahnSeries.C (Γ := ℤ) (R := Kt)) n, HahnSeries.C_apply]

theorem exact_sstar' {q : ℕ} (hq : 0 < q) {Kq Wq : ℤ} (he : (q : ℤ) < Kq) (hW : Kq - q < Wq)
    {F₀ : ℂ[X]} (hF : F₀ ≠ 0) {Pt Qt : Rt} (hPQ : Pt * Qt - Qt * Pt = 1)
    (hp1 : VB (-Wq) (σ hq Kq Pt))
    (hp2 : VB (-Wq + 1) (σ hq Kq Pt - single (-Wq) (ι F₀))) :
    ∃ g : Kt, dKt g + algebraMap ℂ Kt ((((q : ℝ) - Kq) / Wq : ℝ) : ℂ) *
      (dKt (ι F₀) / ι F₀) * g = 1 := by
  set F : Kt := ι F₀ with hFdef
  have hF0 : F ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] Kt)).2 hF
  set φ : Kt := dKt F / F with hφ
  set D : PD := ⟨q, hq, Kq, he, Wq, F, σ hq Kq Pt⟩ with hD
  set CK := ctxK q Kq Wq φ hq he with hCK
  set CP := ctxP q Kq Wq φ hq he with hCP
  have hFd : CK.d F = CK.φ * F := by
    show dKt F = dKt F / F * F
    rw [div_mul_cancel₀ _ hF0]
  set p := σ hq Kq Pt with hp
  set qq := σ hq Kq Qt with hqq
  set G := D.G with hG
  set g : ℕ → LaurentSeries Kt := fun N => mapS (ev (N : ℂ)) G with hg
  -- (i)
  have hAeq := PD.A_eq (D := D) hF0 hp1 hp2
  have hrec : ∀ N : ℕ, g (N + 1) = single Wq F⁻¹ * CK.star 0 (N : Kt) p (g N) := by
    intro N
    have := congrArg (mapS (ev (N : ℂ))) hAeq
    rw [mapS_ev_shift] at this
    simp only [g]
    rw [show (((N + 1 : ℕ) : ℂ)) = (N : ℂ) + 1 by push_cast; ring, this, PD.A, mapS_mul,
      mapS_single, ev_C, (isMap_ev (N : ℂ)).star, map_zero, ev_X, map_natCast, mapS_ev_incl]
  have g0 : g 0 = 1 := by
    ext K
    simp only [g, mapS_coeff, HahnSeries.coeff_one]
    rcases lt_trichotomy K 0 with hK | rfl | hK
    · rw [D.VB_G K hK, map_zero, if_neg hK.ne]
    · rw [D.G_zero, map_one, if_pos rfl]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, K = ((k + 1 : ℕ) : ℤ) := ⟨K.toNat - 1, by omega⟩
      rw [D.G_succ, ev_apply, Nat.cast_zero, map_zero, (D.c_spec k).2, if_neg (by omega)]
  have jj_inv : ∀ x : LaurentSeries Kt, (CK.jj F) (single Wq F⁻¹ * x) = x := by
    intro x
    show single (-Wq) F * (single Wq F⁻¹ * x) = x
    rw [← mul_assoc, single_mul_single, neg_add_cancel, mul_inv_cancel₀ hF0]
    exact one_mul x
  -- (ii)
  have hpow : ∀ N : ℕ, σ hq Kq (Pt ^ N) = (CK.jj F)^[N] (g N) := by
    intro N
    induction N with
    | zero => rw [pow_zero, σ_one, g0]; rfl
    | succ N ih =>
      rw [pow_succ', σ_mul (Wq := Wq) (φ := φ) (he := he), ih,
        star_jj_iter_right CK hFd, zero_add, Function.iterate_succ_apply, hrec, jj_inv]
  -- (iii)
  set G' := mapS shiftHom G with hG'
  set Z : LaurentSeries Kt[X] :=
    CP.jj (Polynomial.C F) (CP.star 0 (X + 1) (mapS incl qq) G' -
      CP.star (X + 1) 0 G' (mapS incl qq)) + single 0 (X + 1) * G with hZ
  have evZ : ∀ c : ℂ, mapS (ev c) Z =
      (CK.jj F) (CK.star 0 (algebraMap ℂ Kt c + 1) qq (mapS (ev (c + 1)) G) -
        CK.star (algebraMap ℂ Kt c + 1) 0 (mapS (ev (c + 1)) G) qq) +
      single 0 (algebraMap ℂ Kt c + 1) * mapS (ev c) G := by
    intro c
    rw [hZ, mapS_add, (isMap_ev c).jj, mapS_sub, (isMap_ev c).star, (isMap_ev c).star, mapS_mul,
      mapS_single, map_zero, map_add, map_one, ev_X, ev_C, mapS_ev_incl, hG', mapS_ev_shift]
  have Z0 : Z = 0 := by
    have hN : ∀ N : ℕ, mapS (ev (N : ℂ)) Z = 0 := by
      intro N
      apply jj_inj CK hF0 N
      have e1 : (N : ℂ) + 1 = ((N + 1 : ℕ) : ℂ) := by push_cast; ring
      have A1 : (CK.jj F)^[N + 1] (CK.star 0 ((N : Kt) + 1) qq (mapS (ev (((N + 1 : ℕ) : ℂ))) G))
          = σ hq Kq (Qt * Pt ^ (N + 1)) := by
        rw [σ_mul (Wq := Wq) (φ := φ) (he := he), hpow, star_jj_iter_right CK hFd, zero_add]
        rw [show ((N + 1 : ℕ) : Kt) = (N : Kt) + 1 by push_cast; ring]
      have A2 : (CK.jj F)^[N + 1] (CK.star ((N : Kt) + 1) 0 (mapS (ev (((N + 1 : ℕ) : ℂ))) G) qq)
          = σ hq Kq (Pt ^ (N + 1) * Qt) := by
        rw [σ_mul (Wq := Wq) (φ := φ) (he := he), hpow, star_jj_iter_left CK hFd, zero_add]
        rw [show ((N + 1 : ℕ) : Kt) = (N : Kt) + 1 by push_cast; ring]
      have A3 : (CK.jj F)^[N] (single 0 ((N : Kt) + 1) * mapS (ev (N : ℂ)) G)
          = σ hq Kq ((N + 1) • Pt ^ N) := by
        rw [← jj_iter_mul, ← hpow, σ_nsmul, ← single_zero_natCast_mul, Nat.cast_succ]
      rw [evZ, map_natCast, jj_iter_add, ← Function.iterate_succ_apply (CK.jj F), jj_iter_sub, e1,
        A1, A2, A3, ← σ_sub, ← σ_add]
      have : Qt * Pt ^ (N + 1) - Pt ^ (N + 1) * Qt + (N + 1) • Pt ^ N = 0 := by
        rw [← pow_comm hPQ N]; abel
      rw [this]
      have := σ_sub (hq := hq) (Kq := Kq) (0 : Rt) 0
      rwa [sub_zero, sub_self] at this
    refine HahnSeries.ext (funext fun K => ?_)
    apply poly_eq_zero_of_eval_nat
    intro N
    have := congrArg (fun y : LaurentSeries Kt => y.coeff K) (hN N)
    simp only [mapS_coeff, ev_apply, map_natCast, HahnSeries.coeff_zero] at this
    rw [this]
  -- (iv)
  set c : ℂ := ((((q : ℝ) - Kq) / Wq : ℝ) : ℂ) with hc
  have hWr : (0 : ℝ) < Wq := by
    have : (0 : ℤ) < Wq := by omega
    exact_mod_cast this
  have hc1r : (0 : ℝ) < ((q : ℝ) - Kq) / Wq + 1 := by
    rw [div_add_one hWr.ne', lt_div_iff₀ hWr, zero_mul]
    have : ((Kq - q : ℤ) : ℝ) < (Wq : ℝ) := by exact_mod_cast hW
    push_cast at this; linarith
  have hc1 : c + 1 ≠ 0 := by
    rw [hc, show ((((q : ℝ) - Kq) / Wq : ℝ) : ℂ) + 1 = (((q : ℝ) - Kq) / Wq + 1 : ℝ) by
      push_cast; ring]
    exact_mod_cast hc1r.ne'
  set a : Kt := algebraMap ℂ Kt c with ha
  have hcoef := congrArg (fun y : LaurentSeries Kt => y.coeff 0) (congrArg (mapS (ev c)) Z0)
  simp only [evZ, HahnSeries.coeff_add, mapS_coeff, map_zero, HahnSeries.coeff_zero] at hcoef
  have hj : ∀ x : LaurentSeries Kt, ((CK.jj F) x).coeff 0 = F * x.coeff Wq := by
    intro x; rw [Ctx.jj_coeff, zero_add]; rfl
  have hs : ∀ (r : Kt) (x : LaurentSeries Kt), (single (0 : ℤ) r * x).coeff 0 = r * x.coeff 0 := by
    intro r x
    have := coeff_single_mul_add (r := r) (x := x) (a := (0 : ℤ)) (b := 0)
    simpa using this
  have hg0 : (mapS (ev c) G).coeff 0 = 1 := by rw [mapS_coeff, D.G_zero, map_one]
  rw [hj, hs, hg0, mul_one] at hcoef
  -- Lemma 3
  have hds : CK.d (a + 1) = 0 := by
    show dKt (algebraMap ℂ Kt c + 1) = 0
    rw [map_add, Derivation.map_algebraMap, Derivation.map_one_eq_zero, add_zero]
  have hk : CK.Idx (a + 1) Wq := by
    unfold Ctx.Idx
    simp only [hCK, ctxK_q, ctxK_Wq, ctxK_Kq, ha, Algebra.smul_def, mul_one, ← map_one (algebraMap ℂ Kt),
      ← map_add, ← map_mul, ← map_sub]
    congr 1
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have hW0 : (Wq : ℂ) ≠ 0 := by exact_mod_cast (show Wq ≠ 0 by omega)
    rw [hc]
    push_cast
    field_simp
    ring
  obtain ⟨h, hh⟩ := CK.lemma3 hds hk qq (mapS (ev (c + 1)) G)
  rw [show algebraMap ℂ Kt c + 1 = a + 1 from rfl, ← hh] at hcoef
  rw [Ctx.Dη_apply] at hcoef
  have hcoef' : F * (dKt h + (a + 1) * φ * h) + (a + 1) = 0 := hcoef
  set k : Kt := algebraMap ℂ Kt (-(c + 1)⁻¹) with hkdef
  have hk1 : k * (a + 1) = -1 := by
    rw [hkdef, ha, ← map_one (algebraMap ℂ Kt), ← map_add, ← map_mul, ← map_neg]
    congr 1
    field_simp
  have hφF : dKt F / F * F = dKt F := div_mul_cancel₀ _ hF0
  refine ⟨k * (F * h), ?_⟩
  rw [Derivation.leibniz, hkdef, Derivation.map_algebraMap, smul_zero, add_zero, ← hkdef,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  linear_combination k * hcoef' - k * h * hφF - hk1

end DC1.AprimeB
