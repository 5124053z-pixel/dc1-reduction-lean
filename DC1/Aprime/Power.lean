import DC1.Aprime.Symbol

/-!
# T5c: the powers `P^s` (Lemmas 4, 5) and exactness of `F₀^{s*}` (Prop. 3.1, algebraic)

Instead of the paper's resolvent formula (Lemma 4), `P^s` is built over the polynomial ring
`Kt[s]` (`s` = the variable `X`): with `σ(P) = p`, `p = τ^{-Wq} F₀ + O(τ^{1-Wq})`, the
normalised powers `G_N` (`σ(P^N) = jj^N G_N`) satisfy `G_{N+1} = A_N G_N` with
`A_s = jj⁻¹ (p ⋆_{0,s} ·) = 1 + (strictly τ-raising)`, polynomial in `s`. Solving
`G(s+1) = A_s G(s)`, `G(0) = 1` coefficientwise needs only antidifferences of polynomials
(Bernoulli polynomials). Then `ev_N G = G_N`, and Lemma 5 (`[Q, P^{s+1}] = -(s+1) P^s`)
holds in `Kt[s]((τ))` because it holds at every `s = N ∈ ℕ` (a polynomial with infinitely
many roots vanishes). At `s = s* = (q - Kq)/Wq` Lemma 3 gives that `F₀^{s*}` is exact.
-/

set_option maxHeartbeats 400000

noncomputable section

namespace DC1.Aprime

open Polynomial HahnSeries Model AlgebraicAnalysis

local notation "ι" => algebraMap ℂ[X] Kt

/-! ## The polynomial ring in `s` -/

/-- `d/dη` on the coefficients of `Kt[s]`. -/
def dP : Derivation ℂ Kt[X] Kt[X] :=
  (PolynomialModule.equivPolynomialSelf (R := Kt)).toLinearMap.compDer (dKt.mapCoeffs)

theorem dP_coeff (p : Kt[X]) (i : ℕ) : (dP p).coeff i = dKt (p.coeff i) := rfl

theorem dP_C (a : Kt) : dP (C a) = C (dKt a) := by
  ext i; rw [dP_coeff, coeff_C, coeff_C]; split_ifs <;> simp

theorem dP_X : dP (X : Kt[X]) = 0 := by
  ext i; rw [dP_coeff, coeff_X]; split_ifs <;> simp

theorem bern (n : ℕ) : (Polynomial.bernoulli (n + 1)).comp (X + 1) - Polynomial.bernoulli (n + 1)
    = C ((n : ℚ) + 1) * X ^ n := by
  apply Polynomial.funext; intro x
  simp only [eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_mul, eval_C, eval_pow]
  rw [add_comm x 1, bernoulli_eval_one_add]; push_cast; ring_nf

/-- Antidifferences of polynomials. -/
theorem antidiff (h : Kt[X]) : ∃ g : Kt[X], g.comp (X + 1) - g = h ∧ g.eval 0 = 0 := by
  have key : ∀ h : Kt[X], ∃ g : Kt[X], g.comp (X + 1) - g = h := by
    intro h
    induction h using Polynomial.induction_on' with
    | add p r hp hr =>
      obtain ⟨g₁, h₁⟩ := hp
      obtain ⟨g₂, h₂⟩ := hr
      exact ⟨g₁ + g₂, by rw [add_comp, ← h₁, ← h₂]; ring⟩
    | monomial n a =>
      refine ⟨C (a / (n + 1)) * (Polynomial.bernoulli (n + 1)).map (algebraMap ℚ Kt), ?_⟩
      have hb := congrArg (Polynomial.map (algebraMap ℚ Kt)) (bern n)
      simp only [Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow] at hb
      rw [mul_comp, C_comp, ← mul_sub, hb, ← mul_assoc, ← C_mul, ← C_mul_X_pow_eq_monomial]
      congr 2
      have : (n : Kt) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      simp only [map_add, map_natCast, map_one]
      field_simp
  obtain ⟨g, hg⟩ := key h
  refine ⟨g - C (g.eval 0), by rw [sub_comp, C_comp, ← hg]; ring, by simp⟩

/-- The model over `Kt[s]`. -/
def ctxP (q : ℕ) (Kq Wq : ℤ) (φ : Kt) (hq : 0 < q) (he : (q : ℤ) < Kq) : Ctx Kt[X] where
  d := dP
  η := C (ι X)
  φ := C φ
  q := q
  Kq := Kq
  Wq := Wq
  dη := by rw [dP_C, dX, C_1]
  hq := hq
  he := he

/-- Evaluation `s ↦ c`. -/
def ev (c : ℂ) : Kt[X] →ₐ[ℂ] Kt := (Polynomial.aeval (algebraMap ℂ Kt c)).restrictScalars ℂ

theorem ev_apply (c : ℂ) (p : Kt[X]) : ev c p = p.eval (algebraMap ℂ Kt c) := by
  simp [ev, coe_aeval_eq_eval]

theorem ev_C (c : ℂ) (a : Kt) : ev c (C a) = a := by rw [ev_apply, eval_C]

theorem ev_X (c : ℂ) : ev c (X : Kt[X]) = algebraMap ℂ Kt c := by rw [ev_apply, eval_X]

theorem ev_dP (c : ℂ) (p : Kt[X]) : ev c (dP p) = dKt (ev c p) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, hp, hr, map_add, map_add]
  | monomial n a =>
    have : dP (monomial n a) = monomial n (dKt a) := by
      ext i; rw [dP_coeff, coeff_monomial, coeff_monomial]; split_ifs <;> simp
    rw [this, ev_apply, ev_apply, eval_monomial, eval_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, Derivation.map_algebraMap]
    simp only [smul_zero, add_zero, smul_eq_mul]; ring

/-- The constant polynomials. -/
def incl : Kt →ₐ[ℂ] Kt[X] := (Algebra.ofId Kt Kt[X]).restrictScalars ℂ

theorem incl_apply (a : Kt) : incl a = C a := rfl

variable {q : ℕ} {Kq Wq : ℤ} {φ : Kt} {hq : 0 < q} {he : (q : ℤ) < Kq}

theorem isMap_ev (c : ℂ) : IsMap (ctxP q Kq Wq φ hq he) (ctxK q Kq Wq φ hq he) (ev c) where
  d a := ev_dP c a
  η := ev_C c _
  φ := ev_C c _
  q := rfl
  Kq := rfl
  Wq := rfl

theorem isMap_incl : IsMap (ctxK q Kq Wq φ hq he) (ctxP q Kq Wq φ hq he) incl where
  d a := (dP_C a).symm
  η := rfl
  φ := rfl
  q := rfl
  Kq := rfl
  Wq := rfl

theorem mapS_ev_incl (c : ℂ) (x : LaurentSeries Kt) : mapS (ev c) (mapS incl x) = x := by
  ext K; rw [mapS_coeff, mapS_coeff, incl_apply, ev_C]

theorem mapS_single {T T' : Type*} [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T']
    (f : T →ₐ[ℂ] T') (m : ℤ) (r : T) : mapS f (single m r) = single m (f r) :=
  HahnSeries.map_single (f : ZeroHom T T')

/-! ## Iterating the change of normalisation -/

section Iter

variable {T : Type*} [CommRing T] [Algebra ℂ T] (C : Ctx T) {F : T} (hF : C.d F = C.φ * F)
include hF

theorem star_jj_iter_right (s₁ s : T) (N : ℕ) (x y : LaurentSeries T) :
    C.star s₁ s x ((C.jj F)^[N] y) = (C.jj F)^[N] (C.star s₁ (s + N) x y) := by
  induction N generalizing s with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', C.star_jj_right hF, ih, ← Function.iterate_succ_apply'
      (C.jj F)]
    congr 2; push_cast; ring

theorem star_jj_iter_left (s s₂ : T) (N : ℕ) (x y : LaurentSeries T) :
    C.star s s₂ ((C.jj F)^[N] y) x = (C.jj F)^[N] (C.star (s + N) s₂ y x) := by
  induction N generalizing s with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', C.star_jj_left hF, ih, ← Function.iterate_succ_apply'
      (C.jj F)]
    congr 2; push_cast; ring

end Iter

section Iter2

variable {T : Type*} [CommRing T] [Algebra ℂ T] (C : Ctx T) (F : T)

theorem jj_iter_add (N : ℕ) (x y : LaurentSeries T) :
    (C.jj F)^[N] (x + y) = (C.jj F)^[N] x + (C.jj F)^[N] y := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [Function.iterate_succ_apply', ih, Ctx.jj_add]

theorem jj_sub (x y : LaurentSeries T) : C.jj F (x - y) = C.jj F x - C.jj F y := mul_sub _ _ _

theorem jj_iter_sub (N : ℕ) (x y : LaurentSeries T) :
    (C.jj F)^[N] (x - y) = (C.jj F)^[N] x - (C.jj F)^[N] y := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [Function.iterate_succ_apply', ih, jj_sub]

theorem jj_iter_mul (N : ℕ) (x y : LaurentSeries T) :
    x * (C.jj F)^[N] y = (C.jj F)^[N] (x * y) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', C.jj_mul, ih]

theorem jj_inj {T : Type*} [Field T] [Algebra ℂ T] (C : Ctx T) {F : T} (hF : F ≠ 0)
    (N : ℕ) {x : LaurentSeries T} (h : (C.jj F)^[N] x = 0) : x = 0 := by
  induction N generalizing x with
  | zero => exact h
  | succ N ih =>
    rw [Function.iterate_succ_apply] at h
    have h' := ih h
    ext K
    have := congrArg (fun z : LaurentSeries T => z.coeff (K - C.Wq)) h'
    simp only [Ctx.jj_coeff, sub_add_cancel, HahnSeries.coeff_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hF

end Iter2

/-! ## The construction of `P^s` over `Kt[s]` -/

/-- `s ↦ s + 1`. -/
def shiftHom : Kt[X] →ₐ[ℂ] Kt[X] := (Polynomial.aeval (X + 1 : Kt[X])).restrictScalars ℂ

theorem shiftHom_apply (r : Kt[X]) : shiftHom r = r.comp (X + 1) := rfl

/-- The data: the edge parameters, `F = F₀(η)` and the symbol `p = σ(P)`. -/
structure PD where
  q : ℕ
  hq : 0 < q
  Kq : ℤ
  he : (q : ℤ) < Kq
  Wq : ℤ
  F : Kt
  p : LaurentSeries Kt

namespace PD

variable (D : PD)

/-- The model over `Kt[s]`. -/
abbrev CP : Ctx Kt[X] := ctxP D.q D.Kq D.Wq (dKt D.F / D.F) D.hq D.he

/-- The model over `Kt`. -/
abbrev CK : Ctx Kt := ctxK D.q D.Kq D.Wq (dKt D.F / D.F) D.hq D.he

/-- `A_s G = jj⁻¹ (p ⋆_{0,s} G)` with `s = X`. -/
def A (G : LaurentSeries Kt[X]) : LaurentSeries Kt[X] :=
  single D.Wq (C D.F⁻¹) * D.CP.star 0 X (mapS incl D.p) G

theorem A_add (G H : LaurentSeries Kt[X]) : D.A (G + H) = D.A G + D.A H := by
  simp only [A, Ctx.star_add_right, mul_add]

theorem A_sub (G H : LaurentSeries Kt[X]) : D.A (G - H) = D.A G - D.A H := by
  have := D.A_add (G - H) H
  rw [show G - H + H = G by abel] at this
  rw [this]; ring

/-- Truncations of `G`. -/
def S : ℕ → LaurentSeries Kt[X]
  | 0 => single 0 1
  | K + 1 => S K + single ((K + 1 : ℕ) : ℤ)
      (Classical.choose (antidiff ((D.A (S K) - S K).coeff ((K + 1 : ℕ) : ℤ))))

/-- The coefficient added at step `K + 1`. -/
def c (K : ℕ) : Kt[X] := Classical.choose (antidiff ((D.A (D.S K) - D.S K).coeff ((K + 1 : ℕ) : ℤ)))

theorem c_spec (K : ℕ) : (D.c K).comp (X + 1) - D.c K =
    (D.A (D.S K) - D.S K).coeff ((K + 1 : ℕ) : ℤ) ∧ (D.c K).eval 0 = 0 :=
  Classical.choose_spec (antidiff _)

theorem S_succ (K : ℕ) : D.S (K + 1) = D.S K + single ((K + 1 : ℕ) : ℤ) (D.c K) := rfl

theorem S_coeff_out (K : ℕ) : ∀ i : ℤ, (i < 0 ∨ (K : ℤ) < i) → (D.S K).coeff i = 0 := by
  induction K with
  | zero =>
    intro i hi
    show (single (0 : ℤ) (1 : Kt[X])).coeff i = 0
    rw [coeff_single, if_neg (by omega)]
  | succ K ih =>
    intro i hi
    rw [S_succ, HahnSeries.coeff_add, ih i (by omega), coeff_single, if_neg (by omega), add_zero]

theorem S_coeff_succ (K : ℕ) (i : ℤ) (hi : i ≤ K) : (D.S (K + 1)).coeff i = (D.S K).coeff i := by
  rw [S_succ, HahnSeries.coeff_add, coeff_single, if_neg (by omega), add_zero]

theorem S_coeff_mono {K K' : ℕ} (hK : K ≤ K') (i : ℤ) (hi : i ≤ K) :
    (D.S K').coeff i = (D.S K).coeff i := by
  induction K', hK using Nat.le_induction with
  | base => rfl
  | succ K' hK' ih => rw [S_coeff_succ D K' i (by omega), ih]

/-- The normalised power `P^s` (`s = X`), as `τ`-series over `Kt[s]`. -/
def G : LaurentSeries Kt[X] :=
  ofSuppBddBelow (fun K : ℤ => if 0 ≤ K then (D.S K.toNat).coeff K else 0) ⟨0, fun K hK => by
    by_contra h
    exact hK (if_neg (by omega))⟩

theorem G_coeff (K : ℕ) (i : ℤ) (hi : i ≤ K) : D.G.coeff i = (D.S K).coeff i := by
  change (if 0 ≤ i then (D.S i.toNat).coeff i else 0) = _
  split_ifs with h0
  · exact (D.S_coeff_mono (by omega) i (by omega)).symm
  · exact (D.S_coeff_out K i (Or.inl (by omega))).symm

theorem VB_G : VB 0 D.G := fun K hK => by
  rw [D.G_coeff 0 K (by omega), D.S_coeff_out 0 K (Or.inl hK)]

theorem VB_GS (K : ℕ) : VB ((K : ℤ) + 1) (D.G - D.S K) := fun i hi => by
  rw [HahnSeries.coeff_sub, D.G_coeff K i (by omega), sub_self]

theorem G_zero : D.G.coeff 0 = 1 := by
  rw [D.G_coeff 0 0 le_rfl]; show (single (0 : ℤ) (1 : Kt[X])).coeff 0 = 1
  rw [coeff_single, if_pos rfl]

theorem G_succ (K : ℕ) : D.G.coeff ((K + 1 : ℕ) : ℤ) = D.c K := by
  rw [D.G_coeff (K + 1) _ le_rfl, S_succ, HahnSeries.coeff_add,
    D.S_coeff_out K _ (Or.inr (by omega)), coeff_single, if_pos rfl, zero_add]

section Bounds

variable {D} (hF : D.F ≠ 0) (hp1 : VB (-D.Wq) D.p)
  (hp2 : VB (-D.Wq + 1) (D.p - single (-D.Wq) D.F))
include hF hp1 hp2

theorem U_bound {K : ℤ} {H : LaurentSeries Kt[X]} (hH : VB K H) :
    VB (K + 1) (D.A H - H) := by
  set s₀ : LaurentSeries Kt[X] := single (-D.Wq) (C D.F) with hs₀
  set pp := mapS incl D.p with hpp
  have h1 : single D.Wq (C D.F⁻¹) * s₀ = 1 := by
    rw [hs₀, single_mul_single, add_neg_cancel, ← C_mul, inv_mul_cancel₀ hF, C_1]; rfl
  have e : D.A H - H = single D.Wq (C D.F⁻¹) * (D.CP.star 0 X pp H - pp * H) +
      single D.Wq (C D.F⁻¹) * ((pp - s₀) * H) := by
    have e2 : single D.Wq (Polynomial.C D.F⁻¹) * D.CP.star 0 X pp H -
        single D.Wq (Polynomial.C D.F⁻¹) * s₀ * H =
        single D.Wq (Polynomial.C D.F⁻¹) * (D.CP.star 0 X pp H - pp * H) +
        single D.Wq (Polynomial.C D.F⁻¹) * ((pp - s₀) * H) := by ring
    rw [h1, one_mul] at e2
    exact e2
  rw [e]
  have hpp1 : VB (-D.Wq) pp := hp1.mapS
  have hpp2 : VB (-D.Wq + 1) (pp - s₀) := by
    have := hp2.mapS (f := incl)
    rwa [mapS_sub, mapS_single, incl_apply] at this
  have he := D.he
  have b1 := (VB_single D.Wq (Polynomial.C D.F⁻¹)).mul (D.CP.VB_star_sub_mul hpp1 hH 0 X)
  have b2 := (VB_single D.Wq (Polynomial.C D.F⁻¹)).mul (hpp2.mul hH)
  refine (b1.mono ?_).add (b2.mono ?_)
  · show K + 1 ≤ D.Wq + (-D.Wq + K + (D.Kq - D.q)); omega
  · omega

theorem A_eq : mapS shiftHom D.G = D.A D.G := by
  apply HahnSeries.ext; funext K
  have hAG : D.A D.G = D.G + (D.A D.G - D.G) := by ring
  rw [mapS_coeff, shiftHom_apply, hAG, HahnSeries.coeff_add]
  rcases lt_trichotomy K 0 with hK | rfl | hK
  · rw [D.VB_G K hK, U_bound hF hp1 hp2 D.VB_G K (by omega), zero_comp, add_zero]
  · rw [D.G_zero, U_bound hF hp1 hp2 D.VB_G 0 (by omega), one_comp, add_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, K = ((k + 1 : ℕ) : ℤ) := ⟨K.toNat - 1, by omega⟩
    have hdiff : (D.A D.G - D.G) - (D.A (D.S k) - D.S k) =
        D.A (D.G - D.S k) - (D.G - D.S k) := by rw [D.A_sub]; ring
    have hz := U_bound hF hp1 hp2 (D.VB_GS k) ((k + 1 : ℕ) : ℤ) (by push_cast; omega)
    rw [← hdiff, HahnSeries.coeff_sub] at hz
    rw [D.G_succ]
    have hc := (D.c_spec k).1
    linear_combination hc - hz

end Bounds


end PD

end DC1.Aprime
