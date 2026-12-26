import DC1.H1.XCx
import DC1.H1.Wcore

/-!
# Proposition `C:prop:W1`: `C_x ∈ 𝒲_x = ℂ[θ_x]((x⁻¹))`
-/

noncomputable section

namespace DC1.H1Skew

open Polynomial

/-! ## Polynomial coefficients -/

/-- All coefficients of `f` are polynomials in `θ` (`f ∈ 𝒲_x`). -/
def IsPolyS (f : SX) : Prop := ∀ k, ∃ p : ℂ[X], cf f k = algebraMap ℂ[X] Kt p

theorem isPolyS_zero : IsPolyS 0 := fun _ => ⟨0, by rw [cf_zero, map_zero]⟩

theorem isPolyS_one : IsPolyS 1 := fun k => by
  rw [cf_one]; split_ifs
  · exact ⟨1, (map_one _).symm⟩
  · exact ⟨0, (map_zero _).symm⟩

theorem IsPolyS.add {f g : SX} (hf : IsPolyS f) (hg : IsPolyS g) : IsPolyS (f + g) := fun k => by
  obtain ⟨p, hp⟩ := hf k; obtain ⟨q, hq⟩ := hg k
  exact ⟨p + q, by rw [cf_add, hp, hq, map_add]⟩

theorem IsPolyS.neg {f : SX} (hf : IsPolyS f) : IsPolyS (-f) := fun k => by
  obtain ⟨p, hp⟩ := hf k; exact ⟨-p, by rw [cf_neg, hp, map_neg]⟩

theorem IsPolyS.sub {f g : SX} (hf : IsPolyS f) (hg : IsPolyS g) : IsPolyS (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem isPolyS_sum_Kt {ι : Type*} (S : Finset ι) (F : ι → Kt)
    (h : ∀ i ∈ S, ∃ p : ℂ[X], F i = algebraMap ℂ[X] Kt p) :
    ∃ p : ℂ[X], ∑ i ∈ S, F i = algebraMap ℂ[X] Kt p := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨p, hp⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨q, hq⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact ⟨p + q, by rw [Finset.sum_insert ha, hp, hq, map_add]⟩

theorem IsPolyS.mul {f g : SX} (hf : IsPolyS f) (hg : IsPolyS g) : IsPolyS (f * g) := fun k => by
  rw [cf_mul_window (low_ord f) (low_ord g) (Finset.Ico (ord g) (k - ord f + 1)) (fun j h1 h2 => by
    rw [Finset.mem_Ico]; omega)]
  refine isPolyS_sum_Kt _ _ fun j _ => ?_
  obtain ⟨p, hp⟩ := hf (k - j); obtain ⟨q, hq⟩ := hg j
  exact ⟨p.comp (C 1 * X + C (-(j : ℂ))) * q, by rw [term, hp, hq, τ_algebraMap_poly, map_mul]⟩

theorem IsPolyS.pow {f : SX} (hf : IsPolyS f) (n : ℕ) : IsPolyS (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isPolyS_one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem isPolyS_sum (S : Finset ℕ) {F : ℕ → SX} (h : ∀ i ∈ S, IsPolyS (F i)) :
    IsPolyS (∑ i ∈ S, F i) := fun k => by
  rw [cf_sum]; exact isPolyS_sum_Kt _ _ fun i hi => h i hi k

theorem IsPolyS.inv_one_add {D : SX} (hD : Low D 1) (hp : IsPolyS D) : IsPolyS (1 + D)⁻¹ := by
  rw [inv_eq_of_mul_eq_one_right (one_add_mul_geom hD)]
  intro k
  rw [cf_geom hD (N := k.toNat) (by omega)]
  exact isPolyS_sum _ (fun n _ => hp.neg.pow n) k

theorem isPolyS_ιS (L : Rt) : IsPolyS (ιS L) := fun k => ⟨_, cf_ιS L k⟩

theorem isPolyS_mono (k : ℤ) (p : ℂ[X]) : IsPolyS (mono k (algebraMap ℂ[X] Kt p)) := fun i => by
  rw [cf_mono]; split_ifs
  · exact ⟨p, rfl⟩
  · exact ⟨0, (map_zero _).symm⟩

/-! ## Truncation -/

/-- `f_{<k}`: the shifts `< k` of `f`. -/
def trunc (f : SX) (k : ℤ) : SX :=
  mk (fun i => if i < k then cf f i else 0) ⟨ord f, fun i hi => by
    by_contra h
    exact hi (show (if i < k then cf f i else 0) = 0 by
      split_ifs
      · exact cf_lt_ord (by simp only [Set.mem_setOf_eq, not_le] at h; omega)
      · rfl)⟩

theorem cf_trunc (f : SX) (k i : ℤ) : cf (trunc f k) i = if i < k then cf f i else 0 := rfl

/-! ## Conjugation by `1 + (shifts ≥ 1)` keeps the lowest term -/

theorem low_of_one_add {A : SX} (hA : Low (A - 1) 1) : Low A 0 ∧ cf A 0 = 1 := by
  constructor
  · intro i hi
    have := hA i (by omega); rw [cf_sub, cf_one_ne (by omega), sub_zero] at this; exact this
  · have := hA 0 (by norm_num); rw [cf_sub, cf_one_zero, sub_eq_zero] at this; exact this

theorem conj_low {A B X : SX} (hA : Low A 0) (hA0 : cf A 0 = 1) (hB : Low B 0) (hB0 : cf B 0 = 1)
    {s : ℤ} (hX : Low X s) : Low (A * X * B) s ∧ cf (A * X * B) s = cf X s := by
  have h1 : Low (A * X) s := by simpa using hA.mul hX
  refine ⟨by simpa using h1.mul hB, ?_⟩
  rw [cf_mul_window h1 hB {0} (fun j h1 h2 => by rw [Finset.mem_singleton]; omega),
    Finset.sum_singleton, term, τ_zero, sub_zero, hB0, mul_one,
    cf_mul_window hA hX {s} (fun j h1 h2 => by rw [Finset.mem_singleton]; omega),
    Finset.sum_singleton, term, sub_self, hA0, map_one, one_mul]

theorem inv_low {A : SX} (hA : Low (A - 1) 1) : Low (A⁻¹ - 1) 1 := by
  have hA' : A = 1 + (A - 1) := by abel
  rw [hA', inv_eq_of_mul_eq_one_right (one_add_mul_geom hA)]
  intro i hi
  rw [cf_sub]
  by_cases hi0 : i = 0
  · subst hi0
    rw [cf_geom hA (N := 0) (by norm_num), Finset.sum_range_one, pow_zero, sub_self]
  · rw [low_geom _ i (by omega), cf_one_ne hi0, sub_zero]

/-! ## The W1 equation and the pole argument -/

theorem τ_alg_sub (n : ℤ) (p : ℂ[X]) :
    τ n (algebraMap ℂ[X] Kt p) = algebraMap ℂ[X] Kt (p.comp (X - C (n : ℂ))) := by
  rw [τ_algebraMap_poly]; congr 2; rw [C_1, one_mul, C_neg, sub_eq_add_neg]

set_option maxHeartbeats 800000 in
/-- From `r + φ(θ-k) c = c(θ+w) φ` with `r, φ` polynomial, (Hη), `e ∤ k`, `e ∣ w`: `c` is a
polynomial (Proposition `C:prop:W1`, via `W1_core`). -/
theorem W1_step (φ r : ℂ[X]) (k w e : ℕ) (hw : 1 ≤ w) (hη : H1W.HetaPoly φ e) (hew : e ∣ w)
    (hek : ¬ e ∣ k) (c : Kt)
    (h : algebraMap ℂ[X] Kt r + τ k (algebraMap ℂ[X] Kt φ) * c =
      τ (-(w : ℤ)) c * algebraMap ℂ[X] Kt φ) :
    ∃ p : ℂ[X], c = algebraMap ℂ[X] Kt p := by
  set p := IsFractionRing.num ℂ[X] c
  set q : ℂ[X] := (IsFractionRing.den ℂ[X] c : ℂ[X])
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den ℂ[X] c).2
  have hrel : IsRelPrime p q := IsFractionRing.num_den_reduced ℂ[X] c
  have hcop : IsCoprime p q := isRelPrime_iff_isCoprime.1 hrel
  have hfpq : algebraMap ℂ[X] Kt p / algebraMap ℂ[X] Kt q = c := IsFractionRing.mk'_num_den' ℂ[X] c
  have hinj := IsFractionRing.injective ℂ[X] Kt
  have hqK : algebraMap ℂ[X] Kt q ≠ 0 := fun h => hq0 (hinj (by rw [h, map_zero]))
  have hqw0 : q.comp (X + C (w : ℂ)) ≠ 0 := by
    intro h0
    have := congrArg natDegree h0
    rw [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_zero] at this
    have hl := congrArg leadingCoeff h0
    rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; norm_num), leadingCoeff_X_add_C, one_pow,
      mul_one, leadingCoeff_zero] at hl
    exact hq0 (leadingCoeff_eq_zero.1 hl)
  have hqwK : algebraMap ℂ[X] Kt (q.comp (X + C (w : ℂ))) ≠ 0 := fun h =>
    hqw0 (hinj (by rw [h, map_zero]))
  have hshift : ∀ f : ℂ[X], τ (-(w : ℤ)) (algebraMap ℂ[X] Kt f) =
      algebraMap ℂ[X] Kt (f.comp (X + C (w : ℂ))) := fun f => by
    rw [τ_alg_sub]; congr 2; push_cast; rw [C_neg, sub_neg_eq_add]
  rw [← hfpq, map_div₀, hshift, hshift, τ_alg_sub] at h
  have heq : φ.comp (X - C (k : ℂ)) * p * q.comp (X + C (w : ℂ)) - p.comp (X + C (w : ℂ)) * q * φ =
      -r * q * q.comp (X + C (w : ℂ)) := by
    apply hinj
    simp only [map_sub, map_mul, map_neg]
    field_simp at h
    push_cast at h ⊢
    linear_combination h
  have hdeg := H1W.W1_core φ p q r k w e hw hq0 hcop heq hη hew hek
  have ha : ∀ x : ℂ, algebraMap ℂ[X] Kt (C x) = algebraMap ℂ Kt x := fun x => by
    rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_eq]
  refine ⟨p * C (q.coeff 0)⁻¹, ?_⟩
  conv_lhs => rw [← hfpq, eq_C_of_natDegree_eq_zero hdeg]
  rw [map_mul, ha, ha, map_inv₀, div_eq_mul_inv]

/-! ## The induction -/

theorem low_ιS_of_has {L : Rt} {s : ℤ} (h : HasLowestShiftInf L s) :
    Low (ιS L) s ∧ cf (ιS L) s = algebraMap ℂ[X] Kt (shiftPolyInf L s) :=
  ⟨fun i hi => by rw [cf_ιS_eq_shiftPolyInf, h.2 i hi, map_zero], cf_ιS_eq_shiftPolyInf L s⟩

set_option maxHeartbeats 1600000 in
/-- **Proposition `C:prop:W1`** (in `𝒮_x`): if `C = 1 + (shifts ≥ 1)` has no shifts in `eℤ ∖ 0`,
`C⁻¹ T C` has all shifts in `eℤ`, `T` has lowest shift `-w` (`e ∣ w`, `w ≥ 1`) with lowest part
`φ̂` satisfying (Hη), then every coefficient of `C` is a polynomial: `C ∈ 𝒲_x`. -/
theorem W1_main {C : SX} (hC : Low (C - 1) 1) (T : Rt) (w e : ℕ) (hw : 1 ≤ w) (hew : e ∣ w)
    (hlow : HasLowestShiftInf T (-(w : ℤ))) (hη : H1W.HetaPoly (shiftPolyInf T (-(w : ℤ))) e)
    (hCe : ∀ k, (e : ℤ) ∣ k → k ≠ 0 → cf C k = 0) (hN : ShiftsIn e (C⁻¹ * ιS T * C)) :
    IsPolyS C := by
  set φ := shiftPolyInf T (-(w : ℤ))
  obtain ⟨hTl, hT0⟩ := low_ιS_of_has hlow
  obtain ⟨hCl, hC0⟩ := low_of_one_add hC
  have hCne : C ≠ 0 := by rintro rfl; rw [cf_zero] at hC0; exact zero_ne_one hC0
  obtain ⟨hCil, hCi0⟩ := low_of_one_add (inv_low hC)
  obtain ⟨hNl, hN0⟩ := conj_low hCil hCi0 hCl hC0 hTl
  suffices H : ∀ n : ℕ, ∀ i : ℤ, i < n → ∃ p : ℂ[X], cf C i = algebraMap ℂ[X] Kt p by
    intro i; exact H (i.toNat + 1) i (by omega)
  intro n
  induction n with
  | zero => intro i hi; exact ⟨0, by rw [hCl i (by omega), map_zero]⟩
  | succ n ih =>
    intro i hi
    rcases lt_or_eq_of_le (show i ≤ n by omega) with hin | rfl
    · exact ih i hin
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · exact ⟨1, by rw [Nat.cast_zero, hC0, map_one]⟩
    by_cases hek : (e : ℤ) ∣ (n : ℤ)
    · exact ⟨0, by rw [hCe _ hek (by omega), map_zero]⟩
    -- the truncation `A = C_{<n}`
    set k : ℤ := (n : ℤ) with hkdef
    set A := trunc C k
    have hAp : IsPolyS A := fun j => by
      rw [cf_trunc]; split_ifs with hj
      · exact ih j hj
      · exact ⟨0, (map_zero _).symm⟩
    have hA : Low (A - 1) 1 := by
      intro j hj
      rw [cf_sub, cf_trunc, if_pos (by omega)]
      by_cases hj0 : j = 0
      · subst hj0; rw [hC0, cf_one_zero, sub_self]
      · rw [hCl j (by omega), cf_one_ne hj0, sub_zero]
    obtain ⟨hAl, hA0⟩ := low_of_one_add hA
    have hAne : A ≠ 0 := by rintro h; rw [h, cf_zero] at hA0; exact zero_ne_one hA0
    obtain ⟨hAil, hAi0⟩ := low_of_one_add (inv_low hA)
    have hAip : IsPolyS A⁻¹ := by
      have : A = 1 + (A - 1) := by abel
      rw [this]; exact IsPolyS.inv_one_add hA (hAp.sub isPolyS_one)
    set M := A⁻¹ * ιS T * A
    set N := C⁻¹ * ιS T * C
    set U := A⁻¹ * C
    have hMp : IsPolyS M := (hAip.mul (isPolyS_ιS T)).mul hAp
    obtain ⟨hMl, hM0⟩ := conj_low hAil hAi0 hAl hA0 hTl
    have hMU : M * U = U * N := by
      simp only [M, U, N]
      calc A⁻¹ * ιS T * A * (A⁻¹ * C) = A⁻¹ * ιS T * (A * A⁻¹) * C := by noncomm_ring
        _ = A⁻¹ * C * (C⁻¹ * ιS T * C) := by
          rw [mul_inv_cancel₀ hAne, mul_one]
          calc A⁻¹ * ιS T * C = A⁻¹ * (C * C⁻¹) * ιS T * C := by
                rw [mul_inv_cancel₀ hCne, mul_one]
            _ = _ := by noncomm_ring
    set Y := U - 1
    have hY : Y = A⁻¹ * (C - A) := by
      simp only [Y, U]; rw [mul_sub, inv_mul_cancel₀ hAne]
    have hCAl : Low (C - A) k := by
      intro j hj; rw [cf_sub, cf_trunc, if_pos hj, sub_self]
    have hYl : Low Y k := by rw [hY]; simpa using hAil.mul hCAl
    have hYk : cf Y k = cf C k := by
      rw [hY, cf_mul_window hAil hCAl {k} (fun j h1 h2 => by rw [Finset.mem_singleton]; omega),
        Finset.sum_singleton, term, sub_self, hAi0, map_one, one_mul, cf_sub, cf_trunc,
        if_neg (lt_irrefl _), sub_zero]
    -- compare the shift `k - w` parts
    have hU : U = 1 + Y := by simp only [Y]; abel
    have hL : cf (M * U) (k - w) = cf M (k - w) + τ k (algebraMap ℂ[X] Kt φ) * cf C k := by
      rw [hU, mul_add, mul_one, cf_add, cf_mul_window hMl hYl {k} (fun j h1 h2 => by
        rw [Finset.mem_singleton]; omega), Finset.sum_singleton, term,
        show k - (w : ℤ) - k = -(w : ℤ) by ring, hM0, hT0, hYk]
    have hR : cf (U * N) (k - w) = τ (-(w : ℤ)) (cf C k) * algebraMap ℂ[X] Kt φ := by
      have hk' : ¬ (e : ℤ) ∣ (k - w) := by
        intro h; apply hek
        have := dvd_add h (Int.natCast_dvd_natCast.2 hew); simpa using this
      rw [hU, add_mul, one_mul, cf_add, hN _ hk', zero_add,
        cf_mul_window hYl hNl {-(w : ℤ)} (fun j h1 h2 => by rw [Finset.mem_singleton]; omega),
        Finset.sum_singleton, term, show k - (w : ℤ) - -(w : ℤ) = k by ring, hYk, hN0, hT0]
    obtain ⟨r, hr⟩ := hMp (k - w)
    have heq := hL.symm.trans (hMU ▸ hR)
    rw [hr] at heq
    exact W1_step φ r n w e hw hη hew (fun h => hek (Int.natCast_dvd_natCast.2 h)) (cf C k) heq

/-! ## On the `x`-side -/

variable {y : CElt} {a b a' b' e : ℕ}

theorem hetaPoly_of_heta {φ : ℂ[X]} (hφ : φ ≠ 0) {e : ℕ} (h : Heta φ e) : H1W.HetaPoly φ e :=
  fun ρ ρ' hρ hρ' m hm => h ρ ((mem_roots hφ).2 hρ) ρ' ((mem_roots hφ).2 hρ') m hm

theorem xside_e_dvd_w (hy : y.IsTypeF a b a' b' e) (X : XSide y a b a' b') (hab : a < b) :
    e ∣ b - a := by
  have hw0 : ιD X.z.P ≠ 0 := by
    intro h; have := ord_T X hab
    rw [h, show ord (0 : SX) = 0 from HahnSeries.order_zero] at this; omega
  have := Ehat_dvd hy X _ ⟨X.z.P, P_mem_E X.z, rfl⟩ hw0
  rw [ord_T X hab, dvd_neg, show (b : ℤ) - a = ((b - a : ℕ) : ℤ) by push_cast [hab.le]; ring] at this
  exact Int.natCast_dvd_natCast.1 this

/-- **Proposition `C:prop:W1`** on the `x`-side: `C_x ∈ 𝒲_x`. -/
theorem W1_x (hy : y.IsTypeF a b a' b' e) (X : XSide y a b a' b') (hη : Heta X.phiHat e) :
    ∃ C : SX, Low (C - 1) 1 ∧ (∀ k, (e : ℤ) ∣ k → k ≠ 0 → cf C k = 0) ∧
      (∀ u ∈ X.z.E, ShiftsIn e (C⁻¹ * ιD u * C)) ∧ IsPolyS C := by
  obtain ⟨-, Pt, Qt, -, -, -, -, -, hab, -⟩ := id hy
  obtain ⟨C, h1, h2, h3⟩ := Cx_exists hy X
  have hw : (b : ℤ) - a = ((b - a : ℕ) : ℤ) := by push_cast [hab.le]; ring
  have hlow : HasLowestShiftInf X.T (-((b - a : ℕ) : ℤ)) := hw ▸ X.lowT.1
  have hφ : X.phiHat ≠ 0 := X.lowT.1.1
  have hη' : H1W.HetaPoly (shiftPolyInf X.T (-((b - a : ℕ) : ℤ))) e := by
    rw [← hw]; exact hetaPoly_of_heta hφ hη
  have hN : ShiftsIn e (C⁻¹ * ιS X.T * C) := by
    have := h3 X.z.P (P_mem_E X.z); rwa [← X.hT, ιD_ιR] at this
  exact ⟨C, h1, h2, h3, W1_main h1 X.T (b - a) e (by omega) (xside_e_dvd_w hy X hab) hlow hη' h2 hN⟩

end DC1.H1Skew
