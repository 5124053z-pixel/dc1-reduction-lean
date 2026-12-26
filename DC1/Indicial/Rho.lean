import DC1.Indicial.Skew0
import DC1.Indicial.Rational

/-!
# Shift series acting on `T_β` at large exponents (Remark after Lemma `lem:C`)

An element `f = Σ_k t^k c_k(-θ_t)` of `𝒮` (read at `t = 0`, see `Skew0`) acts on `t^{β+n}` by
`t^{β+n} ↦ Σ_k c_k(-(β+n)) t^{β+n+k}`, provided all `c_k` are regular at `-(β+n)`. With
`Reg β M f` (all coefficients regular at every `-(β+n)`, `n ≥ M`) this defines `rho β M f` on
`T_{≥M}`; it is multiplicative (`rho_mul`) and extends the action of `ℂ(t)[∂]` (`rho_ι0`).

Regularity is preserved by products (`Reg.mul`), by inverses of series with invertible leading
coefficient (`Reg.inv`), and holds for the conjugator `C` of `ϑ C = C θ` (`Reg.of_eigen`).
-/

noncomputable section

namespace DC1.Indicial

open DC1 Polynomial

/-- The point `-(β+n)` (the `θ` of `𝒮` is `-θ_t`). -/
abbrev pt (β : ℂ) (n : ℤ) : ℂ := -(β + n)

theorem pt_add (β : ℂ) (n j : ℤ) : pt β (n + j) + j = pt β n := by
  simp only [pt]; push_cast; ring

theorem regAt_τ' {β : ℂ} {n j : ℤ} {c : Kt} (hc : RegAt (pt β (n + j)) c) :
    RegAt (pt β n) (H1Skew.τ j c) := by
  have := regAt_τ j hc; rwa [pt_add] at this

theorem evR_τ' {β : ℂ} {n j : ℤ} {c : Kt} (hc : RegAt (pt β (n + j)) c) :
    evR (pt β n) (H1Skew.τ j c) = evR (pt β (n + j)) c := by
  have := evR_τ j hc; rwa [pt_add] at this

/-- All coefficients regular at `-(β+n)`, `n ≥ M`. -/
def Reg (β : ℂ) (M : ℤ) (f : H1Skew.SX) : Prop :=
  ∀ k, ∀ n ≥ M, RegAt (pt β n) (H1Skew.cf f k)

theorem Reg.mono {β : ℂ} {M M' : ℤ} {f : H1Skew.SX} (h : Reg β M f) (hM : M ≤ M') : Reg β M' f :=
  fun k n hn => h k n (by omega)

theorem Reg.add {β : ℂ} {M : ℤ} {f g : H1Skew.SX} (hf : Reg β M f) (hg : Reg β M g) :
    Reg β M (f + g) := fun k n hn => by rw [H1Skew.cf_add]; exact (hf k n hn).add (hg k n hn)

theorem Reg.sub {β : ℂ} {M : ℤ} {f g : H1Skew.SX} (hf : Reg β M f) (hg : Reg β M g) :
    Reg β M (f - g) := fun k n hn => by rw [H1Skew.cf_sub]; exact (hf k n hn).sub (hg k n hn)

theorem reg_ι0 (β : ℂ) (M : ℤ) (L : Rt) : Reg β M (ι0 L) := fun k n _ => by
  rw [cf_ι0]; exact regAt_poly _ _

theorem reg_mono_poly (β : ℂ) (M : ℤ) (k : ℤ) (p : ℂ[X]) :
    Reg β M (H1Skew.mono k (algebraMap ℂ[X] Kt p)) := fun i n _ => by
  rw [H1Skew.cf_mono]; split_ifs
  · exact regAt_poly _ _
  · exact regAt_zero _

theorem reg_one (β : ℂ) (M : ℤ) : Reg β M 1 := by
  have := reg_mono_poly β M 0 1
  rwa [map_one, H1Skew.mono_zero_one] at this

theorem reg_θX (β : ℂ) (M : ℤ) : Reg β M H1Skew.θX := reg_mono_poly β M 0 X

theorem Reg.mul {β : ℂ} {M s : ℤ} {f g : H1Skew.SX} (hg : Reg β M g) (hs : H1Skew.Low g s)
    (hf : Reg β (M + s) f) : Reg β M (f * g) := by
  intro k n hn
  rw [H1Skew.cf_mul_window (H1Skew.low_ord f) hs (Finset.Icc s (k - H1Skew.ord f))
    (fun j h1 h2 => Finset.mem_Icc.2 ⟨h1, by omega⟩)]
  refine RegAt.sum _ fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  exact (regAt_τ' (hf _ _ (by omega))).mul (hg j n hn)

/-! ## The action -/

/-- `f` acting on `T_{≥M}` (coefficients of `u` below `M` are ignored). -/
def rhoF (β : ℂ) (M : ℤ) (f : H1Skew.SX) (u : TV ℂ) (p : ℤ) : ℂ :=
  ∑ n ∈ Finset.Icc M (p - H1Skew.ord f), evR (pt β n) (H1Skew.cf f (p - n)) * cf u n

def rho (β : ℂ) (M : ℤ) (f : H1Skew.SX) : TV ℂ →ₗ[ℂ] TV ℂ where
  toFun u := mkT (rhoF β M f u) ⟨M + H1Skew.ord f, fun p hp => by
    by_contra h
    apply hp
    rw [rhoF, Finset.Icc_eq_empty (by simp at h; omega), Finset.sum_empty]⟩
  map_add' u v := by
    apply TV.ext; intro p
    show rhoF β M f (u + v) p = rhoF β M f u p + rhoF β M f v p
    simp only [cf_add, rhoF, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    apply TV.ext; intro p
    show rhoF β M f (c • u) p = c • rhoF β M f u p
    simp only [cf_smul, rhoF, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring

theorem cf_rho (β : ℂ) (M : ℤ) (f : H1Skew.SX) (u : TV ℂ) (p : ℤ) :
    cf (rho β M f u) p = rhoF β M f u p := rfl

/-- The window may be enlarged/shrunk to any lower bound `s` of the shifts. -/
theorem cf_rho_window (β : ℂ) (M : ℤ) {f : H1Skew.SX} {s : ℤ} (hs : H1Skew.Low f s) (u : TV ℂ)
    (p : ℤ) : cf (rho β M f u) p =
      ∑ n ∈ Finset.Icc M (p - s), evR (pt β n) (H1Skew.cf f (p - n)) * cf u n := by
  rw [cf_rho, rhoF]
  have hz : ∀ n, (p - n < H1Skew.ord f ∨ p - n < s) →
      evR (pt β n) (H1Skew.cf f (p - n)) * cf u n = 0 := by
    intro n hn
    rcases hn with hn | hn
    · rw [H1Skew.cf_lt_ord hn, evR_zero, zero_mul]
    · rw [hs _ hn, evR_zero, zero_mul]
  rw [← Finset.sum_subset (s₁ := Finset.Icc M (p - max s (H1Skew.ord f)))
      (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)
      (fun n hn hn' => hz n (by simp only [Finset.mem_Icc] at hn hn'; omega)),
    ← Finset.sum_subset (s₁ := Finset.Icc M (p - max s (H1Skew.ord f))) (s₂ := Finset.Icc M (p - s))
      (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)
      (fun n hn hn' => hz n (by simp only [Finset.mem_Icc] at hn hn'; omega))]

theorem ge_rho (β : ℂ) (M : ℤ) {f : H1Skew.SX} {s : ℤ} (hs : H1Skew.Low f s) (u : TV ℂ) :
    Ge (M + s) (rho β M f u) := fun p hp => by
  rw [cf_rho_window β M hs, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

theorem rho_sgl (β : ℂ) {M n : ℤ} (hn : M ≤ n) (f : H1Skew.SX) (c : ℂ) (p : ℤ) :
    cf (rho β M f (sgl n c)) p = evR (pt β n) (H1Skew.cf f (p - n)) * c := by
  rw [cf_rho_window β M (H1Skew.low_ord f)]
  by_cases hp : n ≤ p - H1Skew.ord f
  · rw [Finset.sum_eq_single n]
    · rw [cf_sgl, if_pos rfl]
    · intro b _ hb; rw [cf_sgl, if_neg hb, mul_zero]
    · intro h; exact absurd (Finset.mem_Icc.2 ⟨hn, hp⟩) h
  · rw [H1Skew.cf_lt_ord (by omega), evR_zero, zero_mul]
    exact Finset.sum_eq_zero fun b hb => by
      rw [cf_sgl, if_neg (by simp only [Finset.mem_Icc] at hb; omega), mul_zero]

/-- Only the part of `u` in `T_{≥M}` matters. -/
theorem rho_congr (β : ℂ) (M : ℤ) (f : H1Skew.SX) {u v : TV ℂ} (h : ∀ n ≥ M, cf u n = cf v n) :
    rho β M f u = rho β M f v := by
  apply TV.ext; intro p
  simp only [cf_rho, rhoF]
  refine Finset.sum_congr rfl fun n hn => by rw [h n (Finset.mem_Icc.1 hn).1]

/-- **Multiplicativity.** -/
theorem rho_mul (β : ℂ) {M s : ℤ} {f g : H1Skew.SX} (hg : Reg β M g) (hs : H1Skew.Low g s)
    (hf : Reg β (M + s) f) (u : TV ℂ) :
    rho β M (f * g) u = rho β (M + s) f (rho β M g u) := by
  apply TV.ext; intro p
  set sf := H1Skew.ord f
  have hfg : H1Skew.Low (f * g) (sf + s) := (H1Skew.low_ord f).mul hs
  rw [cf_rho_window β M hfg, cf_rho_window β (M + s) (H1Skew.low_ord f)]
  simp only [cf_rho_window β M hs, Finset.mul_sum]
  -- both sides as `Σ_{n} Σ_{i ∈ [n+s, p-sf]}` of `ev_i(f_{p-i}) ev_n(g_{i-n}) u_n`
  have hL : ∀ n ∈ Finset.Icc M (p - (sf + s)),
      evR (pt β n) (H1Skew.cf (f * g) (p - n)) * cf u n =
        ∑ i ∈ Finset.Icc (n + s) (p - sf),
          evR (pt β i) (H1Skew.cf f (p - i)) * (evR (pt β n) (H1Skew.cf g (i - n)) * cf u n) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [H1Skew.cf_mul_window (H1Skew.low_ord f) hs (Finset.Icc s (p - n - sf))
      (fun j h1 h2 => Finset.mem_Icc.2 ⟨h1, by omega⟩)]
    have hreg : ∀ j ∈ Finset.Icc s (p - n - sf), RegAt (pt β n) (H1Skew.term f g (p - n) j) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact (regAt_τ' (hf _ _ (by omega))).mul (hg j n hn.1)
    rw [evR_sum _ hreg, Finset.sum_mul]
    refine Finset.sum_nbij' (fun j => n + j) (fun i => i - n) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro j _; ring
    · intro i _; ring
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [H1Skew.term, evR_mul (regAt_τ' (hf _ _ (by omega))) (hg j n hn.1),
        evR_τ' (hf _ _ (by omega)), show p - n - j = p - (n + j) by ring,
        show n + j - n = j by ring]
      ring
  rw [Finset.sum_congr rfl hL]
  rw [Finset.sum_comm' (t' := Finset.Icc (M + s) (p - sf)) (s' := fun i => Finset.Icc M (i - s))]
  intro n i
  simp only [Finset.mem_Icc]
  omega

/-- **`rho` extends the action of `ℂ(t)[∂]`.** -/
theorem rho_ι0 (β : ℂ) {M : ℤ} (L : Rt) {u : TV ℂ} (hu : Ge M u) :
    rho β M (ι0 L) u = act (scalN β) L u := by
  by_cases hL : L = 0
  · subst hL
    apply TV.ext; intro p
    simp [cf_rho, rhoF, evR_zero]
  have hlow := HasLowestShift.lowerBd (Found.lowShift_spec hL)
  apply TV.ext; intro p
  have hs : H1Skew.Low (ι0 L) (lowShift L) := fun k hk => by
    rw [cf_ι0, shiftPoly_eq_zero_of_lt hlow hk, zero_comp, map_zero]
  rw [cf_rho_window β M hs, cf_act (scalN β) L u M (lowShift L) hu hlow]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [cf_ι0, evR_poly, eval_comp]
  have := lowC_scalN β L (p - n) n (cf u n)
  rw [lowC] at this
  rw [this]
  simp [pt]

theorem rho_θX_sgl (β : ℂ) {M n : ℤ} (hn : M ≤ n) (c : ℂ) :
    rho β M H1Skew.θX (sgl n c) = (-(β + n)) • sgl n c := by
  apply TV.ext; intro p
  rw [rho_sgl β hn, cf_smul, cf_sgl, H1Skew.θX, H1Skew.cf_mono]
  by_cases h : p = n
  · subst h; rw [if_pos (by ring), if_pos rfl, evR_poly, eval_X]; simp [pt]
  · rw [if_neg (by omega), if_neg h, evR_zero]; simp

/-! ## Regularity of inverses and of the conjugator -/

theorem low_zero_of_reg {β : ℂ} {M : ℤ} {f : H1Skew.SX} (hl : H1Skew.Low f 0)
    (h0 : evR (pt β M) (H1Skew.cf f 0) ≠ 0) : H1Skew.ord f = 0 ∧ f ≠ 0 := by
  have hc : H1Skew.cf f 0 ≠ 0 := fun h => h0 (by rw [h, evR_zero])
  exact ⟨H1Skew.ord_of_low hl hc, fun h => hc (by rw [h, H1Skew.cf_zero])⟩

/-- **Inverse.** -/
theorem Reg.inv {β : ℂ} {M : ℤ} {f : H1Skew.SX} (hf : Reg β M f) (hl : H1Skew.Low f 0)
    (h0 : ∀ n ≥ M, evR (pt β n) (H1Skew.cf f 0) ≠ 0) : Reg β M f⁻¹ ∧ H1Skew.Low f⁻¹ 0 := by
  obtain ⟨hord, hf0⟩ := low_zero_of_reg hl (h0 M le_rfl)
  set h := f⁻¹
  have hh0 : h ≠ 0 := inv_ne_zero hf0
  have hordh : H1Skew.ord h = 0 := by
    have := H1Skew.ord_mul hh0 hf0
    rw [inv_mul_cancel₀ hf0, H1Skew.ord_one, hord] at this; omega
  have hlh : H1Skew.Low h 0 := fun i hi => H1Skew.cf_lt_ord (by omega)
  refine ⟨?_, hlh⟩
  have key : ∀ m : ℕ, ∀ n ≥ M, RegAt (pt β n) (H1Skew.cf h m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro n hn
      have heq := congrArg (fun z => H1Skew.cf z m) (inv_mul_cancel₀ hf0)
      rw [H1Skew.cf_mul_window hlh hl (Finset.Icc 0 (m : ℤ))
        (fun j h1 h2 => Finset.mem_Icc.2 ⟨h1, by omega⟩),
        ← Finset.add_sum_Ioc_eq_sum_Icc (by omega), H1Skew.term, H1Skew.τ_zero, sub_zero] at heq
      have hc0 : H1Skew.cf f 0 ≠ 0 := fun h' => h0 n hn (by rw [h', evR_zero])
      have hsol : H1Skew.cf h m = (H1Skew.cf f 0)⁻¹ * (H1Skew.cf (1 : H1Skew.SX) m -
          ∑ j ∈ Finset.Ioc 0 (m : ℤ), H1Skew.term h f m j) := by
        rw [← heq]; field_simp; ring
      rw [hsol]
      refine ((hf 0 n hn).inv (h0 n hn)).mul ((?_ : RegAt _ _).sub (RegAt.sum _ fun j hj => ?_))
      · rw [H1Skew.cf_one]; split_ifs
        · exact regAt_one _
        · exact regAt_zero _
      · rw [Finset.mem_Ioc] at hj
        refine (regAt_τ' ?_).mul (hf j n hn)
        have := ih (m - j).toNat (by omega) (n + j) (by omega)
        rwa [show (((m - j).toNat : ℕ) : ℤ) = m - j by omega] at this
  intro k n hn
  by_cases hk : k < 0
  · rw [hlh k hk]; exact regAt_zero _
  · have := key k.toNat n hn
    rwa [show ((k.toNat : ℕ) : ℤ) = k by omega] at this

/-- **The conjugator of `ϑ C = C θ`.** -/
theorem Reg.of_eigen {β : ℂ} {M : ℤ} {ϑ C : H1Skew.SX} (hϑ : Reg β M ϑ) (hlϑ : H1Skew.Low ϑ 0)
    (hϑ0 : H1Skew.cf ϑ 0 = H1Skew.θK) (hC : H1Skew.Low (C - 1) 1)
    (heq : ϑ * C = C * H1Skew.θX) : Reg β M C := by
  have hlC : H1Skew.Low C 0 := fun i hi => by
    have := hC i (by omega)
    rwa [H1Skew.cf_sub, H1Skew.cf_one_ne (by omega), sub_zero] at this
  have hC0 : H1Skew.cf C 0 = 1 := by
    have := hC 0 (by omega)
    rw [H1Skew.cf_sub, H1Skew.cf_one_zero, sub_eq_zero] at this; exact this
  have key : ∀ m : ℕ, ∀ n ≥ M, RegAt (pt β n) (H1Skew.cf C m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro n hn
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [Nat.cast_zero, hC0]; exact regAt_one _
      have h1 := congrArg (fun z => H1Skew.cf z m) heq
      rw [H1Skew.cf_mul_window hlϑ hlC (Finset.Icc 0 (m : ℤ))
        (fun j h1 h2 => Finset.mem_Icc.2 ⟨h1, by omega⟩), H1Skew.θX, H1Skew.cf_mul_mono,
        H1Skew.τ_zero, sub_zero, ← Finset.sum_Ico_add_eq_sum_Icc (by omega : (0 : ℤ) ≤ m),
        H1Skew.term, sub_self, hϑ0, H1Skew.τ_X] at h1
      have hm' : ((m : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      have hsol : H1Skew.cf C m = algebraMap ℂ Kt ((m : ℤ) : ℂ)⁻¹ *
          ∑ j ∈ Finset.Ico 0 (m : ℤ), H1Skew.term ϑ C m j := by
        have hK : algebraMap ℂ Kt ((m : ℤ) : ℂ) ≠ 0 := by
          rw [Ne, map_eq_zero_iff _ (algebraMap ℂ Kt).injective]; exact hm'
        rw [map_inv₀, eq_inv_mul_iff_mul_eq₀ hK]
        linear_combination -h1
      rw [hsol]
      refine (regAt_const _ _).mul (RegAt.sum _ fun j hj => ?_)
      rw [Finset.mem_Ico] at hj
      refine (regAt_τ' (hϑ _ _ (by omega))).mul ?_
      have := ih j.toNat (by omega) n hn
      rwa [show ((j.toNat : ℕ) : ℤ) = j by omega] at this
  intro k n hn
  by_cases hk : k < 0
  · rw [hlC k hk]; exact regAt_zero _
  · have := key k.toNat n hn
    rwa [show ((k.toNat : ℕ) : ℤ) = k by omega] at this

end DC1.Indicial
