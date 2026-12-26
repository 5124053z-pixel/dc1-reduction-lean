import DC1.H1F.Infty
import DC1.H1F.Unram

/-!
# N5, step 2: unramifiedness of `R = A/B` from `hfin` and `hinf`

If `(A - cB)` had a double root at `r` (`c ≠ 0`), then near a point of `ℙ¹_x` where `t = r`
(`exists_point`), `z - c = (t - r)² H(t)/B(t)` vanishes to order `≥ 2`:
* at a finite point this contradicts `hfin` (`z' ≠ 0`);
* at `x = ∞`, `t - r = ψ_w(φ)` has order `≥ ord w`, so `ord w ≥ 2 ord w`.
-/

noncomputable section

namespace DC1.H1F

open DC1 DC1.HalfInt DC1.H1Band DC1.H1B Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

/-! ## Local evaluation of polynomials -/

theorem C_mem_ball0 (c : ℂ) : (HahnSeries.C c : LS) ∈ ballLS 0 := by
  rw [HahnSeries.C_apply]; exact single_mem_ballLS le_rfl c

/-- Values of polynomials in `t` near a point where `t = r`. -/
theorem poly_loc (φ : Kt →+* LS) (hφ : ∀ c : ℂ, φ (algebraMap ℂ Kt c) = HahnSeries.C c)
    {t : Kt} {r : ℂ} (hT : φ (t - algebraMap ℂ Kt r) ∈ ballLS 1) (g : ℂ[X]) :
    φ (aeval t g) ∈ ballLS 0 ∧ φ (aeval t g) - HahnSeries.C (g.eval r) ∈ ballLS 1 := by
  have hmul : ∀ (u v : LS) (a b : ℂ), u ∈ ballLS 0 → u - HahnSeries.C a ∈ ballLS 1 →
      v ∈ ballLS 0 → v - HahnSeries.C b ∈ ballLS 1 →
      u * v ∈ ballLS 0 ∧ u * v - HahnSeries.C (a * b) ∈ ballLS 1 := by
    intro u v a b hu hua hv hvb
    refine ⟨by simpa using mul_mem_ballLS hu hv, ?_⟩
    have e : u * v - HahnSeries.C (a * b) =
        (u - HahnSeries.C a) * v + HahnSeries.C a * (v - HahnSeries.C b) := by
      rw [map_mul]; ring
    rw [e]
    exact Submodule.add_mem _ (by simpa using mul_mem_ballLS hua hv)
      (by simpa using mul_mem_ballLS (C_mem_ball0 a) hvb)
  have hX : φ t ∈ ballLS 0 ∧ φ t - HahnSeries.C r ∈ ballLS 1 := by
    have e : φ t = φ (t - algebraMap ℂ Kt r) + HahnSeries.C r := by
      rw [map_sub, hφ]; ring
    refine ⟨?_, by rw [e]; simpa using hT⟩
    rw [e]; exact Submodule.add_mem _ (ballLS_mono (by norm_num) hT) (C_mem_ball0 r)
  induction g using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, hφ, eval_C, sub_self]
    exact ⟨C_mem_ball0 a, zero_mem_ballLS 1⟩
  | add p q hp hq =>
    rw [map_add, map_add, eval_add, map_add]
    refine ⟨Submodule.add_mem _ hp.1 hq.1, ?_⟩
    have e : φ (aeval t p) + φ (aeval t q) - (HahnSeries.C (p.eval r) + HahnSeries.C (q.eval r)) =
        (φ (aeval t p) - HahnSeries.C (p.eval r)) + (φ (aeval t q) - HahnSeries.C (q.eval r)) := by
      ring
    rw [e]; exact Submodule.add_mem _ hp.2 hq.2
  | monomial n a ih =>
    have := hmul _ _ _ _ ih.1 ih.2 hX.1 hX.2
    rw [pow_succ, ← mul_assoc, map_mul, map_mul, eval_mul, eval_X]
    rw [map_mul, aeval_X] at *
    exact this

theorem isU0_of_loc {u : LS} {a : ℂ} (ha : a ≠ 0) (h0 : u ∈ ballLS 0)
    (h1 : u - HahnSeries.C a ∈ ballLS 1) : IsU0 u := by
  refine ⟨h0, ?_⟩
  have := h1 0 (by norm_num)
  rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_eq_zero] at this
  rw [this]; exact ha

/-! ## A point of `ℙ¹_x` where `t = r` -/

theorem lser_trans_mem1 {p : ℂ[X]} {x₀ : ℂ} (hp : p.eval x₀ = 0) :
    lser (transK x₀ (ι p)) ∈ ballLS 1 := by
  intro m hm
  rw [transK_ι, lser_ι_coeff]
  split_ifs with h
  · rfl
  · have : m = 0 := by omega
    subst this
    rw [Int.natAbs_zero, coeff_zero_eq_eval_zero, eval_comp]; simpa using hp

theorem lser_trans_coeff0 (p : ℂ[X]) (x₀ : ℂ) : (lser (transK x₀ (ι p))).coeff 0 = p.eval x₀ := by
  rw [transK_ι, lser_ι_coeff, if_neg (lt_irrefl 0), Int.natAbs_zero, coeff_zero_eq_eval_zero,
    eval_comp]; simp

theorem exists_point {t : Kt} (ht : Transcendental ℂ t) (r : ℂ) :
    (∃ x₀ : ℂ, lser (transK x₀ (t - algebraMap ℂ Kt r)) ∈ ballLS 1) ∨
      Ψ (t - algebraMap ℂ Kt r) ∈ ballLS 1 := by
  set f := t - algebraMap ℂ Kt r with hf
  set N := (toRat f).num
  set D := (toRat f).denom
  have hD0 : D ≠ 0 := RatFunc.denom_ne_zero _
  have hfND : f = ι N / ι D := by
    apply toRat.injective
    rw [map_div₀, AlgEquiv.commutes, AlgEquiv.commutes]
    exact (RatFunc.num_div_denom _).symm
  have hιD : ι D ≠ 0 := Found.algebraMap_ne_zero hD0
  by_cases hroot : ∃ x₀, N.eval x₀ = 0
  · obtain ⟨x₀, hx₀⟩ := hroot
    left; refine ⟨x₀, ?_⟩
    have hDx : D.eval x₀ ≠ 0 := by
      intro hD
      obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom (toRat f)
      have := congrArg (eval x₀) huv
      rw [eval_add, eval_mul, eval_mul] at this
      change eval x₀ u * eval x₀ N + eval x₀ v * eval x₀ D = eval x₀ 1 at this
      rw [hx₀, hD, mul_zero, mul_zero, add_zero, eval_one] at this
      exact zero_ne_one this
    have hU : IsU0 (lser (transK x₀ (ι D))) := by
      refine ⟨by rw [transK_ι]; exact lser_ι_mem _, ?_⟩
      rw [lser_trans_coeff0]; exact hDx
    rw [hfND, map_div₀, map_div₀, div_eq_mul_inv]
    simpa using mul_mem_ballLS (lser_trans_mem1 hx₀) hU.inv.1
  · right
    push Not at hroot
    have hN0 : N.natDegree = 0 := by
      by_contra h
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root N (by
        rw [degree_eq_natDegree (fun h0 => h (by rw [h0, natDegree_zero]))]
        exact_mod_cast h)
      exact hroot x hx
    have hNc : N = C (N.coeff 0) := eq_C_of_natDegree_eq_zero hN0
    have ha : N.coeff 0 ≠ 0 := by
      intro h0; have := hroot 0; rw [hNc, h0, eval_C] at this; exact this rfl
    have hD1 : 1 ≤ D.natDegree := by
      by_contra h
      have hDc : D = C (D.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
      apply ht
      refine ⟨X - C (r + N.coeff 0 / D.coeff 0), X_sub_C_ne_zero _, ?_⟩
      have hd0 : D.coeff 0 ≠ 0 := by intro h0; rw [hDc, h0, map_zero] at hD0; exact hD0 rfl
      have hιC : ∀ u : ℂ, ι (C u) = algebraMap ℂ Kt u := fun u => by
        rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_eq]
      have hfc : f = algebraMap ℂ Kt (N.coeff 0 / D.coeff 0) := by
        rw [map_div₀, ← hιC, ← hιC, ← hNc, ← hDc]; exact hfND
      have ht' : t = f + algebraMap ℂ Kt r := by rw [hf]; ring
      rw [map_sub, aeval_X, aeval_C, ht', hfc, map_add]
      ring
    have hΨ : Ψ f * φinf D = HahnSeries.C (N.coeff 0) := by
      rw [hfND, map_div₀, Ψ_poly, Ψ_poly, div_mul_cancel₀ _ (ord_φinf hD0).1, hNc, φinf]
      simp
    have hf0 : Ψ f ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hΨ
      have := congrArg (fun u : LS => u.coeff 0) hΨ
      simp [HahnSeries.C_apply] at this; exact ha this.symm
    obtain ⟨hD0', hDo⟩ := ord_φinf hD0
    have ho := congrArg HahnSeries.order hΨ
    rw [ord_mul hf0 hD0', hDo, HahnSeries.order_C] at ho
    rw [mem_ballLS_iff hf0]
    omega

/-! ## Order of `ψ_w` -/

theorem order_psi {w : LS} (hw : w ∈ ballLS 1) (hw0 : w ≠ 0) {φ : LS} (hφ : φ ≠ 0) :
    (psi w hw hw0 φ).order = φ.order * w.order := by
  set k := φ.order
  set U := HahnSeries.single (-k) (1 : ℂ) * φ
  have hs0 : (HahnSeries.single (-k) (1 : ℂ) : LS) ≠ 0 := by simp
  have hU0 : U ≠ 0 := mul_ne_zero hs0 hφ
  have hUo : U.order = 0 := by
    rw [ord_mul hs0 hφ, HahnSeries.order_single one_ne_zero]; ring
  have hφU : φ = HahnSeries.single k (1 : ℂ) * U := by
    rw [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, one_mul]
    exact (one_mul φ).symm
  have hUU : IsU0 U := isU0_iff.mpr ⟨hU0, hUo⟩
  have hpU := isU0_psi hw hw0 hUU
  rw [hφU, map_mul, psi_single, map_one, one_mul, ord_mul (zpow_ne_zero _ hw0) hpU.ne_zero,
    order_zpow hw0, hpU.order, add_zero]

/-! ## The transfer -/

theorem unram_transfer {z : Kt} {F₀ : IntermediateField ℂ Kt}
    (hfin : ∀ x₀ : ℂ, IsU0 (lser (transK x₀ z)) → IsU0 (lser (transK x₀ (dKt z))))
    {w : LS} (hwz : w = Ψ z - HahnSeries.C ((Ψ z).coeff 0)) (hw : w ∈ ballLS 1) (hw0 : w ≠ 0)
    (hinf : ∀ f ∈ F₀, ∃ φ : LS, Ψ f = psi w hw hw0 φ) {t : Kt} (htF : t ∈ F₀)
    (ht : Transcendental ℂ t) {A B : ℂ[X]} (hAB : z * aeval t B = aeval t A) {r c : ℂ}
    (hc : c ≠ 0) (hBr : B.eval r ≠ 0) (hr : (A - C c * B).eval r = 0) :
    (derivative (A - C c * B)).eval r ≠ 0 := by
  intro hd
  set P := A - C c * B
  -- `P = (X - r)² H`
  obtain ⟨Q, hQ⟩ : X - C r ∣ P := dvd_iff_isRoot.mpr hr
  have hQr : Q.eval r = 0 := by
    rw [hQ, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at hd
    simpa using hd
  obtain ⟨H, hH⟩ : X - C r ∣ Q := dvd_iff_isRoot.mpr hQr
  have hPt : (z - algebraMap ℂ Kt c) * aeval t B =
      (t - algebraMap ℂ Kt r) ^ 2 * aeval t H := by
    have : aeval t P = (t - algebraMap ℂ Kt r) ^ 2 * aeval t H := by
      rw [hQ, hH]; simp only [map_mul, map_sub, aeval_X, aeval_C]; ring
    rw [← this]
    simp only [P, map_sub, map_mul, aeval_C, ← hAB]; ring
  have hBt : aeval t B ≠ 0 := by
    intro h0
    apply ht
    refine ⟨B, fun hB => ?_, h0⟩
    rw [hB, eval_zero] at hBr; exact hBr rfl
  -- the local identity
  have key : ∀ φ : Kt →+* LS, (∀ a : ℂ, φ (algebraMap ℂ Kt a) = HahnSeries.C a) →
      φ (t - algebraMap ℂ Kt r) ∈ ballLS 1 →
      φ z - HahnSeries.C c = φ (t - algebraMap ℂ Kt r) ^ 2 * (φ (aeval t H) * (φ (aeval t B))⁻¹) ∧
        φ (aeval t H) * (φ (aeval t B))⁻¹ ∈ ballLS 0 := by
    intro φ hφ hT
    obtain ⟨hB0, hB1⟩ := poly_loc φ hφ hT B
    have hBU := isU0_of_loc hBr hB0 hB1
    refine ⟨?_, by simpa using mul_mem_ballLS (poly_loc φ hφ hT H).1 hBU.inv.1⟩
    have h := congrArg φ hPt
    rw [map_mul, map_mul, map_sub, hφ, map_pow] at h
    rw [← mul_assoc, ← h, mul_assoc, mul_inv_cancel₀ hBU.ne_zero, mul_one]
  rcases exists_point ht r with ⟨x₀, hT⟩ | hT
  · -- finite point
    set φ : Kt →+* LS := lser.comp (transK x₀).toRingHom
    have hφ : ∀ a : ℂ, φ (algebraMap ℂ Kt a) = HahnSeries.C a := fun a => by
      simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        transK_algebraMap_C, lser_algebraMap_C]
    obtain ⟨e, hR⟩ := key φ hφ hT
    have h2 : φ z - HahnSeries.C c ∈ ballLS 2 := by
      rw [e]; convert mul_mem_ballLS (pow_mem_ballLS hT 2) hR using 2 <;> first | rfl | norm_num
    have hZ : IsU0 (φ z) := by
      refine isU0_of_loc hc ?_ (ballLS_mono (by norm_num) h2)
      have : φ z = (φ z - HahnSeries.C c) + HahnSeries.C c := by ring
      rw [this]; exact Submodule.add_mem _ (ballLS_mono (by norm_num) h2) (C_mem_ball0 c)
    have hD := hfin x₀ hZ
    have hd' : lser (transK x₀ (dKt z)) = dLS (φ z - HahnSeries.C c) := by
      rw [map_sub, dLS_C, sub_zero]
      simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [← dKt_transK, lser_dKt]
    have := dLS_mem_ballLS h2 0 (by norm_num)
    rw [← hd'] at this
    exact hD.2 this
  · -- `x = ∞`
    have hφ : ∀ a : ℂ, Ψ (algebraMap ℂ Kt a) = HahnSeries.C a := fun a => by
      rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_eq, Ψ_poly, φinf,
        coe_eval₂RingHom, eval₂_C]
    obtain ⟨e, hR⟩ := key Ψ hφ hT
    have h2 : Ψ z - HahnSeries.C c ∈ ballLS 2 := by
      rw [e]; convert mul_mem_ballLS (pow_mem_ballLS hT 2) hR using 2 <;> first | rfl | norm_num
    have hc0 : (Ψ z).coeff 0 = c := by
      have := h2 0 (by norm_num)
      rwa [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same,
        sub_eq_zero] at this
    rw [hc0] at hwz
    obtain ⟨φt, hφt⟩ := hinf t htF
    set T := Ψ (t - algebraMap ℂ Kt r)
    have hT0 : T ≠ 0 := by
      intro h0
      have : t - algebraMap ℂ Kt r = 0 := (map_eq_zero Ψ).mp h0
      apply ht
      exact ⟨X - C r, X_sub_C_ne_zero r, by rw [map_sub, aeval_X, aeval_C]; exact this⟩
    have hTpsi : T = psi w hw hw0 (φt - HahnSeries.C r) := by
      rw [map_sub, psi_C, ← hφt]; simp only [T, map_sub, hφ]
    have hφ1 : φt - HahnSeries.C r ≠ 0 := by
      intro h0; rw [h0, map_zero] at hTpsi; exact hT0 hTpsi
    have hwo : 1 ≤ w.order := (mem_ballLS_iff hw0).mp hw
    have hTo : 1 ≤ T.order := (mem_ballLS_iff hT0).mp hT
    rw [hTpsi, order_psi hw hw0 hφ1] at hTo
    have hk : 1 ≤ (φt - HahnSeries.C r).order := by
      by_contra h
      push Not at h
      nlinarith
    have hTN : T ∈ ballLS w.order := by
      rw [mem_ballLS_iff hT0, hTpsi, order_psi hw hw0 hφ1]
      nlinarith
    have hwe : w = T ^ 2 * (Ψ (aeval t H) * (Ψ (aeval t B))⁻¹) := by rw [hwz, e]
    have hw2 : w ∈ ballLS (2 * w.order) := by
      have := mul_mem_ballLS (mul_mem_ballLS hTN hTN) hR
      rw [← pow_two, ← hwe, add_zero] at this
      rwa [two_mul]
    have := (mem_ballLS_iff hw0).mp hw2
    omega

theorem transcendental_inv {s : Kt} (hs : Transcendental ℂ s) : Transcendental ℂ s⁻¹ := by
  rintro ⟨p, hp, h⟩
  apply hs
  have hs0 : s ≠ 0 := fun h0 => hs ⟨X, X_ne_zero, by rw [aeval_X, h0]⟩
  letI : Invertible s⁻¹ := invertibleOfNonzero (inv_ne_zero hs0)
  refine ⟨reflect p.natDegree p, ?_, ?_⟩
  · intro h0
    have := congrArg (coeff · 0) h0
    simp only [coeff_reflect, revAt_zero, coeff_zero] at this
    exact hp (leadingCoeff_eq_zero.mp this)
  · have e := eval₂_reflect_mul_pow (algebraMap ℂ Kt) s⁻¹ p.natDegree p le_rfl
    rw [invOf_eq_inv, inv_inv, ← aeval_def, ← aeval_def, h] at e
    exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ (inv_ne_zero hs0))

theorem unram_infty {z : Kt} {F₀ : IntermediateField ℂ Kt}
    (hfin : ∀ x₀ : ℂ, IsU0 (lser (transK x₀ z)) → IsU0 (lser (transK x₀ (dKt z))))
    {w : LS} (hwz : w = Ψ z - HahnSeries.C ((Ψ z).coeff 0)) (hw : w ∈ ballLS 1) (hw0 : w ≠ 0)
    (hinf : ∀ f ∈ F₀, ∃ φ : LS, Ψ f = psi w hw hw0 φ) {s : Kt} (hsF : s ∈ F₀)
    (hs : Transcendental ℂ s) {A B : ℂ[X]} (hB0 : B ≠ 0) (hAB : z * aeval s B = aeval s A)
    (hdeg : A.natDegree = B.natDegree) (hn : 1 ≤ A.natDegree) :
    (A - C (A.leadingCoeff / B.leadingCoeff) * B).natDegree + 1 = A.natDegree := by
  set n := A.natDegree with hn_def
  have hs0 : s ≠ 0 := fun h0 => hs ⟨X, X_ne_zero, by rw [aeval_X, h0]⟩
  letI : Invertible s := invertibleOfNonzero hs0
  have ht := transcendental_inv hs
  have htF : s⁻¹ ∈ F₀ := F₀.inv_mem hsF
  have hrefl : ∀ P : ℂ[X], P.natDegree ≤ n → aeval s⁻¹ (reflect n P) * s ^ n = aeval s P :=
    fun P hP => by
      have e := eval₂_reflect_mul_pow (algebraMap ℂ Kt) s n P hP
      rwa [invOf_eq_inv, ← aeval_def, ← aeval_def] at e
  have hAB' : z * aeval s⁻¹ (reflect n B) = aeval s⁻¹ (reflect n A) := by
    apply mul_right_cancel₀ (pow_ne_zero n hs0)
    rw [mul_assoc, hrefl B hdeg.symm.le, hrefl A le_rfl, hAB]
  have hlA : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h => by
    rw [h, natDegree_zero] at hn_def; omega)
  have hlB : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB0
  set c := A.leadingCoeff / B.leadingCoeff
  have hc : c ≠ 0 := div_ne_zero hlA hlB
  have hAn : A.coeff n = A.leadingCoeff := rfl
  have hBn : B.coeff n = B.leadingCoeff := by rw [hdeg]; rfl
  have hB0' : (reflect n B).eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero, hBn]; exact hlB
  have hr0 : (reflect n A - C c * reflect n B).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_sub, coeff_C_mul, coeff_reflect, coeff_reflect, revAt_zero,
      hAn, hBn, div_mul_cancel₀ _ hlB, sub_self]
  have hU := unram_transfer hfin hwz hw hw0 hinf htF ht hAB' hc hB0' hr0
  rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_sub, coeff_C_mul, coeff_reflect,
    coeff_reflect, revAt_le hn] at hU
  have hcoef : (A - C c * B).coeff (n - 1) ≠ 0 := by
    rw [coeff_sub, coeff_C_mul]; intro h; apply hU; rw [h]; simp
  have hle : (A - C c * B).natDegree ≤ n - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_sub, coeff_C_mul]
    rcases (show N = n ∨ n < N by
      have : (n - 1 : ℕ) < N := by exact_mod_cast hN
      omega) with h | h
    · rw [h, hAn, hBn, div_mul_cancel₀ _ hlB, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_natDegree_lt (hdeg ▸ h), mul_zero,
        sub_zero]
  have hge := le_natDegree_of_ne_zero hcoef
  omega

end DC1.H1F
