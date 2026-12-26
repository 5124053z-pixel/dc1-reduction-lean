import DC1.H1C.Local
import DC1.H1B.K1

/-!
# Local lattices: at a point of the `x`-line, gauge by `u^k · unit`, pull-back to the `z`-line

* `lattice_at` : from `s ℂ[x] ⊂ W ⊂ q⁻¹ ℂ[x]` (`W` stable under `P, Q`), a lattice at every `r ∈ ℂ`
  stable under `transR r P, transR r Q`, equal to `ℂ[[u]]` if `s(r) q(r) ≠ 0` (K1 of the paper).
* `gauge_lattice` : if `ν` has at `r` at most a simple pole with residue `k ∈ ℤ`, the lattice `h⁻¹ L`
  (`h = u^k E`, `h' = ν h`) is stable under the gauged operators (`ℂ[[u]]` stays `ℂ[[u]]` if `k = 0`).
* `zPull_gaugeR` : `z^*(gaugeR φ P) = gaugeR (z' · φ(z)) (z^* P)`.
-/

noncomputable section

namespace DC1.H1C

open DC1 DC1.HalfInt DC1.H1Band DC1.H1B AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity
  OreLocalization Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

/-! ## Orders of polynomials -/

theorem lser_ι_order_le {p : ℂ[X]} (hp : p ≠ 0) : (lser (ι p)).order ≤ p.natDegree := by
  apply HahnSeries.order_le_of_coeff_ne_zero
  rw [lser_ι_coeff, if_neg (by omega), Int.natAbs_natCast]
  exact leadingCoeff_ne_zero.2 hp

theorem lser_ι_ne_zero {p : ℂ[X]} (hp : p ≠ 0) : lser (ι p) ≠ 0 :=
  (_root_.map_ne_zero lser).2 (Found.algebraMap_ne_zero hp)

theorem isU0_lser_ι {p : ℂ[X]} (hp : p.eval 0 ≠ 0) : IsU0 (lser (ι p)) :=
  ⟨lser_ι_mem p, by rw [lser_ι_coeff_zero]; exact hp⟩

theorem comp_ne_zero' {p : ℂ[X]} (hp : p ≠ 0) (r : ℂ) : p.comp (X + C r) ≠ 0 := by
  intro h
  have := congrArg (fun f => f.comp (X - C r)) h
  simp only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, zero_comp] at this
  exact hp this

theorem natDegree_comp_shift (p : ℂ[X]) (r : ℂ) : (p.comp (X + C r)).natDegree = p.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

theorem eval_zero_comp_shift (p : ℂ[X]) (r : ℂ) : (p.comp (X + C r)).eval 0 = p.eval r := by
  rw [eval_comp]; simp

/-- `x ∈ ballLS 0`, `y ≠ 0` of order `k`: `x * y ∈ ballLS 0 → x ∈ ballLS (-k)`. -/
theorem mem_ball_of_mul {x y : LS} (hy : y ≠ 0) {B : ℤ} (hyo : y.order ≤ B)
    (h : x * y ∈ ballLS 0) : x ∈ ballLS (-B) := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_mem_ballLS _
  rw [mem_ballLS_iff hx]
  have := (mem_ballLS_iff (mul_ne_zero hx hy)).1 h
  rw [HahnSeries.order_mul hx hy] at this
  omega

/-! ## Lattices at a point from `W` -/

section Lat

variable (W : Submodule ℂ Kt) (s q : ℂ[X]) (hs0 : s ≠ 0) (hq0 : q ≠ 0)
  (hs : ∀ p : ℂ[X], ι (s * p) ∈ W) (hq : ∀ w ∈ W, ι q * w ∈ (algebraMap ℂ[X] Kt).range)

/-- The translate `τ_r W`. -/
def transW (r : ℂ) : Submodule ℂ Kt := W.map
  { toFun := transK r
    map_add' := map_add _
    map_smul' := fun c f => by
      rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, transK_algebraMap_C] }

theorem mem_transW {r : ℂ} {g : Kt} : g ∈ transW W r ↔ ∃ w ∈ W, transK r w = g := Iff.rfl

include hq0 hq in
theorem transW_bdd (r : ℂ) {B : ℤ} (hB : (q.natDegree : ℤ) ≤ B) :
    ∀ g ∈ transW W r, lser g ∈ ballLS (-B) := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨p, hp⟩ := hq w hw
  have hq' := comp_ne_zero' hq0 r
  refine ballLS_mono (by omega) (mem_ball_of_mul (B := (q.natDegree : ℤ)) (y := lser (ι (q.comp (X + C r)))) (lser_ι_ne_zero hq')
    (by have := lser_ι_order_le hq'; rw [natDegree_comp_shift] at this; exact this) ?_)
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [← map_mul, ← transK_ι, ← map_mul, mul_comm, ← hp, transK_ι]
  exact lser_ι_mem _

include hq0 hq in
theorem transW_reg (r : ℂ) (hqr : q.eval r ≠ 0) : ∀ g ∈ transW W r, lser g ∈ ballLS 0 := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨p, hp⟩ := hq w hw
  have hu := isU0_lser_ι (p := q.comp (X + C r)) (by rw [eval_zero_comp_shift]; exact hqr)
  have e : lser (transK r w) = (lser (ι (q.comp (X + C r))))⁻¹ * lser (ι (p.comp (X + C r))) := by
    rw [← transK_ι, ← transK_ι, ← map_inv₀, ← map_mul, ← map_inv₀, ← map_mul, hp, ← mul_assoc,
      inv_mul_cancel₀ (Found.algebraMap_ne_zero hq0), one_mul]
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [e]
  have := mul_mem_ballLS hu.inv.1 (lser_ι_mem (p.comp (X + C r)))
  rwa [add_zero] at this

include hs0 hs in
theorem transW_large (r : ℂ) {K : ℤ} (hK : (s.natDegree : ℤ) ≤ K) :
    ∀ k ≥ K, ∃ g ∈ transW W r, g ≠ 0 ∧ ord0 g = k := by
  intro k hk
  have hs' := comp_ne_zero' hs0 r
  set o := (lser (ι (s.comp (X + C r)))).order
  have ho : o ≤ s.natDegree := by
    have := lser_ι_order_le hs'; rwa [natDegree_comp_shift] at this
  have ho0 : 0 ≤ o := (mem_ballLS_iff (lser_ι_ne_zero hs')).1 (lser_ι_mem _)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k = o + m := ⟨(k - o).toNat, by omega⟩
  refine ⟨transK r (ι (s * (X - C r) ^ m)), ⟨_, hs _, rfl⟩, ?_, ?_⟩
  · exact (transK r).map_ne_zero_iff.2 (Found.algebraMap_ne_zero
      (mul_ne_zero hs0 (pow_ne_zero _ (X_sub_C_ne_zero r))))
  · show (lser _).order = k
    rw [transK_ι, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right, map_mul,
      map_mul, map_pow, map_pow, lser_X, HahnSeries.order_mul (lser_ι_ne_zero hs') (by simp), hm]
    simp [o]

include hs0 hs in
theorem transW_large0 (r : ℂ) (hsr : s.eval r ≠ 0) :
    ∀ k ≥ (0 : ℤ), ∃ g ∈ transW W r, g ≠ 0 ∧ ord0 g = k := by
  intro k hk
  have hs' := comp_ne_zero' hs0 r
  have ho : (lser (ι (s.comp (X + C r)))).order = 0 :=
    (isU0_lser_ι (by rw [eval_zero_comp_shift]; exact hsr)).order
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, by omega⟩
  refine ⟨transK r (ι (s * (X - C r) ^ m)), ⟨_, hs _, rfl⟩, ?_, ?_⟩
  · exact (transK r).map_ne_zero_iff.2 (Found.algebraMap_ne_zero
      (mul_ne_zero hs0 (pow_ne_zero _ (X_sub_C_ne_zero r))))
  · show (lser _).order = m
    rw [transK_ι, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right, map_mul,
      map_mul, map_pow, map_pow, lser_X, HahnSeries.order_mul (lser_ι_ne_zero hs') (by simp), ho]
    simp

theorem transW_stable {P : Rt} (hP : ∀ w ∈ W, act P w ∈ W) (r : ℂ) :
    ∀ g ∈ transW W r, act (transR r P) g ∈ transW W r := by
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨act P w, hP w hw, by simp only [LinearMap.coe_mk, AddHom.coe_mk]; exact transK_act r P w⟩

include hs0 hq0 hs hq in
/-- **K1 at a point**: the closure of `W` at `r` is a stable lattice, `ℂ[[u]]` off the support. -/
theorem lattice_at (P Q : Rt) (hP : ∀ w ∈ W, act P w ∈ W) (hQ : ∀ w ∈ W, act Q w ∈ W) (r : ℂ) :
    ∃ (L : Submodule ℂ LS) (M : ℕ), ballLS M ≤ L ∧ L ≤ ballLS (-(M : ℤ)) ∧
      (∀ u ∈ L, actL (transR r P) u ∈ L) ∧ (∀ u ∈ L, actL (transR r Q) u ∈ L) ∧
      (s.eval r ≠ 0 → q.eval r ≠ 0 → L = ballLS 0) := by
  by_cases hgen : s.eval r ≠ 0 ∧ q.eval r ≠ 0
  · -- `ℂ[[u]]` is stable
    have stab : ∀ R : Rt, (∀ w ∈ W, act R w ∈ W) → ∀ u ∈ ballLS 0, actL (transR r R) u ∈ ballLS 0 := by
      intro R hR u hu
      obtain ⟨s₁, hs₁⟩ := Indicial.exists_lowerBd (transR r R)
      have hd := ball_le_map_sup (transW_large0 W s hs0 hs r hgen.1) (max 0 (-s₁))
        (max 0 (-s₁)).toNat 0 le_rfl (by omega) hu
      obtain ⟨y, hy, t, ht, rfl⟩ := Submodule.mem_sup.1 hd
      obtain ⟨g, hg, rfl⟩ := hy
      rw [map_add]
      refine Submodule.add_mem _ ?_ (ballLS_mono (by omega) (actL_ball hs₁ ht))
      show actL _ (lser g) ∈ _
      rw [← lser_act]
      exact transW_reg W q hq0 hq r hgen.2 _ (transW_stable W hR r g hg)
    refine ⟨ballLS 0, 0, le_rfl, by simp, stab P hP, stab Q hQ, fun _ _ => rfl⟩
  · obtain ⟨L, M, h1, h2, h3, h4⟩ := lattice_of_W (transW W r) (B := -(q.natDegree : ℤ))
      (K := s.natDegree) (fun g hg n hn => transW_bdd W q hq0 hq r (B := q.natDegree) le_rfl g hg n hn)
      (transW_large W s hs0 hs r le_rfl) (transR r P) (transR r Q)
      (transW_stable W hP r) (transW_stable W hQ r)
    exact ⟨L, M, h1, h2, h3, h4, fun a b => absurd ⟨a, b⟩ hgen⟩

end Lat

/-! ## Gauge by `u^k · unit` -/

/-- If `ν` has at `r` at most a simple pole with residue `k ∈ ℤ`, a stable lattice `L` of `P` gives
the stable lattice `h⁻¹ L` of `gaugeR ν P`, where `h = u^k E`, `dLS h = ν h`. -/
theorem gauge_lattice (r : ℂ) (ν : Kt) (k : ℤ)
    (hν : lser (transK r ν) - HahnSeries.single (-1) (k : ℂ) ∈ ballLS 0)
    (P Q : Rt) (L : Submodule ℂ LS) (M : ℕ) (h1 : ballLS M ≤ L) (h2 : L ≤ ballLS (-(M : ℤ)))
    (hP : ∀ u ∈ L, actL (transR r P) u ∈ L) (hQ : ∀ u ∈ L, actL (transR r Q) u ∈ L) :
    ∃ (L' : Submodule ℂ LS) (M' : ℕ), ballLS M' ≤ L' ∧ L' ≤ ballLS (-(M' : ℤ)) ∧
      (∀ u ∈ L', actL (transR r (gaugeR ν P)) u ∈ L') ∧
      (∀ u ∈ L', actL (transR r (gaugeR ν Q)) u ∈ L') ∧
      (k = 0 → L = ballLS 0 → L' = ballLS 0) := by
  obtain ⟨E, hE0, hE1, hEd⟩ := exists_exp hν
  have hEu : IsU0 E := ⟨hE0, by rw [hE1]; exact one_ne_zero⟩
  set h : LS := HahnSeries.single k 1 * E
  have hs0 : (HahnSeries.single k (1 : ℂ) : LS) ≠ 0 := by simp
  have hh0 : h ≠ 0 := mul_ne_zero hs0 hEu.ne_zero
  have hhd : dLS h = lser (transK r ν) * h := by
    simp only [h]
    rw [dLS_mul, dLS_single, hEd]
    have : (HahnSeries.single (k - 1) ((k : ℂ) * 1) : LS) =
        HahnSeries.single (-1) (k : ℂ) * HahnSeries.single k 1 := by
      rw [HahnSeries.single_mul_single, show (-1 : ℤ) + k = k - 1 by ring, mul_one]
    rw [this]; ring
  have hhk : h ∈ ballLS k := by
    have := mul_mem_ballLS (single_mem_ballLS (le_refl k) 1) hE0; rwa [add_zero] at this
  have hinv : h⁻¹ ∈ ballLS (-k) := by
    have e : h⁻¹ = HahnSeries.single (-k) 1 * E⁻¹ := by
      simp only [h]
      rw [mul_inv]
      congr 1
      rw [inv_eq_of_mul_eq_one_left]
      rw [HahnSeries.single_mul_single]; simp
    rw [e]
    have := mul_mem_ballLS (single_mem_ballLS (le_refl (-k)) 1) hEu.inv.1; rwa [add_zero] at this
  let L' : Submodule ℂ LS := L.comap (mulLS h)
  have hmem : ∀ u, u ∈ L' ↔ h * u ∈ L := fun u => Iff.rfl
  have stab : ∀ R : Rt, (∀ u ∈ L, actL (transR r R) u ∈ L) →
      ∀ u ∈ L', actL (transR r (gaugeR ν R)) u ∈ L' := by
    intro R hR u hu
    rw [hmem] at hu ⊢
    have e : u = h⁻¹ * (h * u) := by rw [← mul_assoc, inv_mul_cancel₀ hh0, one_mul]
    rw [e, actL_gauge r ν hh0 hhd R, ← mul_assoc, mul_inv_cancel₀ hh0, one_mul]
    exact hR _ hu
  refine ⟨L', M + k.natAbs, fun u hu => ?_, fun u hu => ?_, stab P hP, stab Q hQ, ?_⟩
  · rw [hmem]
    apply h1
    have := mul_mem_ballLS hhk hu
    exact ballLS_mono (by omega) this
  · rw [hmem] at hu
    have e : u = h⁻¹ * (h * u) := by rw [← mul_assoc, inv_mul_cancel₀ hh0, one_mul]
    rw [e]
    have := mul_mem_ballLS hinv (h2 hu)
    exact ballLS_mono (by omega) this
  · rintro rfl rfl
    ext u
    rw [hmem]
    have hh : h = E := by simp [h]
    rw [hh]
    constructor
    · intro hu
      have e : u = E⁻¹ * (E * u) := by rw [← mul_assoc, inv_mul_cancel₀ hEu.ne_zero, one_mul]
      rw [e]; have := mul_mem_ballLS hEu.inv.1 hu; rwa [add_zero] at this
    · intro hu; have := mul_mem_ballLS hE0 hu; rwa [add_zero] at this

/-! ## Pull-back and gauge -/

theorem zPull_gaugeR {z : Kt} (hz : dKt z ≠ 0) (φ : Kt) (P : Rt) :
    zPull z hz (gaugeR φ P) = gaugeR (dKt z * compK z hz φ) (zPull z hz P) := by
  have := congrArg (fun F : Rt →+* Rt => F P)
    (Rt_hom_ext (f := (zPull z hz).comp (gaugeR φ))
      (g := (gaugeR (dKt z * compK z hz φ)).comp (zPull z hz)) ?_ ?_)
  · exact this
  · intro c
    simp only [RingHom.comp_apply]
    rw [gaugeR_ncR, zPull_ncR, gaugeR_ncR]
  · simp only [RingHom.comp_apply]
    rw [gaugeR_dR, map_add, zPull_dR, zPull_ncR, map_mul, gaugeR_ncR, gaugeR_dR, mul_add, ← map_mul]
    congr 2
    field_simp

end DC1.H1C
