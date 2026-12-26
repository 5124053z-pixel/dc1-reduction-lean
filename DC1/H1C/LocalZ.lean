import DC1.H1C.LocalLat
import DC1.H1C.Core
import DC1.H1B.ChangeVar
import DC1.H1B.K5

/-!
# Lattices on the `z`-line at the points `z_* ≠ 0` (step "lattices at `z_* ≠ 0`" of `C:thm:onerootdesc`)

`z = zK c e = (x - c)^{-e}`. For `g₀ ≠ c`, `z - z(g₀)` is a local coordinate at `g₀` (`eta_zK`), and
lattices at `g₀` for `z^* P` pull back to lattices at `z(g₀)` for `P` (`zlattice`).

* `Wsp_sandwich` : `s ℂ[x] ⊂ W ⊂ q⁻¹ ℂ[x]` for `W = Wsp I` of a realised element (C:lem:W(1)).
* `localLattices_of_renorm` : if the total `x`-side gauge `μ + z'·φ(z)` has at every `g₀ ≠ c` over
  `z(g₀) ∉ Z` at most a simple pole with integer residue (and is regular off a finite set), and stable
  lattices of `gaugeR φ Tz`, `gaugeR φ Vz` are given at the points of `Z ∋ 0`, then
  `LocalLattices (gaugeR φ Tz) (gaugeR φ Vz)`.
-/

noncomputable section

namespace DC1.H1C

open DC1 DC1.HalfInt DC1.H1Band DC1.H1B AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity
  OreLocalization Polynomial
open scoped nonZeroDivisors

local notation "ι" => algebraMap ℂ[X] Kt

/-! ## Pull-backs: identity and translation -/

theorem dKt_X_one : dKt (ι X ^ 1) ≠ 0 := by
  rw [pow_one, dKt_poly, derivative_X, map_one]; exact one_ne_zero

theorem compK_X_one (hx : dKt (ι X ^ 1) ≠ 0) (f : Kt) : compK (ι X ^ 1) hx f = f := by
  have key : ((compK (ι X ^ 1) hx : Kt →ₐ[ℂ] Kt) : Kt →+* Kt) = RingHom.id Kt := by
    apply IsLocalization.ringHom_ext ℂ[X]⁰
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact (compK (ι X ^ 1) hx).commutes a
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      show compK (ι X ^ 1) hx (ι X) = ι X
      rw [compK_X, pow_one]
  exact congrArg (fun F : Kt →+* Kt => F f) key

theorem zPull_X_one (hx : dKt (ι X ^ 1) ≠ 0) (P : Rt) : zPull (ι X ^ 1) hx P = P := by
  have := congrArg (fun F : Rt →+* Rt => F P) (Rt_hom_ext (f := zPull (ι X ^ 1) hx)
    (g := RingHom.id Rt) (fun c => by rw [zPull_ncR, compK_X_one, RingHom.id_apply]) (by
      rw [zPull_dR, RingHom.id_apply, pow_one, dKt_poly, derivative_X, map_one, inv_one, map_one,
        one_mul]))
  exact this

theorem dKt_sub_const (z : Kt) (w : ℂ) : dKt (z - algebraMap ℂ Kt w) = dKt z := by
  rw [map_sub, dKt_const, sub_zero]

theorem compK_shift {z : Kt} (hz : dKt z ≠ 0) (w : ℂ) (hz' : dKt (z - algebraMap ℂ Kt w) ≠ 0)
    (f : Kt) : compK (z - algebraMap ℂ Kt w) hz' (transK w f) = compK z hz f := by
  have key : ((compK (z - algebraMap ℂ Kt w) hz' : Kt →ₐ[ℂ] Kt) : Kt →+* Kt).comp
      (transK w : Kt →+* Kt) = ((compK z hz : Kt →ₐ[ℂ] Kt) : Kt →+* Kt) := by
    apply IsLocalization.ringHom_ext ℂ[X]⁰
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      show compK _ hz' (transK w (algebraMap ℂ Kt a)) = compK z hz (algebraMap ℂ Kt a)
      rw [transK_algebraMap_C, AlgHom.commutes, AlgHom.commutes]
    · simp only [RingHom.comp_apply]
      show compK _ hz' (transK w (ι X)) = compK z hz (ι X)
      rw [transK_ι, X_comp, map_add, map_add, compK_X, compK_X, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply, AlgHom.commutes, sub_add_cancel]
  exact congrArg (fun F : Kt →+* Kt => F f) key

theorem zPull_shift {z : Kt} (hz : dKt z ≠ 0) (w : ℂ) (hz' : dKt (z - algebraMap ℂ Kt w) ≠ 0)
    (P : Rt) : zPull (z - algebraMap ℂ Kt w) hz' (transR w P) = zPull z hz P := by
  have := congrArg (fun F : Rt →+* Rt => F P)
    (Rt_hom_ext (f := (zPull (z - algebraMap ℂ Kt w) hz').comp (transR w)) (g := zPull z hz)
      (fun c => by
        simp only [RingHom.comp_apply]
        rw [transR_ncR, zPull_ncR, zPull_ncR, compK_shift hz])
      (by simp only [RingHom.comp_apply]; rw [transR_dR, zPull_dR, zPull_dR, dKt_sub_const]))
  exact this

/-! ## The local coordinate `z - z(g₀)` at `g₀ ≠ c` -/

theorem transK_zK (c g₀ : ℂ) (e : ℕ) :
    transK g₀ (zK c e) = (ι ((X + C (g₀ - c)) ^ e))⁻¹ := by
  rw [zK, uK, map_inv₀, map_pow, transK_ι, map_pow]
  congr 2
  simp only [sub_comp, X_comp, C_comp]
  rw [add_sub_assoc, ← C_sub]

theorem eta_zK (c g₀ : ℂ) {e : ℕ} (he : 0 < e) (hg : g₀ ≠ c) :
    lser (transK g₀ (zK c e - algebraMap ℂ Kt (((g₀ - c) ^ e)⁻¹))) ∈ ballLS 1 ∧
      (lser (transK g₀ (zK c e - algebraMap ℂ Kt (((g₀ - c) ^ e)⁻¹)))).coeff 1 ≠ 0 := by
  set d := g₀ - c
  have hd : d ≠ 0 := sub_ne_zero.2 hg
  set p : ℂ[X] := (X + C d) ^ e
  have hp0 : p.eval 0 = d ^ e := by simp [p]
  have hpu : IsU0 (lser (ι p)) := isU0_lser_ι (by rw [hp0]; exact pow_ne_zero _ hd)
  set f : ℂ[X] := 1 - C ((d ^ e)⁻¹) * p
  have hf0 : f.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]; simp only [f, eval_sub, eval_one, eval_mul, eval_C, hp0]
    rw [inv_mul_cancel₀ (pow_ne_zero _ hd), sub_self]
  have hf1 : f.coeff 1 = -((d ^ e)⁻¹ * (e * d ^ (e - 1))) := by
    simp only [f, coeff_sub, coeff_one, coeff_C_mul, p, coeff_X_add_C_pow]
    rw [if_neg (by norm_num), Nat.choose_one_right, zero_sub]
    ring
  have hp0' : (ι p) ≠ 0 := Found.algebraMap_ne_zero (pow_ne_zero _ (X_add_C_ne_zero d))
  have heqK : transK g₀ (zK c e - algebraMap ℂ Kt ((d ^ e)⁻¹)) = ι f * (ι p)⁻¹ := by
    rw [map_sub, transK_algebraMap_C, transK_zK, show ((X + C (g₀ - c)) ^ e : ℂ[X]) = p from rfl]
    have hf : ι f = 1 - algebraMap ℂ Kt ((d ^ e)⁻¹) * ι p := by
      simp only [f]
      rw [map_sub, map_one, map_mul, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt]
    rw [hf]
    field_simp
  have heq : lser (transK g₀ (zK c e - algebraMap ℂ Kt ((d ^ e)⁻¹))) =
      lser (ι f) * (lser (ι p))⁻¹ := by
    rw [heqK, map_mul, map_inv₀]
  have hfb : lser (ι f) ∈ ballLS 1 := by
    obtain ⟨f', hf'⟩ : X ∣ f := X_dvd_iff.2 hf0
    rw [hf']
    have := lser_X_pow_mul 1 f'; rwa [pow_one] at this
  rw [heq]
  refine ⟨?_, ?_⟩
  · have := mul_mem_ballLS hfb hpu.inv.1; rwa [add_zero] at this
  · have h1 := coeff_mul_ball hfb hpu.inv.1
    rw [add_zero] at h1
    rw [h1]
    refine mul_ne_zero ?_ (by
      have := hpu.inv; exact this.2)
    rw [lser_ι_coeff, if_neg (by norm_num)]
    show f.coeff 1 ≠ 0
    rw [hf1, neg_ne_zero]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ hd))
      (mul_ne_zero (by exact_mod_cast he.ne') (pow_ne_zero _ hd))

/-- Lattices at `g₀` for `z^* P` give lattices at `z(g₀)` for `P` (`z` unramified at `g₀`). -/
theorem zlattice {z : Kt} (hz : dKt z ≠ 0) (g₀ w : ℂ)
    (hη1 : lser (transK g₀ (z - algebraMap ℂ Kt w)) ∈ ballLS 1)
    (hηc : (lser (transK g₀ (z - algebraMap ℂ Kt w))).coeff 1 ≠ 0)
    (P Q : Rt) (L : Submodule ℂ LS) (M : ℕ) (h1 : ballLS M ≤ L) (h2 : L ≤ ballLS (-(M : ℤ)))
    (hP : ∀ u ∈ L, actL (transR g₀ (zPull z hz P)) u ∈ L)
    (hQ : ∀ u ∈ L, actL (transR g₀ (zPull z hz Q)) u ∈ L) :
    ∃ (L' : Submodule ℂ LS), ballLS M ≤ L' ∧ L' ≤ ballLS (-(M : ℤ)) ∧
      (∀ u ∈ L', actL (transR w P) u ∈ L') ∧ (∀ u ∈ L', actL (transR w Q) u ∈ L') ∧
      (L = ballLS 0 → L' = ballLS 0) := by
  set η := lser (transK g₀ (z - algebraMap ℂ Kt w))
  have hη0 : η ≠ 0 := fun h => hηc (by rw [h]; rfl)
  have hz' : dKt (z - algebraMap ℂ Kt w) ≠ 0 := by rwa [dKt_sub_const]
  have hηl : η ^ 1 = lser (transK g₀ (z - algebraMap ℂ Kt w)) := pow_one η
  obtain ⟨hl1, hl2, hl3⟩ := lattice_pullback g₀ hz' dKt_X_one hη1 hη0 hηl hηc L M h1 h2
  have st : ∀ R : Rt, (∀ u ∈ L, actL (transR g₀ (zPull z hz R)) u ∈ L) →
      ∀ u ∈ L.comap (psiL hη1 hη0), actL (transR w R) u ∈ L.comap (psiL hη1 hη0) := by
    intro R hR u hu
    have := hl3 (transR w R) (by rw [zPull_shift hz w hz']; exact hR) u hu
    rwa [zPull_X_one] at this
  refine ⟨L.comap (psiL hη1 hη0), hl1, hl2, st P hP, st Q hQ, ?_⟩
  rintro rfl
  ext u
  exact psi_mem_ballLS_iff hη1 hη0 hηc 0 u

/-! ## `W = Wsp I` -/

theorem Wsp_sandwich (x : CElt) (hx : x.Realised) :
    ∃ s q : ℂ[X], s ≠ 0 ∧ q ≠ 0 ∧ (∀ p : ℂ[X], ι (s * p) ∈ Wsp x.I) ∧
      (∀ w ∈ Wsp x.I, ι q * w ∈ (algebraMap ℂ[X] Kt).range) := by
  obtain ⟨q, hq0, hq⟩ := pole_bound x hx
  obtain ⟨_, s, hs0, hsI⟩ := hx
  refine ⟨s, q, hs0, hq0, fun p => ?_, fun w hw => ?_⟩
  · apply Submodule.subset_span
    refine ⟨ncR (ι (s * p)), ?_, by rw [Aprime.act_coeff, mul_one]⟩
    have := x.I.smul_mem (MulOpposite.op (aeval tA p)) hsI
    rw [op_smul_def, ← Found.ιR_jA, ← map_mul, Found.jA_aeval, ← map_mul, ← map_mul] at this
    exact this
  · unfold Wsp at hw
    induction hw using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨L, hL, rfl⟩ := hf
      have := hq L hL 1
      rwa [map_one] at this
    | zero => exact ⟨0, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
      exact ⟨a + b, by rw [map_add, ha, hb, mul_add]⟩
    | smul a f _ hf =>
      obtain ⟨b, hb⟩ := hf
      refine ⟨C a * b, ?_⟩
      rw [map_mul, hb, Algebra.smul_def, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply]
      ring

/-- `W` is stable under the second operator too (as `Aprime.act_mem_Wsp` for `P`). -/
theorem act_mem_Wsp_Q (y : CElt) {Qt : Rt} (hQ : ιR Qt = y.Q) {g : Kt} (hg : g ∈ Wsp y.I) :
    act Qt g ∈ Wsp y.I := by
  unfold Wsp at *
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨L, hL, rfl⟩ := hf
    apply Submodule.subset_span
    refine ⟨Qt * L, ?_, ?_⟩
    · rw [map_mul, hQ]; exact y.Q_mem _ hL
    · rw [map_mul, Module.End.mul_apply]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf => rw [map_smul]; exact Submodule.smul_mem _ c hf

/-! ## Assembly -/

/-- Pointwise lattices, `ℂ[[u]]` off a finite set, give `LocalLattices` (uniform bound). -/
theorem localLattices_of_pointwise (P Q : Rt) (S : Finset ℂ)
    (h : ∀ r : ℂ, ∃ (L : Submodule ℂ LS) (M : ℕ), ballLS M ≤ L ∧ L ≤ ballLS (-(M : ℤ)) ∧
      (∀ u ∈ L, actL (transR r P) u ∈ L) ∧ (∀ u ∈ L, actL (transR r Q) u ∈ L) ∧
      (r ∉ S → L = ballLS 0)) :
    LocalLattices P Q := by
  classical
  choose L M h1 h2 h3 h4 h5 using h
  refine ⟨L, S.sup M, S, fun r => ?_, h5, h3, h4⟩
  by_cases hr : r ∈ S
  · have hle : M r ≤ S.sup M := Finset.le_sup hr
    exact ⟨le_trans (ballLS_anti (by exact_mod_cast hle)) (h1 r),
      le_trans (h2 r) (ballLS_anti (by omega))⟩
  · rw [h5 r hr]
    exact ⟨ballLS_anti (by positivity), ballLS_anti (by omega)⟩

/-- The value of `z = (x - c)^{-e}` at `g`. -/
def zval (c : ℂ) (e : ℕ) (g : ℂ) : ℂ := ((g - c) ^ e)⁻¹

/-- The renormalisation condition on the total `x`-side gauge `μx` at the finite points
`g₀ ≠ c` over `z(g₀) ∉ Z`. -/
def FinitePartOK (c : ℂ) (e : ℕ) (μx : Kt) (Z : Finset ℂ) : Prop :=
  (∀ g₀ : ℂ, g₀ ≠ c → zval c e g₀ ∉ Z →
    ∃ k : ℤ, lser (transK g₀ μx) - HahnSeries.single (-1) (k : ℂ) ∈ ballLS 0) ∧
  ∃ S : Finset ℂ, ∀ g₀ ∉ S, lser (transK g₀ μx) ∈ ballLS 0

theorem exists_zval (c : ℂ) {e : ℕ} (he : 0 < e) {w : ℂ} (hw : w ≠ 0) :
    ∃ g : ℂ, g ≠ c ∧ zval c e g = w := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq w⁻¹ he
  refine ⟨c + d, ?_, ?_⟩
  · intro h
    have : d = 0 := by linear_combination h
    rw [this, zero_pow he.ne'] at hd
    exact inv_ne_zero hw hd.symm
  · rw [zval, add_sub_cancel_left, hd, inv_inv]

/-- **Lattices at `z_* ≠ 0`, and assembly.** -/
theorem localLattices_of_renorm (x : CElt) (hx : x.Realised) (T V : Rt)
    (hTW : ∀ w ∈ Wsp x.I, act T w ∈ Wsp x.I) (hVW : ∀ w ∈ Wsp x.I, act V w ∈ Wsp x.I)
    (c : ℂ) {e : ℕ} (he : 0 < e) (μ φ : Kt) (Tz Vz : Rt)
    (hT : zPull (zK c e) (dKt_zK_ne_zero c he) Tz = gaugeR μ T)
    (hV : zPull (zK c e) (dKt_zK_ne_zero c he) Vz = gaugeR μ V)
    (Z : Finset ℂ) (hZ0 : (0 : ℂ) ∈ Z)
    (hren : FinitePartOK c e (μ + dKt (zK c e) * compK (zK c e) (dKt_zK_ne_zero c he) φ) Z)
    (hZ : ∀ r ∈ Z, ∃ (L : Submodule ℂ LS) (M : ℕ), ballLS M ≤ L ∧ L ≤ ballLS (-(M : ℤ)) ∧
      (∀ u ∈ L, actL (transR r (gaugeR φ Tz)) u ∈ L) ∧
      (∀ u ∈ L, actL (transR r (gaugeR φ Vz)) u ∈ L)) :
    LocalLattices (gaugeR φ Tz) (gaugeR φ Vz) := by
  classical
  set hz := dKt_zK_ne_zero c he
  set μx := μ + dKt (zK c e) * compK (zK c e) hz φ
  obtain ⟨s, q, hs0, hq0, hs, hq⟩ := Wsp_sandwich x hx
  obtain ⟨hk, Sx, hSx⟩ := hren
  -- the bad `x`-points and their images
  set Bx : Finset ℂ := Sx ∪ s.roots.toFinset ∪ q.roots.toFinset
  set Sz : Finset ℂ := Z ∪ Bx.image (zval c e)
  -- `x`-side operators
  have hTx : zPull (zK c e) hz (gaugeR φ Tz) = gaugeR μx T := by
    rw [zPull_gaugeR, hT, gaugeR_gaugeR]
    exact congrArg (fun m => gaugeR m T) (add_comm _ _)
  have hVx : zPull (zK c e) hz (gaugeR φ Vz) = gaugeR μx V := by
    rw [zPull_gaugeR, hV, gaugeR_gaugeR]
    exact congrArg (fun m => gaugeR m V) (add_comm _ _)
  refine localLattices_of_pointwise _ _ Sz fun r => ?_
  by_cases hrZ : r ∈ Z
  · obtain ⟨L, M, h1, h2, h3, h4⟩ := hZ r hrZ
    exact ⟨L, M, h1, h2, h3, h4, fun h => absurd (Finset.mem_union_left _ hrZ) h⟩
  have hr0 : r ≠ 0 := fun h => hrZ (h ▸ hZ0)
  obtain ⟨g₀, hgc, hgr⟩ := exists_zval c he hr0
  -- the lattice at `g₀` for `T, V`
  obtain ⟨L, M, h1, h2, h3, h4, h5⟩ := lattice_at (Wsp x.I) s q hs0 hq0 hs hq T V hTW hVW g₀
  -- the gauge
  have hgood : (g₀ ∉ Bx) → lser (transK g₀ μx) ∈ ballLS 0 := fun h =>
    hSx g₀ (fun h' => h (Finset.mem_union_left _ (Finset.mem_union_left _ h')))
  obtain ⟨k, hkν⟩ : ∃ k : ℤ, lser (transK g₀ μx) - HahnSeries.single (-1) (k : ℂ) ∈ ballLS 0 ∧
      (g₀ ∉ Bx → k = 0) := by
    by_cases hb : g₀ ∈ Bx
    · obtain ⟨k, hk'⟩ := hk g₀ hgc (by rw [hgr]; exact hrZ)
      exact ⟨k, hk', fun h => absurd hb h⟩
    · exact ⟨0, by rw [Int.cast_zero, HahnSeries.single_eq_zero, sub_zero]; exact hgood hb,
        fun _ => rfl⟩
  obtain ⟨L', M', g1, g2, g3, g4, g5⟩ :=
    gauge_lattice g₀ μx k hkν.1 T V L M h1 h2 h3 h4
  rw [← hTx] at g3
  rw [← hVx] at g4
  -- transfer to `z`
  obtain ⟨hη1, hηc⟩ := eta_zK c g₀ he hgc
  rw [show ((g₀ - c) ^ e)⁻¹ = r from hgr] at hη1 hηc
  obtain ⟨L'', k1, k2, k3, k4, k5⟩ :=
    zlattice hz g₀ r hη1 hηc (gaugeR φ Tz) (gaugeR φ Vz) L' M' g1 g2 g3 g4
  refine ⟨L'', M', k1, k2, k3, k4, fun hrS => k5 (g5 (hkν.2 ?_) (h5 ?_ ?_))⟩
  · intro hb; exact hrS (Finset.mem_union_right _ (Finset.mem_image.2 ⟨g₀, hb, hgr⟩))
  · intro hs'
    refine hrS (Finset.mem_union_right _ (Finset.mem_image.2 ⟨g₀, ?_, hgr⟩))
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    rw [Multiset.mem_toFinset, mem_roots hs0]; exact hs'
  · intro hq'
    refine hrS (Finset.mem_union_right _ (Finset.mem_image.2 ⟨g₀, ?_, hgr⟩))
    refine Finset.mem_union_right _ ?_
    rw [Multiset.mem_toFinset, mem_roots hq0]; exact hq'

end DC1.H1C
