import DC1.H1C.LocalZ
import DC1.H1C.MuZero
import DC1.H1C.InfE
import DC1.H1C.FuchsA
import DC1.H1.Descent

/-!
# Renormalisation of the gauge: four sub-nodes and the derivation of `*_renorm`

`μ₀ := -r/(aσ)` (`muZero`), `r` the coefficient of `∂^{a-1}` of `T`, `σ` its leading coefficient.

Sub-nodes (`sorry`):
1. `renorm_inv`   : rotation invariance ⇒ `μ + z'·φ₁(z) = μ₀` for some `φ₁ ∈ ℂ(z)`.
2. `renorm_K5`    : K5 (`DC1.H1B.K5_res`) ⇒ at `x_*` with `σ(x_*) ≠ 0`, `μ₀` has at most a simple pole
                    with integer residue.
3. `renorm_inf`   : `z = 0` (`x = ∞`): `Û = U_1(β̂)`, Claims 1, 2, `H1NF.normal_form`, `z^{β'/e}`:
                    a stable lattice at `z = 0` of `gaugeR (φ₁ + β/z) T_z, V_z`.
4. `renorm_fuchs` : cyclic, the Fuchsian roots (`z = 1/κ'`), `roots:lem:zero`(i): a stable lattice at
                    `z = 1/κ'` of `gaugeR (φ₁ + δ/(z - 1/κ')) T_z, V_z`.

Derived (proved): `onerootdesc_renorm'`, `cyclic_renorm'`, with `φ = φ₁ + β/z` resp.
`φ = φ₁ + β/z + δ/(z - 1/κ')`, `Z = {0}` resp. `{0, 1/κ'}`.
-/

noncomputable section

namespace DC1.H1C

open DC1 DC1.HalfInt DC1.H1Band DC1.H1B AlgebraicAnalysis Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

/-! ## Regularity at a point -/

/-- `f` is regular at `g`. -/
def Reg (g : ℂ) (f : Kt) : Prop := lser (transK g f) ∈ ballLS 0

theorem reg_add {g : ℂ} {f f' : Kt} (h : Reg g f) (h' : Reg g f') : Reg g (f + f') := by
  unfold Reg at *; rw [map_add, map_add]; exact Submodule.add_mem _ h h'

theorem reg_mul {g : ℂ} {f f' : Kt} (h : Reg g f) (h' : Reg g f') : Reg g (f * f') := by
  unfold Reg at *; rw [map_mul, map_mul]
  have := mul_mem_ballLS h h'; rwa [add_zero] at this

theorem reg_neg {g : ℂ} {f : Kt} (h : Reg g f) : Reg g (-f) := by
  unfold Reg at *; rw [map_neg, map_neg]; exact Submodule.neg_mem _ h

theorem reg_pow {g : ℂ} {f : Kt} (h : Reg g f) (n : ℕ) : Reg g (f ^ n) := by
  induction n with
  | zero => unfold Reg; rw [pow_zero, map_one, map_one]; exact one_mem_ballLS
  | succ n ih => rw [pow_succ]; exact reg_mul ih h

theorem reg_const (g a : ℂ) : Reg g (algebraMap ℂ Kt a) := by
  unfold Reg; rw [transK_algebraMap_C, lser_algebraMap_C]; exact C_mem_ballLS a

theorem reg_poly (g : ℂ) (p : ℂ[X]) : Reg g (ι p) := by
  unfold Reg; rw [transK_ι]; exact lser_ι_mem _

theorem reg_inv_poly {g : ℂ} {p : ℂ[X]} (hp : p.eval g ≠ 0) : Reg g (ι p)⁻¹ := by
  unfold Reg
  rw [map_inv₀, transK_ι, map_inv₀]
  exact (isU0_lser_ι (p := p.comp (X + C g)) (by rw [eval_zero_comp_shift]; exact hp)).inv.1

theorem reg_cofinite (f : Kt) : ∃ S : Finset ℂ, ∀ g ∉ S, Reg g f := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) f
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  refine ⟨q.roots.toFinset, fun g hg => ?_⟩
  have hqg : q.eval g ≠ 0 := by
    intro h; exact hg (by rw [Multiset.mem_toFinset, mem_roots hq0]; exact h)
  rw [div_eq_mul_inv]
  exact reg_mul (reg_poly g p) (reg_inv_poly hqg)

theorem reg_dKt_zK {c g : ℂ} (hg : g ≠ c) (e : ℕ) : Reg g (dKt (zK c e)) := by
  have hu : Reg g (uK c)⁻¹ := reg_inv_poly (p := Polynomial.X - C c) (by simp [sub_eq_zero, hg])
  rw [dKt_zK, div_eq_mul_inv, ← inv_pow, ← inv_pow]
  refine reg_mul (reg_neg (reg_mul ?_ (reg_pow (reg_poly g _) _))) (reg_pow (reg_pow hu _) _)
  exact_mod_cast reg_const g (e : ℂ)

/-! ## Gauge corrections -/

theorem ι_X_sub_C (w : ℂ) : ι (X - C w) = ι X - algebraMap ℂ Kt w := by
  rw [map_sub, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt]

theorem compK_inv_X {c : ℂ} {e : ℕ} (he : 0 < e) (a w : ℂ) :
    compK (zK c e) (dKt_zK_ne_zero c he) (algebraMap ℂ Kt a * (ι Polynomial.X - algebraMap ℂ Kt w)⁻¹) =
      algebraMap ℂ Kt a * (zK c e - algebraMap ℂ Kt w)⁻¹ := by
  rw [map_mul, map_inv₀, map_sub, AlgHom.commutes, AlgHom.commutes, compK_X]

/-- `z'·(β/z)(z)` is regular at `g ≠ c`. -/
theorem reg_corr0 {c g : ℂ} (hg : g ≠ c) {e : ℕ} (he : 0 < e) (β : ℂ) :
    Reg g (dKt (zK c e) * compK (zK c e) (dKt_zK_ne_zero c he)
      (algebraMap ℂ Kt β * (ι Polynomial.X - algebraMap ℂ Kt 0)⁻¹)) := by
  rw [compK_inv_X he, map_zero, sub_zero, zK, inv_inv]
  exact reg_mul (reg_dKt_zK hg e) (reg_mul (reg_const g β) (reg_pow (reg_poly g _) e))

/-- `z'·(δ/(z - w))(z)` is regular at `g ≠ c` with `z(g) ≠ w`. -/
theorem reg_corr1 {c g : ℂ} (hg : g ≠ c) {e : ℕ} (he : 0 < e) (δ w : ℂ) (hw : zval c e g ≠ w) :
    Reg g (dKt (zK c e) * compK (zK c e) (dKt_zK_ne_zero c he)
      (algebraMap ℂ Kt δ * (ι Polynomial.X - algebraMap ℂ Kt w)⁻¹)) := by
  rw [compK_inv_X he]
  set p : ℂ[X] := 1 - C w * (X - C c) ^ e
  have hpg : p.eval g ≠ 0 := by
    simp only [p, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
    intro h
    apply hw
    have hd : (g - c) ^ e ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hg)
    rw [zval]; field_simp; linear_combination h
  have hp0 : p ≠ 0 := fun h => hpg (by rw [h, eval_zero])
  have hu : uK c ^ e ≠ 0 := pow_ne_zero _ (uK_ne_zero c)
  have hpK : ι p = 1 - algebraMap ℂ Kt w * uK c ^ e := by
    simp only [p, uK]
    rw [map_sub, map_one, map_mul, map_pow, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt]
  have hne : (1 : Kt) - algebraMap ℂ Kt w * uK c ^ e ≠ 0 := by
    rw [← hpK]; exact Found.algebraMap_ne_zero hp0
  have e1 : (zK c e - algebraMap ℂ Kt w)⁻¹ = uK c ^ e * (ι p)⁻¹ := by
    rw [hpK, zK]
    field_simp
  rw [e1]
  exact reg_mul (reg_dKt_zK hg e) (reg_mul (reg_const g δ)
    (reg_mul (reg_pow (reg_poly g _) e) (reg_inv_poly hpg)))

/-- Adding a gauge regular at `r` keeps a stable lattice at `r`. -/
theorem lattice_add_reg (r : ℂ) (φ χ : Kt) (hχ : Reg r χ) (P Q : Rt)
    (h : ∃ (L : Submodule ℂ LS) (M : ℕ), ballLS M ≤ L ∧ L ≤ ballLS (-(M : ℤ)) ∧
      (∀ u ∈ L, actL (transR r (gaugeR φ P)) u ∈ L) ∧ (∀ u ∈ L, actL (transR r (gaugeR φ Q)) u ∈ L)) :
    ∃ (L : Submodule ℂ LS) (M : ℕ), ballLS M ≤ L ∧ L ≤ ballLS (-(M : ℤ)) ∧
      (∀ u ∈ L, actL (transR r (gaugeR (φ + χ) P)) u ∈ L) ∧
      (∀ u ∈ L, actL (transR r (gaugeR (φ + χ) Q)) u ∈ L) := by
  obtain ⟨L, M, h1, h2, h3, h4⟩ := h
  obtain ⟨L', M', g1, g2, g3, g4, -⟩ := gauge_lattice r χ 0
    (by rw [Int.cast_zero, HahnSeries.single_eq_zero, sub_zero]; exact hχ)
    (gaugeR φ P) (gaugeR φ Q) L M h1 h2 h3 h4
  rw [gaugeR_gaugeR, add_comm] at g3 g4
  exact ⟨L', M', g1, g2, g3, g4⟩

theorem finitePartOK_of {c : ℂ} {e : ℕ} {μ₀ χ : Kt} {Z : Finset ℂ}
    (hres : ∀ g : ℂ, g ≠ c → zval c e g ∉ Z →
      ∃ k : ℤ, lser (transK g μ₀) - HahnSeries.single (-1) (k : ℂ) ∈ ballLS 0)
    (hχ : ∀ g : ℂ, g ≠ c → zval c e g ∉ Z → Reg g χ) : FinitePartOK c e (μ₀ + χ) Z := by
  refine ⟨fun g hg hZ => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hres g hg hZ
    refine ⟨k, ?_⟩
    rw [map_add, map_add, add_sub_right_comm]
    exact Submodule.add_mem _ hk (hχ g hg hZ)
  · obtain ⟨S, hS⟩ := reg_cofinite (μ₀ + χ)
    exact ⟨S, hS⟩

/-! ## The sub-nodes -/

-- `muZero` is defined in `DC1.H1C.MuZero`.

/-- **Sub-node 3** (`z = 0`, i.e. `x = ∞`: `Û`, Claims 1, 2, `H1NF.normal_form`, `z^{β'/e}`). -/
theorem renorm_inf (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) (X : XSide y a b a' b') (hη : Heta X.phiHat e)
    (c ζ : ℂ) (μ : Kt) (hg : GaugeInv X e c ζ μ) (he : 0 < e) (Tz Vz : Rt)
    (hT : zPull (zK c e) (dKt_zK_ne_zero c he) Tz = gaugeR μ X.T)
    (hV : zPull (zK c e) (dKt_zK_ne_zero c he) Vz = gaugeR μ X.V) (φ₁ : Kt)
    (hφ₁ : μ + dKt (zK c e) * compK (zK c e) (dKt_zK_ne_zero c he) φ₁ = muZero X) :
    ∃ β : ℂ, ∃ (L : Submodule ℂ LS) (M : ℕ), ballLS M ≤ L ∧ L ≤ ballLS (-(M : ℤ)) ∧
      (∀ u ∈ L, actL (transR 0 (gaugeR (φ₁ + algebraMap ℂ Kt β * (ι Polynomial.X - algebraMap ℂ Kt 0)⁻¹) Tz))
        u ∈ L) ∧
      (∀ u ∈ L, actL (transR 0 (gaugeR (φ₁ + algebraMap ℂ Kt β * (ι Polynomial.X - algebraMap ℂ Kt 0)⁻¹) Vz))
        u ∈ L) := by
  have h := renorm_inf_core y a b a' b' e hy X c μ he Tz Vz hT hV φ₁ hφ₁
  simpa only [map_zero, sub_zero, transR_zero, betaT] using h

/-- **Sub-node 4** (cyclic: the Fuchsian roots `(x - c)^e = κ'`, over `z = 1/κ'`;
`roots:lem:zero`(i), `C:prop:ramzero`). -/
theorem renorm_fuchs (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) (X : XSide y a b a' b') (hη : Heta X.phiHat e)
    (c σ₀ κ' ζ : ℂ) (k : ℕ) (μ : Kt) (hk : 1 ≤ k) (hka : k < a) (hκ : κ' ≠ 0)
    (hσ : X.σ = C σ₀ * (Polynomial.X - C c) ^ (a + e * k) *
        ((Polynomial.X - C c) ^ e - C κ') ^ (a - k))
    (hg : GaugeInv X e c ζ μ) (he : 0 < e) (Tz Vz : Rt)
    (hT : zPull (zK c e) (dKt_zK_ne_zero c he) Tz = gaugeR μ X.T)
    (hV : zPull (zK c e) (dKt_zK_ne_zero c he) Vz = gaugeR μ X.V) (φ₁ : Kt)
    (hφ₁ : μ + dKt (zK c e) * compK (zK c e) (dKt_zK_ne_zero c he) φ₁ = muZero X) :
    ∃ δ : ℂ, ∃ (L : Submodule ℂ LS) (M : ℕ), ballLS M ≤ L ∧ L ≤ ballLS (-(M : ℤ)) ∧
      (∀ u ∈ L, actL (transR κ'⁻¹
        (gaugeR (φ₁ + algebraMap ℂ Kt δ * (ι Polynomial.X - algebraMap ℂ Kt κ'⁻¹)⁻¹) Tz)) u ∈ L) ∧
      (∀ u ∈ L, actL (transR κ'⁻¹
        (gaugeR (φ₁ + algebraMap ℂ Kt δ * (ι Polynomial.X - algebraMap ℂ Kt κ'⁻¹)⁻¹) Vz)) u ∈ L) := by
  exact renorm_fuchs_core y a b a' b' e X c σ₀ κ' k μ hk hka hκ hσ he Tz Vz hT hV φ₁ hφ₁

/-! ## Derivation of the renormalisation nodes -/

-- `xside_sigma_ne_zero` is in `DC1.H1C.MuZero`.

theorem a_pos_of_hH {a b e : ℕ} (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) : 1 ≤ a := by
  by_contra h
  have : a = 0 := by omega
  rw [this] at hH; simp at hH

theorem total_gauge_eq {c : ℂ} {e : ℕ} (he : 0 < e) (μ φ₁ χ μ₀' : Kt)
    (hφ₁ : μ + dKt (zK c e) * compK (zK c e) (dKt_zK_ne_zero c he) φ₁ = μ₀') :
    μ + dKt (zK c e) * compK (zK c e) (dKt_zK_ne_zero c he) (φ₁ + χ) =
      μ₀' + dKt (zK c e) * compK (zK c e) (dKt_zK_ne_zero c he) χ := by
  rw [map_add, mul_add, ← add_assoc, hφ₁]

end DC1.H1C
