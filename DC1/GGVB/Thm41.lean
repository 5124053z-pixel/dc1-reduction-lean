import DC1.GGV.Lead
import DC1.Minimal.K3
import DC1.Reduction.Normalise
import DC1.Poisson.B3
import DC1.Poisson.B0
import DC1.Reduction.Forms

/-!
# GGVB: GGV Thm 4.1 (existence of `F`) via B-2 (Joseph Cor. 3.5) and B-3

`thm41'` (= `DC1.GGV.thm41`). Route (paper `C:lem:B2`, `C:lem:B3`):
* `vR_pos`: `v(P) > 0` (else `P - c` would be `0` or of negative weight in `B`, K3);
* Step 1 (`exists_nonprop`): some `R ∈ B` has `{ℓP, ℓR} ≠ 0`; otherwise leading forms of
  equal weight are proportional (B-0), so `dim (B ∩ {v ≤ k}) ≤ k + 1` on the span of
  `Q^i P^j` (`i, j ≤ n`), contradicting `(n+1)² ` for `n = v(P) + v(Q)`;
* Step 2: iterate `ad P` (locally nilpotent) from `R`; at the first proportional term, B-1 gives
  `u = {ℓP, ℓR'} ≠ 0` with `{ℓP, u} = 0`; then B-3.
-/

set_option maxHeartbeats 400000

noncomputable section

namespace DC1.GGVB

open DC1 DC1.Found DC1.GGV DC1.Poisson Polynomial

/-! ## Transport between `𝒟` and `ℂ(t)[∂]` -/

open Classical in
/-- A preimage under `ιR` (`0` if there is none). -/
def pr (z : 𝒟) : Rt := if h : ∃ M, ιR M = z then Classical.choose h else 0

theorem ιR_pr {z : 𝒟} (h : ∃ M, ιR M = z) : ιR (pr z) = z := by
  rw [pr, dif_pos h]; exact Classical.choose_spec h

theorem pr_ιR (L : Rt) : pr (ιR L) = L := ιR_injective (ιR_pr ⟨L, rfl⟩)

/-- Complex scalars. -/
abbrev sc (c : ℂ) : Rt := ncR (algebraMap ℂ Kt c)

theorem ιR_sc (c : ℂ) : ιR (sc c) = algebraMap ℂ 𝒟 c := by
  rw [sc, algebraMap_C_eq, ιR_ncR_poly, aeval_C, algebraMap_D_eq]

theorem coeffs_sc_mul (c : ℂ) (L : Rt) : coeffs (sc c * L) = C (algebraMap ℂ Kt c) * coeffs L :=
  coeffs_ncR_mul _ _

theorem sc_ne_zero {c : ℂ} (hc : c ≠ 0) : sc c ≠ 0 := by
  intro h
  have := congrArg ιR h
  rw [ιR_sc, map_zero] at this
  exact hc ((algebraMap ℂ 𝒟).injective (by rw [this, map_zero]))

variable {ρ σ : ℕ}

theorem vR_sc_mul_le (c : ℂ) {L : Rt} (h : sc c * L ≠ 0) : vR ρ σ (sc c * L) ≤ vR ρ σ L :=
  vR_le_of_bnd h (by rw [coeffs_sc_mul]; exact bnd_C_mul (bnd_vR L) c)

theorem vR_add_le' {L M : Rt} {k : ℤ} (h : L + M ≠ 0) (hL : L = 0 ∨ vR ρ σ L ≤ k)
    (hM : M = 0 ∨ vR ρ σ M ≤ k) : vR ρ σ (L + M) ≤ k := by
  have bL : Bnd (ρ := ρ) (σ := σ) k (coeffs L) := by
    rcases hL with rfl | hL
    · rw [coeffs_zero']; exact fun N => Or.inl (by simp)
    · exact bnd_mono (bnd_vR L) hL
  have bM : Bnd (ρ := ρ) (σ := σ) k (coeffs M) := by
    rcases hM with rfl | hM
    · rw [coeffs_zero']; exact fun N => Or.inl (by simp)
    · exact bnd_mono (bnd_vR M) hM
  exact vR_le_of_bnd h (by rw [coeffs_add']; exact bnd_add bL bM)

theorem vR_pow {L : Rt} (hL : L ≠ 0) (n : ℕ) : vR ρ σ (L ^ n) = n * vR ρ σ L := by
  induction n with
  | zero => rw [pow_zero, vR_one]; simp
  | succ n ih =>
    rw [pow_succ, vR_mul ρ σ _ _ (Rt_pow_ne_zero hL n) hL, ih]; push_cast; ring

theorem hom0_const (hρ : 1 ≤ ρ) (hσ : 1 ≤ σ) {a : Pol}
    (ha : MvPolynomial.IsWeightedHomogeneous (wt ρ σ) a 0) : a = MvPolynomial.C (a.coeff 0) := by
  ext m
  rw [MvPolynomial.coeff_C]
  by_cases hm : a.coeff m = 0
  · split_ifs with h
    · rw [h]
    · exact hm
  · have hw := ha hm
    rw [weight_wt] at hw
    have h0 : m = 0 := by
      ext i; fin_cases i
      · show m 0 = 0; nlinarith
      · show m 1 = 0; nlinarith
    subst h0; simp

section B

variable {x : CElt} (hx : x.Realised)
include hx

theorem bsub_pr {z : 𝒟} (hz : z ∈ Bsub x.P x.Q) : ιR (pr z) = z :=
  ιR_pr (endI_mem_range hx (bsub_endI x hz))

theorem vR_nonneg_B {L : Rt} (hL : ιR L ∈ Bsub x.P x.Q) (h0 : L ≠ 0) : 0 ≤ vR ρ σ L := by
  have := K3_vD_nonneg ρ σ x.frac (bsub_endI x hL)
    (fun e => h0 (ιR_injective (by rw [e, map_zero])))
  rwa [vD_ιR ρ σ h0] at this

theorem poly_B (hρ : 1 ≤ ρ) {L : Rt} (hL : ιR L ∈ Bsub x.P x.Q) (h0 : L ≠ 0) :
    ∃ a : Pol, ιP a = ℓR ρ σ L ∧
      MvPolynomial.IsWeightedHomogeneous (wt ρ σ) a (vR ρ σ L).toNat := by
  obtain ⟨a, ha⟩ := mem_range_ιP (K3P hρ hx (bsub_endI x hL) h0)
  exact ⟨a, ha, isWeightedHomogeneous_of_symbK' hρ ha (vR_nonneg_B hx hL h0)⟩

theorem P_mem : x.P ∈ Bsub x.P x.Q := Algebra.subset_adjoin (Set.mem_insert _ _)
theorem Q_mem : x.Q ∈ Bsub x.P x.Q := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)

omit hx in
theorem P_ne_scalar (c : ℂ) : x.P ≠ algebraMap ℂ 𝒟 c := by
  intro h
  have := x.comm
  rw [h, Algebra.commutes, sub_self] at this
  exact zero_ne_one this

theorem vR_pos (hρ : 1 ≤ ρ) (hσ : 1 ≤ σ) {Pt : Rt} (hP : ιR Pt = x.P) : 0 < vR ρ σ Pt := by
  have hPB : ιR Pt ∈ Bsub x.P x.Q := by rw [hP]; exact P_mem hx
  have hP0 : Pt ≠ 0 := by
    rintro rfl; rw [map_zero] at hP; exact P_ne_scalar 0 (by rw [← hP, map_zero])
  rcases lt_or_eq_of_le (vR_nonneg_B (ρ := ρ) (σ := σ) hx hPB hP0) with h | h
  · exact h
  exfalso
  obtain ⟨a, ha, hah⟩ := poly_B hx hρ hPB hP0
  rw [← h] at hah
  have hac := hom0_const hρ hσ hah
  set c := a.coeff 0
  have hℓ : ℓR ρ σ Pt = C (algebraMap ℂ Kt c) := by rw [← ha, hac, ιP_C]
  set L := Pt + sc (-c) * 1 with hL
  have hLB : ιR L ∈ Bsub x.P x.Q := by
    rw [hL, map_add, map_mul, ιR_sc, map_one, mul_one]
    exact Subalgebra.add_mem _ hPB (Subalgebra.algebraMap_mem _ _)
  have hL0 : L ≠ 0 := by
    intro e
    have := congrArg ιR e
    rw [hL, map_add, map_mul, ιR_sc, map_one, mul_one, map_zero, hP, map_neg,
      add_neg_eq_zero] at this
    exact P_ne_scalar c this
  have b1 : Bnd (ρ := ρ) (σ := σ) 0 (coeffs Pt) := h ▸ bnd_vR Pt
  have b2 : Bnd (ρ := ρ) (σ := σ) 0 (coeffs (1 : Rt)) := by
    have := bnd_vR (ρ := ρ) (σ := σ) (1 : Rt); rwa [vR_one] at this
  have hs : symbK ρ σ 0 (coeffs L) = 0 := by
    rw [hL, coeffs_add', coeffs_sc_mul, symbK_add hρ b1 (bnd_C_mul b2 _), symbK_C_mul hρ b2]
    have e1 : symbK ρ σ 0 (coeffs Pt) = ℓR ρ σ Pt := by rw [ℓR, ← h]
    have e2 : symbK ρ σ 0 (coeffs (1 : Rt)) = 1 := by
      have := ℓR_one (ρ := ρ) (σ := σ) hρ; rwa [ℓR, vR_one] at this
    rw [e1, e2, hℓ, mul_one, map_neg, map_neg, add_neg_cancel]
  have hb : Bnd (ρ := ρ) (σ := σ) 0 (coeffs L) := by
    rw [hL, coeffs_add', coeffs_sc_mul]; exact bnd_add b1 (bnd_C_mul b2 _)
  have := vR_lt_of_symbK_eq_zero hρ hL0 (vR_le_of_bnd hL0 hb) hs
  have := vR_nonneg_B (ρ := ρ) (σ := σ) hx hLB hL0
  omega

end B

/-! ## Step 1: counting -/

theorem pr_zero : pr 0 = 0 := by
  have := pr_ιR 0; rwa [map_zero] at this

section Count

variable {x : CElt} (hx : x.Realised)
include hx

theorem Pt_ne_zero {Pt : Rt} (hP : ιR Pt = x.P) : Pt ≠ 0 := by
  rintro rfl; rw [map_zero] at hP; exact P_ne_scalar 0 (by rw [← hP, map_zero])

theorem pr_add_B {z₁ z₂ : 𝒟} (h₁ : z₁ ∈ Bsub x.P x.Q) (h₂ : z₂ ∈ Bsub x.P x.Q) :
    pr (z₁ + z₂) = pr z₁ + pr z₂ :=
  ιR_injective (by rw [bsub_pr hx (Subalgebra.add_mem _ h₁ h₂), map_add, bsub_pr hx h₁,
    bsub_pr hx h₂])

theorem pr_smul_B (c : ℂ) {z : 𝒟} (h : z ∈ Bsub x.P x.Q) : pr (c • z) = sc c * pr z :=
  ιR_injective (by rw [bsub_pr hx (Subalgebra.smul_mem _ h c), map_mul, ιR_sc, bsub_pr hx h,
    Algebra.smul_def])

theorem pr_ne_zero_B {z : 𝒟} (h : z ∈ Bsub x.P x.Q) (hz : z ≠ 0) : pr z ≠ 0 := by
  intro e; apply hz; rw [← bsub_pr hx h, e, map_zero]

theorem φB_ne_zero {a : A} (ha : a ≠ 0) : φB x a ≠ 0 := fun e =>
  ha ((φB_injective x) (by rw [e, map_zero]))

/-- `{a ∈ A : v(φB a) ≤ k}` (`B ∩ {v ≤ k}`, pulled back to `A ≅ B`). -/
def Sk (ρ σ : ℕ) (k : ℤ) : Submodule ℂ A where
  carrier := {a | a = 0 ∨ vR ρ σ (pr (φB x a)) ≤ k}
  add_mem' := by
    rintro a₁ a₂ k₁ k₂
    by_cases h0 : a₁ + a₂ = 0
    · exact Or.inl h0
    right
    have hB₁ := φB_mem_bsub x a₁
    have hB₂ := φB_mem_bsub x a₂
    have hne : pr (φB x a₁) + pr (φB x a₂) ≠ 0 := by
      rw [← pr_add_B hx hB₁ hB₂, ← map_add]
      exact pr_ne_zero_B hx (φB_mem_bsub x _) (φB_ne_zero hx h0)
    rw [map_add, pr_add_B hx hB₁ hB₂]
    refine vR_add_le' hne ?_ ?_
    · rcases k₁ with e | e
      · left; rw [e, map_zero, pr_zero]
      · exact Or.inr e
    · rcases k₂ with e | e
      · left; rw [e, map_zero, pr_zero]
      · exact Or.inr e
  zero_mem' := Or.inl rfl
  smul_mem' := by
    rintro c a k
    by_cases h0 : c • a = 0
    · exact Or.inl h0
    right
    rcases k with e | e
    · exact absurd (by rw [e, smul_zero]) h0
    have hB := φB_mem_bsub x a
    have hne : pr (φB x (c • a)) ≠ 0 :=
      pr_ne_zero_B hx (φB_mem_bsub x _) (φB_ne_zero hx h0)
    rw [map_smul, pr_smul_B hx c hB] at hne ⊢
    exact (vR_sc_mul_le c hne).trans e

variable (hρ : 1 ≤ ρ) (hσ : 1 ≤ σ) {Pt : Rt} (hP : ιR Pt = x.P)
include hρ hσ hP

/-- If no element of `B` has a nonzero bracket with `ℓP`, leading forms of equal weight are
proportional (B-0). -/
theorem one_dim
    (H : ∀ L : Rt, ιR L ∈ Bsub x.P x.Q → L ≠ 0 → pbK (ℓR ρ σ Pt) (ℓR ρ σ L) = 0)
    {L₁ L₂ : Rt} (h₁ : ιR L₁ ∈ Bsub x.P x.Q) (h₂ : ιR L₂ ∈ Bsub x.P x.Q) (h₁0 : L₁ ≠ 0)
    (h₂0 : L₂ ≠ 0) {k : ℤ} (hk₁ : vR ρ σ L₁ = k) (hk₂ : vR ρ σ L₂ = k) :
    ∃ c : ℂ, L₁ + sc c * L₂ = 0 ∨ vR ρ σ (L₁ + sc c * L₂) < k := by
  have hPB : ιR Pt ∈ Bsub x.P x.Q := by rw [hP]; exact P_mem hx
  have hP0 := Pt_ne_zero hx hP
  obtain ⟨f, hf, hfh⟩ := poly_B hx hρ hPB hP0
  obtain ⟨a₁, ha₁, ha₁h⟩ := poly_B hx hρ h₁ h₁0
  obtain ⟨a₂, ha₂, ha₂h⟩ := poly_B hx hρ h₂ h₂0
  have hpos := vR_pos hx hρ hσ hP
  have hf0 : f ≠ 0 := fun e => ℓR_ne_zero hρ hP0 (by rw [← hf, e, map_zero])
  have ha₂0 : a₂ ≠ 0 := fun e => ℓR_ne_zero hρ h₂0 (by rw [← ha₂, e, map_zero])
  have hp : ∀ (a : Pol) (L : Rt), ιP a = ℓR ρ σ L → ιR L ∈ Bsub x.P x.Q → L ≠ 0 → pb f a = 0 :=
    fun a L ha hL hL0 => ιP_injective (by rw [ιP_pb, hf, ha, H L hL hL0, map_zero])
  rw [hk₁] at ha₁h; rw [hk₂] at ha₂h
  obtain ⟨c, hc⟩ := B0 (by omega) (by omega) hfh (by omega) hf0 ha₁h ha₂h ha₂0
    (by rw [hp a₁ L₁ ha₁ h₁ h₁0, hp a₂ L₂ ha₂ h₂ h₂0, mul_zero, mul_zero])
  refine ⟨-c, ?_⟩
  by_cases h0 : L₁ + sc (-c) * L₂ = 0
  · exact Or.inl h0
  right
  have b₁ : Bnd (ρ := ρ) (σ := σ) k (coeffs L₁) := hk₁ ▸ bnd_vR L₁
  have b₂ : Bnd (ρ := ρ) (σ := σ) k (coeffs L₂) := hk₂ ▸ bnd_vR L₂
  have hb : Bnd (ρ := ρ) (σ := σ) k (coeffs (L₁ + sc (-c) * L₂)) := by
    rw [coeffs_add', coeffs_sc_mul]; exact bnd_add b₁ (bnd_C_mul b₂ _)
  apply vR_lt_of_symbK_eq_zero hρ h0 (vR_le_of_bnd h0 hb)
  rw [coeffs_add', coeffs_sc_mul, symbK_add hρ b₁ (bnd_C_mul b₂ _), symbK_C_mul hρ b₂]
  have e₁ : symbK ρ σ k (coeffs L₁) = ℓR ρ σ L₁ := by rw [ℓR, hk₁]
  have e₂ : symbK ρ σ k (coeffs L₂) = ℓR ρ σ L₂ := by rw [ℓR, hk₂]
  rw [e₁, e₂, ← ha₁, ← ha₂, hc, map_mul, ιP_C, map_neg, map_neg]; ring

theorem finrank_Sk
    (H : ∀ L : Rt, ιR L ∈ Bsub x.P x.Q → L ≠ 0 → pbK (ℓR ρ σ Pt) (ℓR ρ σ L) = 0)
    (V : Submodule ℂ A) [FiniteDimensional ℂ V] (j : ℕ) :
    Module.finrank ℂ (Sk hx ρ σ ((j : ℤ) - 1) ⊓ V : Submodule ℂ A) ≤ j := by
  induction j with
  | zero =>
    have : (Sk hx ρ σ (((0 : ℕ) : ℤ) - 1) ⊓ V : Submodule ℂ A) = ⊥ := by
      rw [eq_bot_iff]
      rintro a ⟨hk, -⟩
      rw [Submodule.mem_bot]
      by_contra ha
      rcases hk with e | e
      · exact ha e
      have hB := φB_mem_bsub x a
      have := vR_nonneg_B (ρ := ρ) (σ := σ) hx (by rw [bsub_pr hx hB]; exact hB)
        (pr_ne_zero_B hx hB (φB_ne_zero hx ha))
      push_cast at e; omega
    rw [this, finrank_bot]
  | succ j ih =>
    set T := (Sk hx ρ σ (((j + 1 : ℕ) : ℤ) - 1) ⊓ V : Submodule ℂ A)
    set T' := (Sk hx ρ σ ((j : ℤ) - 1) ⊓ V : Submodule ℂ A)
    haveI : FiniteDimensional ℂ T := Submodule.finiteDimensional_of_le inf_le_right
    haveI : FiniteDimensional ℂ T' := Submodule.finiteDimensional_of_le inf_le_right
    by_cases hex : ∃ a₀ ∈ T, a₀ ∉ T'
    · obtain ⟨a₀, ⟨hk₀, hV₀⟩, ha₀T'⟩ := hex
      have hB₀ := φB_mem_bsub x a₀
      have ha₀ : a₀ ≠ 0 := fun e => ha₀T' (e ▸ T'.zero_mem)
      have hv₀ : vR ρ σ (pr (φB x a₀)) = j := by
        rcases hk₀ with e | e
        · exact absurd e ha₀
        have : ¬ vR ρ σ (pr (φB x a₀)) ≤ (j : ℤ) - 1 := fun e' => ha₀T' ⟨Or.inr e', hV₀⟩
        push_cast at e; omega
      have hle : T ≤ T' ⊔ Submodule.span ℂ {a₀} := by
        intro a haT
        by_cases haT' : a ∈ T'
        · exact Submodule.mem_sup_left haT'
        obtain ⟨hk, hV⟩ := haT
        have hB := φB_mem_bsub x a
        have ha : a ≠ 0 := fun e => haT' (e ▸ T'.zero_mem)
        have hv : vR ρ σ (pr (φB x a)) = j := by
          rcases hk with e | e
          · exact absurd e ha
          have : ¬ vR ρ σ (pr (φB x a)) ≤ (j : ℤ) - 1 := fun e' => haT' ⟨Or.inr e', hV⟩
          push_cast at e; omega
        obtain ⟨c, hc⟩ := one_dim hx hρ hσ hP H (by rw [bsub_pr hx hB]; exact hB)
          (by rw [bsub_pr hx hB₀]; exact hB₀) (pr_ne_zero_B hx hB (φB_ne_zero hx ha))
          (pr_ne_zero_B hx hB₀ (φB_ne_zero hx ha₀)) hv hv₀
        have hpw : pr (φB x (a + c • a₀)) = pr (φB x a) + sc c * pr (φB x a₀) := by
          rw [map_add, map_smul, pr_add_B hx hB (Subalgebra.smul_mem _ hB₀ c), pr_smul_B hx c hB₀]
        have hw : a + c • a₀ ∈ T' := by
          refine ⟨?_, V.add_mem hV (V.smul_mem c hV₀)⟩
          rcases hc with e | e
          · left
            apply φB_injective x
            rw [map_zero, ← bsub_pr hx (φB_mem_bsub x _), hpw, e, map_zero]
          · right; rw [hpw]; omega
        have : a = (a + c • a₀) - c • a₀ := by abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hw)
          (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self a₀)))
      haveI : FiniteDimensional ℂ (Submodule.span ℂ {a₀}) := FiniteDimensional.span_singleton ℂ a₀
      haveI : FiniteDimensional ℂ (T' ⊔ Submodule.span ℂ {a₀} : Submodule ℂ A) :=
        Submodule.finiteDimensional_sup _ _
      have h1 := Submodule.finrank_mono hle
      have h2 := Submodule.finrank_add_le_finrank_add_finrank T' (Submodule.span ℂ {a₀})
      have h3 : Module.finrank ℂ (Submodule.span ℂ {a₀}) ≤ 1 := by
        have := finrank_span_le_card (R := ℂ) ({a₀} : Set A); simpa using this
      omega
    · push Not at hex
      have hle : T ≤ T' := fun a ha => hex a ha
      have := Submodule.finrank_mono hle
      omega

/-- Step 1: some `R ∈ B` has `{ℓP, ℓR} ≠ 0`. -/
theorem exists_nonprop :
    ∃ L : Rt, ιR L ∈ Bsub x.P x.Q ∧ L ≠ 0 ∧ pbK (ℓR ρ σ Pt) (ℓR ρ σ L) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set Qt := pr x.Q
  have hQ : ιR Qt = x.Q := bsub_pr hx (Q_mem hx)
  have hQ0 : Qt ≠ 0 := by
    intro e
    have := x.comm
    rw [← hQ, e, map_zero, mul_zero, zero_mul, sub_self] at this
    exact zero_ne_one this
  have hP0 := Pt_ne_zero hx hP
  have hvP := vR_pos hx hρ hσ hP
  have hvQ : 0 ≤ vR ρ σ Qt := vR_nonneg_B hx (by rw [hQ]; exact Q_mem hx) hQ0
  set n := (vR ρ σ Pt + vR ρ σ Qt).toNat
  have hn : (n : ℤ) = vR ρ σ Pt + vR ρ σ Qt := Int.toNat_of_nonneg (by omega)
  have hli := linIndep_tpow_dpow n
  set b : Fin (n + 1) × Fin (n + 1) → A := fun p => tA ^ (p.1 : ℕ) * dA ^ (p.2 : ℕ)
  set V := Submodule.span ℂ (Set.range b)
  haveI : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
  have hVr : Module.finrank ℂ V = (n + 1) * (n + 1) := by
    rw [finrank_span_eq_card hli]; simp
  set K : ℤ := n * (vR ρ σ Pt + vR ρ σ Qt)
  have hK : 0 ≤ K := mul_nonneg (by omega) (by omega)
  have hVS : V ≤ Sk hx ρ σ K := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    right
    have e : pr (φB x (b p)) = Qt ^ (p.1 : ℕ) * Pt ^ (p.2 : ℕ) := by
      apply ιR_injective
      rw [bsub_pr hx (φB_mem_bsub x _), φB_mono, map_mul, map_pow, map_pow, hQ, hP]
    rw [e, vR_mul ρ σ _ _ (Rt_pow_ne_zero hQ0 _) (Rt_pow_ne_zero hP0 _), vR_pow hQ0, vR_pow hP0]
    have h1 : ((p.1 : ℕ) : ℤ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp p.1.2
    have h2 : ((p.2 : ℕ) : ℤ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp p.2.2
    have h3 : (p.1 : ℕ) * vR ρ σ Qt ≤ n * vR ρ σ Qt := mul_le_mul_of_nonneg_right h1 hvQ
    have h4 : (p.2 : ℕ) * vR ρ σ Pt ≤ n * vR ρ σ Pt := mul_le_mul_of_nonneg_right h2 hvP.le
    simp only [K]; linarith
  have hfin := finrank_Sk hx hρ hσ hP hcon V (K + 1).toNat
  have eK : (((K + 1).toNat : ℕ) : ℤ) - 1 = K := by rw [Int.toNat_of_nonneg (by omega)]; ring
  rw [eK, inf_eq_right.mpr hVS, hVr] at hfin
  have h5 : (((n + 1) * (n + 1) : ℕ) : ℤ) ≤ K + 1 := by
    have := Int.toNat_of_nonneg (by omega : 0 ≤ K + 1)
    omega
  push_cast at h5
  simp only [K] at h5
  rw [← hn] at h5
  nlinarith

/-- B-1 at one step: `{ℓP, ℓM} ≠ 0` ⇒ `ℓ([P, M]) = {ℓP, ℓM}`. -/
theorem step {M : Rt} (h : pbK (ℓR ρ σ Pt) (ℓR ρ σ M) ≠ 0) :
    Pt * M - M * Pt ≠ 0 ∧ ℓR ρ σ (Pt * M - M * Pt) = pbK (ℓR ρ σ Pt) (ℓR ρ σ M) := by
  have := ℓR_eq_of_symbK hρ (bnd_comm Pt M) (by rw [B1 hρ]; exact h)
  exact ⟨this.1, this.2.2.trans (B1 hρ Pt M)⟩

omit hx hρ hσ hP in
theorem adP_mem {z : 𝒟} (hz : z ∈ Bsub x.P x.Q) : x.P * z - z * x.P ∈ Bsub x.P x.Q := by
  set B := Bsub x.P x.Q
  have hPB : x.P ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have := B.add_mem (B.mul_mem hPB hz) (neg_mem_sub (B.mul_mem hz hPB))
  rwa [← sub_eq_add_neg] at this

/-- Step 2 (B-2): some `R' ∈ B` has `u = {ℓP, ℓR'} ≠ 0` and `{ℓP, u} = 0`. -/
theorem exists_R' :
    ∃ L : Rt, ιR L ∈ Bsub x.P x.Q ∧ L ≠ 0 ∧ pbK (ℓR ρ σ Pt) (ℓR ρ σ L) ≠ 0 ∧
      pbK (ℓR ρ σ Pt) (pbK (ℓR ρ σ Pt) (ℓR ρ σ L)) = 0 := by
  classical
  obtain ⟨L, hLB, hL0, hLp⟩ := exists_nonprop hx hρ hσ hP
  set Rs : ℕ → 𝒟 := fun i => (adP x.P)^[i] (ιR L) with hRs
  have hPB := P_mem hx
  have hsucc : ∀ i, Rs (i + 1) = x.P * Rs i - Rs i * x.P := fun i => by
    simp only [hRs, Function.iterate_succ_apply', adP]
  have hRsB : ∀ i, Rs i ∈ Bsub x.P x.Q := by
    intro i
    induction i with
    | zero => exact hLB
    | succ i ih =>
      rw [hsucc]
      exact adP_mem ih
  have hprs : ∀ i, pr (Rs (i + 1)) = Pt * pr (Rs i) - pr (Rs i) * Pt := fun i =>
    ιR_injective (by rw [bsub_pr hx (hRsB _), map_sub, map_mul, map_mul, bsub_pr hx (hRsB _), hP,
      hsucc])
  have hpr0 : pr (Rs 0) = L := pr_ιR L
  have hRne : ∀ i, Rs i ≠ 0 → pr (Rs i) ≠ 0 := fun i h => pr_ne_zero_B hx (hRsB i) h
  have hRs_eq : ∀ i, Rs i = ιR (pr (Rs i)) := fun i => (bsub_pr hx (hRsB i)).symm
  have hex : ∃ i, Rs i ≠ 0 ∧ pbK (ℓR ρ σ Pt) (ℓR ρ σ (pr (Rs i))) = 0 := by
    obtain ⟨N, hN⟩ := ad_nilpotent x hLB
    have hk : ∃ k, Rs k = 0 := ⟨N, hN⟩
    have hspec := Nat.find_spec hk
    have hk0 : Nat.find hk ≠ 0 := by
      intro e; rw [e] at hspec
      exact hL0 (by rw [← hpr0, hspec, pr_zero])
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hk = j + 1 := ⟨Nat.find hk - 1, by omega⟩
    have hj0 : Rs j ≠ 0 := Nat.find_min hk (by omega)
    refine ⟨j, hj0, ?_⟩
    by_contra hne
    have h1 := (step hx hρ hσ hP hne).1
    rw [← hprs] at h1
    rw [hj] at hspec
    exact h1 (by rw [hspec, pr_zero])
  have hspec := Nat.find_spec hex
  have hi0 : Nat.find hex ≠ 0 := by
    intro e; rw [e, hpr0] at hspec; exact hLp hspec.2
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hnot := Nat.find_min hex (show j < Nat.find hex by omega)
  rw [hj] at hspec
  have hj0 : Rs j ≠ 0 := by
    intro e; apply hspec.1; rw [hsucc, e, mul_zero, zero_mul, sub_self]
  have hu : pbK (ℓR ρ σ Pt) (ℓR ρ σ (pr (Rs j))) ≠ 0 := fun h => hnot ⟨hj0, h⟩
  have hst := step hx hρ hσ hP hu
  refine ⟨pr (Rs j), by rw [← hRs_eq]; exact hRsB j, hRne j hj0, hu, ?_⟩
  rw [← hst.2, ← hprs]; exact hspec.2

end Count

/-- `DC1.GGV.thm41` (GGV Thm 4.1, existence of `F`). -/
theorem thm41' {ρ σ : ℕ} (hρ : 1 ≤ ρ) (hσ : 1 ≤ σ) {x : CElt} (hx : x.Realised) {Pt : Rt}
    (hP : ιR Pt = x.P) :
    0 < vR ρ σ Pt ∧ ∃ f F : Pol, ιP f = ℓR ρ σ Pt ∧
      MvPolynomial.IsWeightedHomogeneous (wt ρ σ) f (vR ρ σ Pt).toNat ∧
      MvPolynomial.IsWeightedHomogeneous (wt ρ σ) F (ρ + σ) ∧ pb f F = f := by
  have hpos := vR_pos hx hρ hσ hP
  refine ⟨hpos, ?_⟩
  have hPB : ιR Pt ∈ Bsub x.P x.Q := by rw [hP]; exact P_mem hx
  obtain ⟨f, hf, hfh⟩ := poly_B hx hρ hPB (Pt_ne_zero hx hP)
  obtain ⟨L, hLB, hL0, hu, hfu⟩ := exists_R' hx hρ hσ hP
  obtain ⟨g, hg, hgh⟩ := poly_B hx hρ hLB hL0
  have e : ιP (pb f g) = pbK (ℓR ρ σ Pt) (ℓR ρ σ L) := by rw [ιP_pb, hf, hg]
  obtain ⟨F, hF, hfF⟩ := B3 (by omega) (by omega) hfh (by omega) hgh
    (fun h => hu (by rw [← e, h, map_zero]))
    (ιP_injective (by rw [ιP_pb, e, hf, hfu, map_zero]))
  exact ⟨f, F, hf, hfh, hF, hfF⟩

end DC1.GGVB
