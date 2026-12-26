import DC1.Sec5B.Step3
import DC1.Indicial.CBasis
import DC1.Sec5B.Ct

/-!
# Step 4 of `prop:log` (Lemma `lem:prod`) over `𝕜`

`W ⊂ TV 𝕜` closed and `B`-stable. `ϑ = ι(b)⁻¹ ι(a)` (`a, b ∈ B` with the same lowest shift `h₀`)
and `C` with `ϑ C = C θ`, as in `Sec5B.exists_Ct`. Let `ϑ_op = rhoK β' M ϑ` act on `T^{≥M}`. Then:

* `ϑ_op` preserves `T^{≥N}` (`N ≥ M`), and `ϑ_op (C t^{β'+n}) = -(β'+n) C t^{β'+n}`;
* `ϑ_op` preserves `W ∩ T^{≥M}`, by Step 3 (`b` is bijective `W_{≥M} → W_{≥M+h₀}`);
* **`lem:prod`**: for `w ∈ W ∩ T^{≥n}`, `Indicial.cf w n • C t^{β'+n} ∈ W`. The Lagrange projection
  `Π_{n<j<K} (ϑ_op + β' + j)/(j - n)` sends `w` to `Indicial.cf w n • C t^{β'+n}` modulo `T^{≥K}`;
  closedness finishes. Hence `a ∈ J_n ⇒ a • C t^{β'+n} ∈ W`.
-/

noncomputable section

namespace DC1.Sec5B

open DC1 Polynomial Indicial

set_option synthInstance.maxHeartbeats 400000

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℂ 𝕜] [Nontrivial 𝕜]

theorem low_θX : H1Skew.Low H1Skew.θX 0 := fun i hi => by
  rw [H1Skew.θX, H1Skew.cf_mono, if_neg (by omega)]

theorem low_zero_of_low_sub {f g : H1Skew.SX} (h : H1Skew.Low (f - g) 1) (hg : H1Skew.Low g 0) :
    H1Skew.Low f 0 := by
  have := (h.mono (by norm_num : (0 : ℤ) ≤ 1)).add hg
  rwa [sub_add_cancel] at this

theorem low_varth {a b : Rt} (hϑ : H1Skew.Low (varth a b - H1Skew.θX) 1) :
    H1Skew.Low (varth a b) 0 := low_zero_of_low_sub hϑ low_θX

/-- `rhoK` only sees coefficients `≥ M`. -/
theorem rhoK_base (β' : 𝕜) {M N : ℤ} (hMN : M ≤ N) (f : H1Skew.SX) {u : TV 𝕜} (hu : Ge N u) :
    rhoK β' M f u = rhoK β' N f u := by
  apply TV.ext; intro p
  rw [cf_rhoK, cf_rhoK, rhoKF, rhoKF]
  symm
  apply Finset.sum_subset
  · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  · intro n hn hn'
    simp only [Finset.mem_Icc] at hn hn'
    rw [hu n (by omega), mul_zero]

theorem rhoK_ge (β' : 𝕜) {M N : ℤ} (hMN : M ≤ N) {f : H1Skew.SX} (hf : H1Skew.Low f 0) {u : TV 𝕜}
    (hu : Ge N u) : Ge N (rhoK β' M f u) := by
  rw [rhoK_base β' hMN f hu]
  simpa using ge_rhoK β' N hf u

section prod

variable {W : Submodule 𝕜 (TV 𝕜)} (β' : 𝕜) {P Q : Rt}
  (hstab : ∀ z ∈ Bt P Q, ∀ x ∈ W, Indicial.act (scalN β') z x ∈ W)
  (hclosed : ∀ v, (∀ K : ℤ, ∃ s ∈ W, Ge K (v - s)) → v ∈ W)
  {a b : Rt} (ha : a ∈ Bt P Q) (hb : b ∈ Bt P Q) (hb0 : b ≠ 0) {C : H1Skew.SX}
  (hϑ : H1Skew.Low (varth a b - H1Skew.θX) 1) (heig : varth a b * C = C * H1Skew.θX)
  (hC : H1Skew.Low (C - 1) 1)
  {h₀ : ℤ} (hah : HasLowestShift a h₀) (hbh : HasLowestShift b h₀) {M : ℤ}
  (hJ : ∀ n ≥ M, Jn W (n + h₀) = Jn W n)
  (hu : ∀ n ≥ M, IsUnit (aeval β' ((shiftPoly b h₀).comp (shX n))))
  (hregϑ : RegS β' M (varth a b)) (hregC : RegS β' M C)

theorem low_C (hC : H1Skew.Low (C - 1) 1) : H1Skew.Low C 0 := by
  have := (hC.mono (by norm_num : (0 : ℤ) ≤ 1)).add H1Skew.low_one
  rwa [sub_add_cancel] at this

include hϑ heig hC hregϑ hregC in
/-- `ϑ_op (C t^{β'+n}) = -(β'+n) C t^{β'+n}`. -/
theorem varth_cvec {n : ℤ} (hn : M ≤ n) :
    rhoK β' M (varth a b) (cvec β' C n) = (-(β' + n)) • cvec β' C n := by
  have hC0 := low_C hC
  rw [cvec_eq_rhoK β' hC hn]
  have h1 := rhoK_mul β' hregC hC0 (by simpa using hregϑ) (sgl n 1)
  simp only [add_zero] at h1
  rw [← h1, heig]
  have h2 := rhoK_mul β' (regS_θX β' M) low_θX (by simpa using hregC) (sgl n 1)
  simp only [add_zero] at h2
  rw [h2, rhoK_θX_sgl β' hn, map_smul]

include hb0 hϑ hregϑ in
/-- `b ϑ_op u = a u` on `T^{≥M}`. -/
theorem b_varth {u : TV 𝕜} (hu : Ge M u) :
    actK β' b (rhoK β' M (varth a b) u) = actK β' a u := by
  have hv : Ge M (rhoK β' M (varth a b) u) := rhoK_ge β' le_rfl (low_varth hϑ) hu
  rw [← rhoK_ι0 β' b hv]
  have h1 := rhoK_mul β' hregϑ (low_varth hϑ) (by simpa using regS_ι0 β' M b) u
  simp only [add_zero] at h1
  rw [← h1, varth, ← mul_assoc, mul_inv_cancel₀ (ι0_ne_zero hb0), one_mul, rhoK_ι0 β' a hu]

include hbh hu in
/-- `b` is injective on `T^{≥M}`. -/
theorem b_inj {x : TV 𝕜} (hx : Ge M x) (h0 : actK β' b x = 0) : x = 0 := by
  by_contra hne
  obtain ⟨n, hn, hcn⟩ := exists_low x hne
  have hnM : M ≤ n := by by_contra h; exact hcn (hx n (by omega))
  have hL := HasLowestShift.lowerBd hbh
  have := cf_act_low (scalN β') hL hn
  rw [aeval_scalN] at this
  have h2 : Indicial.cf (actK β' b x) (n + h₀) = 0 := by rw [h0]; rfl
  rw [actK_apply, this] at h2
  exact hcn ((hu n hnM).mul_right_eq_zero.1 h2)

include hstab hclosed ha hb hb0 hϑ hah hbh hJ hu hregϑ in
/-- `ϑ_op` preserves `W ∩ T^{≥M}`. -/
theorem varth_mem {u : TV 𝕜} (huW : u ∈ W) (hu' : Ge M u) : rhoK β' M (varth a b) u ∈ W := by
  have hz : actK β' a u ∈ W := hstab a ha u huW
  have hzge : Ge (M + h₀) (actK β' a u) := ge_act _ (HasLowestShift.lowerBd hah) hu'
  obtain ⟨v', hv'W, hv'ge, hv'⟩ := step3 β' hstab hclosed hb hbh hJ hu le_rfl hz hzge
  have hv : Ge M (rhoK β' M (varth a b) u) := rhoK_ge β' le_rfl (low_varth hϑ) hu'
  have heq : rhoK β' M (varth a b) u = v' := by
    have := b_inj β' hbh hu (x := rhoK β' M (varth a b) u - v')
      (fun m hm => by rw [cf_sub, hv m hm, hv'ge m hm, sub_zero])
      (by rw [map_sub, b_varth β' hb0 hϑ hregϑ hu', ← actK_apply] at *; rw [hv', sub_self])
    exact sub_eq_zero.1 this
  rw [heq]; exact hv'W

/-- The `j`-th Lagrange factor `(ϑ_op + β' + j)`. -/
def lag (M : ℤ) (ϑ : H1Skew.SX) (j : ℤ) : TV 𝕜 →ₗ[𝕜] TV 𝕜 :=
  rhoK β' M ϑ + (β' + (j : 𝕜)) • LinearMap.id

include hϑ heig hC hregϑ hregC in
theorem lag_cvec {n j : ℤ} (hn : M ≤ n) :
    lag β' M (varth a b) j (cvec β' C n) = ((j - n : ℤ) : ℂ) • cvec β' C n := by
  rw [lag, LinearMap.add_apply, varth_cvec β' hϑ heig hC hregϑ hregC hn, LinearMap.smul_apply,
    LinearMap.id_apply, ← add_smul]
  rw [show -(β' + (n : 𝕜)) + (β' + (j : 𝕜)) = algebraMap ℂ 𝕜 ((j - n : ℤ) : ℂ) by
    push_cast; simp only [map_sub, map_intCast]; ring]
  exact algebraMap_smul 𝕜 _ _

include hϑ heig hC hregϑ hregC in
/-- The projection step: one more Lagrange factor. -/
theorem proj_step {n K j : ℤ} (hn : M ≤ n) (hnK : n ≤ K) {u : TV 𝕜} (d : ℤ → 𝕜)
    (hu : Ge K (u - ∑ m ∈ Finset.Ico n K, d m • cvec β' C m)) :
    Ge K (lag β' M (varth a b) j u -
      ∑ m ∈ Finset.Ico n K, (((j - m : ℤ) : ℂ) • d m) • cvec β' C m) := by
  have hK : M ≤ K := le_trans hn hnK
  have hlin : lag β' M (varth a b) j u - ∑ m ∈ Finset.Ico n K, (((j - m : ℤ) : ℂ) • d m) •
      cvec β' C m = lag β' M (varth a b) j (u - ∑ m ∈ Finset.Ico n K, d m • cvec β' C m) := by
    rw [map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [map_smul, lag_cvec β' hϑ heig hC hregϑ hregC (le_trans hn (Finset.mem_Ico.1 hm).1),
      smul_comm, smul_assoc]
  rw [hlin, lag, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
  exact ge_add (rhoK_ge β' hK (low_varth hϑ) hu) (ge_smulK _ hu)

include hstab hclosed ha hb hb0 hϑ heig hC hah hbh hJ hu hregϑ hregC in
/-- **Lemma `lem:prod`**: `w ∈ W ∩ T^{≥n}` (`n ≥ M`) gives `Indicial.cf w n • C t^{β'+n} ∈ W`. -/
theorem lem_prod {n : ℤ} (hn : M ≤ n) {w : TV 𝕜} (hwW : w ∈ W) (hwge : Ge n w) :
    Indicial.cf w n • cvec β' C n ∈ W := by
  apply hclosed
  intro K₀
  set K := max K₀ (n + 1)
  have hnK : n < K := by omega
  obtain ⟨d, hd⟩ := exists_coords_cvec β' hC (hregC.mono hn) hwge K
  -- the coefficient at `n`
  have hdn : d n = Indicial.cf w n := by
    have := hd n hnK
    rw [cf_sub, sub_eq_zero, cf_sum] at this
    rw [this, Finset.sum_eq_single n]
    · rw [cf_smulK, cf_cvec_self β' hC, mul_one]
    · intro m hm hmn
      rw [cf_smulK, cvec_ge β' hC m n (lt_of_le_of_ne (Finset.mem_Ico.1 hm).1 (Ne.symm hmn)),
        mul_zero]
    · intro h; exact absurd (Finset.mem_Ico.2 ⟨le_rfl, hnK⟩) h
  -- iterate the Lagrange factors over `S`
  have hiter : ∀ S : Finset ℤ, (∀ j ∈ S, n < j) → ∃ z ∈ W, Ge n z ∧
      Ge K (z - ∑ m ∈ Finset.Ico n K,
        ((∏ j ∈ S, (((j - m : ℤ) : ℂ) / ((j - n : ℤ) : ℂ))) • d m) • cvec β' C m) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨w, hwW, hwge, by simpa using hd⟩
    | insert j S hjS ih =>
      intro hS
      obtain ⟨z, hzW, hzge, hz⟩ := ih fun i hi => hS i (Finset.mem_insert_of_mem hi)
      have hjn : n < j := hS j (Finset.mem_insert_self _ _)
      have hc : ((j - n : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (show j - n ≠ 0 by omega)
      refine ⟨(((j - n : ℤ) : ℂ))⁻¹ • lag β' M (varth a b) j z, ?_, ?_, ?_⟩
      · have h1 := varth_mem β' hstab hclosed ha hb hb0 hϑ hah hbh hJ hu hregϑ hzW
          (ge_mono hn hzge)
        refine (W.restrictScalars ℂ).smul_mem _ ?_
        rw [lag, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
        exact W.add_mem h1 (W.smul_mem _ hzW)
      · rw [lag, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
        exact ge_smul _ (ge_add (rhoK_ge β' hn (low_varth hϑ) hzge) (ge_smulK _ hzge))
      · have h2 := proj_step β' hϑ heig hC hregϑ hregC (j := j) hn hnK.le _ hz
        have h3 := ge_smul (((j - n : ℤ) : ℂ))⁻¹ h2
        rw [smul_sub, Finset.smul_sum] at h3
        convert h3 using 3 with m hm
        rw [Finset.prod_insert hjS]
        simp only [smul_assoc, smul_smul]
        congr 1
        field_simp
  obtain ⟨z, hzW, -, hz⟩ := hiter (Finset.Ioo n K) (fun j hj => (Finset.mem_Ioo.1 hj).1)
  refine ⟨z, hzW, ?_⟩
  refine ge_mono (show K₀ ≤ K from le_max_left _ _) ?_
  have hsum : ∑ m ∈ Finset.Ico n K,
      ((∏ j ∈ Finset.Ioo n K, (((j - m : ℤ) : ℂ) / ((j - n : ℤ) : ℂ))) • d m) • cvec β' C m =
      d n • cvec β' C n := by
    rw [Finset.sum_eq_single n]
    · rw [Finset.prod_eq_one (fun j hj => by
        have : ((j - n : ℤ) : ℂ) ≠ 0 := by
          exact_mod_cast (show j - n ≠ 0 by have := (Finset.mem_Ioo.1 hj).1; omega)
        exact div_self this), one_smul]
    · intro m hm hmn
      have hm' : m ∈ Finset.Ioo n K := Finset.mem_Ioo.2
        ⟨lt_of_le_of_ne (Finset.mem_Ico.1 hm).1 (Ne.symm hmn), (Finset.mem_Ico.1 hm).2⟩
      rw [Finset.prod_eq_zero hm' (by simp), zero_smul, zero_smul]
    · intro h; exact absurd (Finset.mem_Ico.2 ⟨le_rfl, hnK⟩) h
  rw [hsum, hdn] at hz
  have := ge_smul (-1 : ℂ) hz
  rwa [neg_one_smul, neg_sub] at this

include hstab hclosed ha hb hb0 hϑ heig hC hah hbh hJ hu hregϑ hregC in
/-- `a ∈ J_n ⇒ a • C t^{β'+n} ∈ W` (`n ≥ M`). -/
theorem cvec_mem_of_J {n : ℤ} (hn : M ≤ n) {c : 𝕜} (hc : c ∈ Jn W n) : c • cvec β' C n ∈ W := by
  obtain ⟨w, hwW, hwge, rfl⟩ := hc
  exact lem_prod β' hstab hclosed ha hb hb0 hϑ heig hC hah hbh hJ hu hregϑ hregC hn hwW hwge

include hstab hclosed ha hb hb0 hϑ heig hC hah hbh hJ hu hregϑ hregC in
/-- **Peeling**: `x ∈ W ∩ T^{≥n₀}` is `Σ_{j<k} c_j C t^{β'+n₀+j}` modulo `W ∩ T^{≥n₀+k}`, with
`c_j ∈ J_{n₀+j}`. -/
theorem peel {n₀ : ℤ} (hn₀ : M ≤ n₀) {x : TV 𝕜} (hxW : x ∈ W) (hx : Ge n₀ x) (k : ℕ) :
    ∃ c : ℕ → 𝕜, (∀ j : ℕ, c j ∈ Jn W (n₀ + j)) ∧
      (x - ∑ j ∈ Finset.range k, c j • cvec β' C (n₀ + (j : ℕ))) ∈ W ∧
      Ge (n₀ + k) (x - ∑ j ∈ Finset.range k, c j • cvec β' C (n₀ + (j : ℕ))) := by
  induction k with
  | zero => exact ⟨fun _ => 0, fun _ => (Jn W _).zero_mem, by simpa using hxW, by simpa using hx⟩
  | succ k ih =>
    obtain ⟨c, hcJ, hrW, hrge⟩ := ih
    set r := x - ∑ j ∈ Finset.range k, c j • cvec β' C (n₀ + (j : ℕ))
    set d := Indicial.cf r (n₀ + k)
    have hd : d ∈ Jn W (n₀ + k) := ⟨r, hrW, hrge, rfl⟩
    refine ⟨fun j => if j = k then d else c j, fun j => ?_, ?_, ?_⟩
    · by_cases hj : j = k
      · simp only [hj, if_true]; exact hd
      · simp only [hj, if_false]; exact hcJ j
    · have hsum : ∑ j ∈ Finset.range (k + 1), (if j = k then d else c j) • cvec β' C (n₀ + (j : ℕ)) =
          ∑ j ∈ Finset.range k, c j • cvec β' C (n₀ + (j : ℕ)) + d • cvec β' C (n₀ + k) := by
        rw [Finset.sum_range_succ, if_pos rfl]
        congr 1
        exact Finset.sum_congr rfl fun j hj => by
          rw [if_neg (by simp at hj; omega)]
      rw [hsum, ← sub_sub]
      exact W.sub_mem hrW (cvec_mem_of_J β' hstab hclosed ha hb hb0 hϑ heig hC hah hbh hJ hu
        hregϑ hregC (by omega) hd)
    · have hsum : ∑ j ∈ Finset.range (k + 1), (if j = k then d else c j) • cvec β' C (n₀ + (j : ℕ)) =
          ∑ j ∈ Finset.range k, c j • cvec β' C (n₀ + (j : ℕ)) + d • cvec β' C (n₀ + k) := by
        rw [Finset.sum_range_succ, if_pos rfl]
        congr 1
        exact Finset.sum_congr rfl fun j hj => by
          rw [if_neg (by simp at hj; omega)]
      rw [hsum, ← sub_sub]
      intro m hm
      rw [cf_sub, cf_smulK]
      rcases lt_or_eq_of_le (show m ≤ n₀ + k by push_cast at hm; omega) with h1 | h1
      · rw [hrge m h1, cvec_ge β' hC _ m h1, mul_zero, sub_zero]
      · rw [h1, cf_cvec_self β' hC, mul_one, sub_self]

end prod

end DC1.Sec5B
