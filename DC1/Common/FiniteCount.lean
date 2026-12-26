import DC1.Found.API
import DC1.Common.WeylHom
import DC1.Common.Bernstein
import DC1.Common.Denom

/-!
# The Bernstein count of Lemma `C:lem:finite` (left)

For `y ∈ 𝒞`, choose `d ≠ 0` with `d I ⊂ A` (common left denominator of the generators of `I`).
For `X ∈ End(I)` there is `c` with: `x ∈ I`, `d x ∈ F_N` ⇒ `d X x ∈ F_{N+c}` (`endI_step`).
If `z_1, …, z_r` are left independent over `E`, take `s ≠ 0` with `z_k s ∈ I` (common right
denominator of the `i₀⁻¹ z_k`), and count the `ℂ`-independent elements `d Q^i P^j z_k s`,
`i, j ≤ n`, inside `ιA (F_{D + C n})`: `r (n+1)^2 ≤ (D + C n + 1)^2` for all `n`, so `r ≤ C^2`.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis

/-- `ιA` as a `ℂ`-linear map. -/
def ιAlin : A →ₗ[ℂ] 𝒟 := ({ ιA with commutes' := fun _ => rfl } : A →ₐ[ℂ] 𝒟).toLinearMap

theorem ιAlin_apply (a : A) : ιAlin a = ιA a := rfl

/-- `d x ∈ ιA (F_N)`. -/
def InF (d : A) (N : ℕ) (x : 𝒟) : Prop := ∃ a ∈ BF.F N, ιA d * x = ιA a

theorem InF.mono {d : A} {N N' : ℕ} {x : 𝒟} (h : InF d N x) (hN : N ≤ N') : InF d N' x := by
  obtain ⟨a, ha, hax⟩ := h
  exact ⟨a, BF.mono hN ha, hax⟩

theorem endI_step {I : Submodule Aᵐᵒᵖ 𝒟} {d : A} (hd : d ≠ 0)
    (hdI : ∀ x ∈ I, ∃ a : A, ιA d * x = ιA a) {X : 𝒟} (hX : X ∈ EndI I) :
    ∃ c : ℕ, ∀ (N : ℕ) (x : 𝒟), x ∈ I → InF d N x → InF d (N + c) (X * x) := by
  obtain ⟨w, u, hu, huw⟩ := exists_left_frac (ιA d * X * (ιA d)⁻¹)
  obtain ⟨c, hc⟩ := BF.exists_mem_of_directed w
  refine ⟨c, fun N x hx ⟨a, ha, hax⟩ => ?_⟩
  obtain ⟨a', ha'⟩ := hdI (X * x) (hX x hx)
  refine ⟨a', ?_, ha'⟩
  have key : u * a' = w * a := by
    apply ιA_injective
    rw [map_mul, map_mul, ← ha', ← huw, ← hax]
    have hdne : ιA d ≠ 0 := ιA_ne_zero hd
    simp only [mul_assoc, inv_mul_cancel_left₀ hdne]
  apply BF_mem_of_mul_mem hu
  rw [key, add_comm]
  exact BF.mul_mem_add hc ha

theorem endI_pow_step {I : Submodule Aᵐᵒᵖ 𝒟} {d : A} {X : 𝒟} (hX : X ∈ EndI I) {c : ℕ}
    (hc : ∀ (N : ℕ) (x : 𝒟), x ∈ I → InF d N x → InF d (N + c) (X * x)) :
    ∀ (i N : ℕ) (x : 𝒟), x ∈ I → InF d N x → X ^ i * x ∈ I ∧ InF d (N + c * i) (X ^ i * x) := by
  intro i
  induction i with
  | zero => intro N x hx h; simpa using ⟨hx, h⟩
  | succ i ih =>
    intro N x hx h
    obtain ⟨h1, h2⟩ := ih N x hx h
    rw [pow_succ', mul_assoc]
    refine ⟨hX _ h1, ?_⟩
    have := hc _ _ h1 h2
    rwa [show N + c * (i + 1) = N + c * i + c by ring]

theorem arith_bound (r C D : ℕ) (h : ∀ n : ℕ, r * (n + 1) ^ 2 ≤ (D + C * n + 1) ^ 2) :
    r ≤ C ^ 2 := by
  by_contra hr
  push Not at hr
  set K := D + 1
  have h' := h (2 * C * K + K + 1)
  have hr' : C ^ 2 + 1 ≤ r := hr
  set n := 2 * C * K + K + 1 with hn
  have e : D + C * n + 1 = C * n + K := by omega
  rw [e] at h'
  have h1 : (C ^ 2 + 1) * (n + 1) ^ 2 ≤ r * (n + 1) ^ 2 := Nat.mul_le_mul_right _ hr'
  have hKn : K ≤ n := by omega
  have h2 : K * K ≤ K * n := Nat.mul_le_mul_left _ hKn
  nlinarith

theorem sum_rearrange {ι κ : Type*} [Fintype ι] [Fintype κ] (g : ι × κ → ℂ) (m : κ → 𝒟)
    (z : ι → 𝒟) (L R : 𝒟) :
    ∑ p, g p • (L * (m p.2 * (z p.1 * R))) = L * (∑ k, (∑ q, g (k, q) • m q) * z k) * R := by
  rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
  simp only [mul_assoc]

/-- Left independence over `E` bounds the number of elements: the core count. -/
theorem card_le_of_linIndep (y : CElt) {d : A} (hd : d ≠ 0)
    (hdI : ∀ x ∈ y.I, ∃ a : A, ιA d * x = ιA a) {cP cQ : ℕ}
    (hcP : ∀ (N : ℕ) (x : 𝒟), x ∈ y.I → InF d N x → InF d (N + cP) (y.P * x))
    (hcQ : ∀ (N : ℕ) (x : 𝒟), x ∈ y.I → InF d N x → InF d (N + cQ) (y.Q * x))
    {ι : Type*} [Fintype ι] (z : ι → 𝒟) (hz : LinearIndependent y.E z) :
    Fintype.card ι ≤ (cP + cQ) ^ 2 := by
  classical
  -- `s ≠ 0` with `z_k s ∈ I`
  obtain ⟨i0, hi0, hi0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot y.frac.2
  obtain ⟨s0, hs0, hs0T⟩ := exists_right_denom (Finset.univ.image (fun k => i0⁻¹ * z k))
  have hxI : ∀ k, z k * ιA s0 ∈ y.I := by
    intro k
    obtain ⟨a, ha⟩ := hs0T _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have : z k * ιA s0 = MulOpposite.op a • i0 := by
      rw [op_smul_def, ← ha, mul_assoc, mul_inv_cancel_left₀ hi0ne]
    rw [this]
    exact y.I.smul_mem _ hi0
  have hx : ∀ k, ∃ N, InF d N (z k * ιA s0) := by
    intro k
    obtain ⟨a, ha⟩ := hdI _ (hxI k)
    obtain ⟨N, hN⟩ := BF.exists_mem_of_directed a
    exact ⟨N, a, hN, ha⟩
  choose Dk hDk using hx
  set D := Finset.univ.sup Dk
  have hD : ∀ k, InF d D (z k * ιA s0) := fun k =>
    (hDk k).mono (Finset.le_sup (Finset.mem_univ k))
  -- `φ : A → 𝒟`, `t ↦ Q`, `∂ ↦ P`, is injective (`A` is simple)
  let φ : A →ₐ[ℂ] 𝒟 := weylHom y.Q y.P y.comm
  have hφ : Function.Injective φ :=
    @RingHom.injective A 𝒟 _ (Weyl.Simplicity.isSimpleRing_weylAlg ℂ 1) _ _ φ.toRingHom
  have hφm : ∀ i j : ℕ, φ (tA ^ i * dA ^ j) = y.Q ^ i * y.P ^ j := by
    intro i j; simp [φ]
  apply arith_bound _ (cP + cQ) D
  intro n
  set M := D + (cP + cQ) * n
  -- `d Q^i P^j z_k s ∈ ιA (F_M)` for `i, j ≤ n`
  have hvF : ∀ p : ι × (Fin (n + 1) × Fin (n + 1)),
      InF d M ((y.Q ^ (p.2.1 : ℕ) * y.P ^ (p.2.2 : ℕ)) * (z p.1 * ιA s0)) := by
    rintro ⟨k, i, j⟩
    obtain ⟨h1, h2⟩ := endI_pow_step y.P_mem hcP j D _ (hxI k) (hD k)
    obtain ⟨_, h4⟩ := endI_pow_step y.Q_mem hcQ i _ _ h1 h2
    rw [mul_assoc]
    refine h4.mono ?_
    have hi := i.2
    have hj := j.2
    simp only [M]
    nlinarith
  choose a haF hav using hvF
  -- the `a p` are `ℂ`-independent in `A`
  have hv : LinearIndependent ℂ a := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    let c : ι → A := fun k => ∑ q : Fin (n + 1) × Fin (n + 1),
      g (k, q) • (tA ^ (q.1 : ℕ) * dA ^ (q.2 : ℕ))
    have hc : ∀ k, φ (c k) = ∑ q : Fin (n + 1) × Fin (n + 1),
        g (k, q) • (y.Q ^ (q.1 : ℕ) * y.P ^ (q.2 : ℕ)) := by
      intro k
      simp only [c, map_sum, map_smul, hφm]
    have hsum : ιA (∑ p, g p • a p) = ιA d * (∑ k, φ (c k) * z k) * ιA s0 := by
      rw [← ιAlin_apply, map_sum]
      simp only [map_smul, ιAlin_apply, ← hav, hc]
      exact sum_rearrange g (fun q => y.Q ^ (q.1 : ℕ) * y.P ^ (q.2 : ℕ)) z (ιA d) (ιA s0)
    rw [hg, map_zero] at hsum
    have hb0 : ∑ k, φ (c k) * z k = 0 := by
      rcases mul_eq_zero.mp hsum.symm with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h (ιA_ne_zero hd)
        · exact h
      · exact absurd h (ιA_ne_zero hs0)
    have hbE : ∀ k, φ (c k) ∈ y.E := by
      intro k
      rw [hc]
      apply Subfield.subset_closure
      refine Subalgebra.sum_mem _ fun q _ => Subalgebra.smul_mem _ ?_ _
      refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ?_ _) (Subalgebra.pow_mem _ ?_ _)
      · exact Algebra.subset_adjoin (by simp)
      · exact Algebra.subset_adjoin (by simp)
    have hbk := Fintype.linearIndependent_iffₛ.mp hz (fun k => ⟨φ (c k), hbE k⟩) 0 (by
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
      exact hb0)
    rintro ⟨k, q⟩
    have hck : c k = 0 := hφ (by rw [map_zero]; exact congrArg Subtype.val (hbk k))
    exact Fintype.linearIndependent_iff.mp (linIndep_tpow_dpow n) (fun q => g (k, q)) hck q
  -- the count in `A`
  have hvW : Submodule.span ℂ (Set.range a) ≤ Submodule.span ℂ (Set.range (gBF M)) := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact BF_le_span M (haF p)
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (gBF M))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have h1 := finrank_span_eq_card hv
  have h2 := Submodule.finrank_mono hvW
  have h3 := finrank_range_le_card (R := ℂ) (gBF M)
  rw [card_gBF] at h3
  simp only [Fintype.card_prod, Fintype.card_fin] at h1
  change Module.finrank ℂ (Submodule.span ℂ (Set.range (gBF M))) ≤ _ at h3
  calc Fintype.card ι * (n + 1) ^ 2 = Fintype.card ι * ((n + 1) * (n + 1)) := by ring
    _ ≤ (M + 1) ^ 2 := by rw [← h1]; exact h2.trans h3

end DC1
