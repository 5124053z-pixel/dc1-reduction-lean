import DC1.H1.Band

/-!
# Steps 1–3 of Lemma `C:lem:twlat`: traces on finite truncations

* `trace_scale` (Step 1): for a finite piece `G ⊂ ℂ((ξ))` (coefficients in `[k₀, k₁)`) stable under
  `R_λ`, `tr(R_λ|G) = Σ_{n ∈ Λ(G)} λ^n`. (Instead of the echelon basis: the coefficient map
  `G → ℂ^{Λ(G)}` is bijective — injective by orders, surjective as the matrix of elements of
  distinct orders is triangular — and intertwines `R_λ` with a diagonal map.)
* `trace_piece` (Step 3): the boundary traces are sums over the window `[N-r, N)`.
* `trace_identity_poly` : `Σ_{n ∈ Λ, n < N} λ^n = λ^N 𝒬(N)` for `N ≥ M + r`.
-/

noncomputable section

namespace DC1

open Polynomial
open DC1.HalfInt (LS positions)
open DC1.H1Band

namespace H1Trace

/-! ## Step 1: the trace of `R_λ` on a finite piece -/

section ScaleTrace

variable (G : Submodule ℂ LS) (k₀ k₁ : ℤ)

open Classical in
/-- The positions of `G` in `[k₀, k₁)`. -/
def posF : Finset ℤ := (Finset.Ico k₀ k₁).filter (· ∈ positions G)

variable {G k₀ k₁}

theorem order_mem_posF (hlo : G ≤ ballLS k₀) (hhi : G ≤ polyLT k₁) {u : LS} (hu : u ∈ G)
    (hu0 : u ≠ 0) : u.order ∈ posF G k₀ k₁ := by
  classical
  unfold posF
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨(HahnSeries.le_order_iff_forall hu0).2 fun j hj => hlo hu j hj, ?_⟩, ⟨u, hu, hu0, rfl⟩⟩
  by_contra h
  exact hu0 (HahnSeries.coeff_order_eq_zero.1 (hhi hu _ (by omega)))

/-- The coefficient map `G → ℂ^{Λ(G)}`. -/
def coeffMap (G : Submodule ℂ LS) (k₀ k₁ : ℤ) : G →ₗ[ℂ] (posF G k₀ k₁ → ℂ) where
  toFun u n := (u : LS).coeff n
  map_add' u v := by funext n; simp
  map_smul' c u := by funext n; simp

theorem coeffMap_injective (hlo : G ≤ ballLS k₀) (hhi : G ≤ polyLT k₁) :
    Function.Injective (coeffMap G k₀ k₁) := by
  refine (LinearMap.ker_eq_bot (M := G) (M₂ := posF G k₀ k₁ → ℂ)).1
    ((LinearMap.ker_eq_bot' (M := G) (M₂ := posF G k₀ k₁ → ℂ)).2 fun u hu => ?_)
  by_contra h
  have hu0 : (u : LS) ≠ 0 := fun h' => h (Subtype.ext h')
  have hmem := order_mem_posF hlo hhi u.2 hu0
  have := congrFun hu ⟨_, hmem⟩
  exact hu0 (HahnSeries.coeff_order_eq_zero.1 this)

theorem coeffMap_surjective :
    Function.Surjective (coeffMap G k₀ k₁) := by
  classical
  set Λ := posF G k₀ k₁
  have hpos : ∀ n : Λ, ∃ w : LS, w ∈ G ∧ w ≠ 0 ∧ w.order = n := fun n => by
    have := n.2
    unfold Λ posF at this
    exact (Finset.mem_filter.1 this).2
  choose w hwG hw0 hword using hpos
  let A : Matrix Λ Λ ℂ := fun n m => (w n).coeff m
  have htri : A.IsUpperTriangular := by
    intro n m hmn
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hword]; exact hmn)
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular htri, Finset.prod_ne_zero_iff]
    intro n _
    show (w n).coeff n ≠ 0
    rw [← hword n]
    exact fun h => hw0 n (HahnSeries.coeff_order_eq_zero.1 h)
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hdet)
  intro t
  obtain ⟨x, hx⟩ := Matrix.vecMul_surjective_iff_isUnit.2 hunit t
  refine ⟨∑ n : Λ, x n • ⟨w n, hwG n⟩, ?_⟩
  funext m
  rw [← hx]
  simp only [coeffMap, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, Submodule.coe_smul,
    HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, Matrix.vecMul, dotProduct, A]

theorem finiteDimensional_of_bounds (hlo : G ≤ ballLS k₀) (hhi : G ≤ polyLT k₁) :
    FiniteDimensional ℂ G :=
  Module.Finite.of_injective (coeffMap G k₀ k₁) (coeffMap_injective hlo hhi)

open Classical in
/-- **Step 1** of `C:lem:twlat`: `tr(R_λ|G) = Σ_{n ∈ Λ(G) ∩ [k₀,k₁)} λ^n`. -/
theorem trace_scale (l : ℂ) (hlo : G ≤ ballLS k₀) (hhi : G ≤ polyLT k₁)
    (hR : ∀ u ∈ G, scaleLS l u ∈ G) :
    LinearMap.trace ℂ G ((scaleLS l).restrict hR) = ∑ n ∈ posF G k₀ k₁, l ^ n := by
  have := finiteDimensional_of_bounds hlo hhi
  set e : G ≃ₗ[ℂ] (posF G k₀ k₁ → ℂ) := LinearEquiv.ofBijective (coeffMap G k₀ k₁)
    ⟨coeffMap_injective hlo hhi, coeffMap_surjective⟩
  refine (LinearMap.trace_conj' (R := ℂ) (M := G) (N := posF G k₀ k₁ → ℂ)
    ((scaleLS l).restrict hR) e).symm.trans ?_
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _), Matrix.trace, ← Finset.sum_coe_sort (posF G k₀ k₁)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    LinearEquiv.conj_apply_apply]
  have h1 : e (e.symm (Pi.single n 1)) = Pi.single n 1 := e.apply_symm_apply _
  set v := e.symm (Pi.single n 1)
  have hv : (v : LS).coeff n = 1 := by
    have := congrFun h1 n
    rw [Pi.single_eq_same] at this
    exact this
  show (scaleLS l (v : LS)).coeff n = l ^ (n : ℤ)
  rw [scaleLS_coeff, hv, mul_one]

end ScaleTrace

/-! ## The data of Lemma `C:lem:twlat` on `ℂ((ξ))` -/

/-- `X, Y` band operators with `[X, Y] = 1`, commuting with `R_λ`, and a lattice
`ξ^M ℂ[[ξ]] ⊂ 𝓛 ⊂ ξ^{-M} ℂ[[ξ]]` stable under `X, Y, R_λ`. -/
structure TwData (l : ℂ) where
  hl : l ≠ 0
  X : LS →ₗ[ℂ] LS
  Y : LS →ₗ[ℂ] LS
  r : ℕ
  PX : ℤ → ℂ[X]
  PY : ℤ → ℂ[X]
  bX : IsBand X r PX
  bY : IsBand Y r PY
  comm : X * Y - Y * X = 1
  RX : ∀ v, scaleLS l (X v) = X (scaleLS l v)
  RY : ∀ v, scaleLS l (Y v) = Y (scaleLS l v)
  L : Submodule ℂ LS
  M : ℕ
  lo : ballLS M ≤ L
  hi : L ≤ ballLS (-(M : ℤ))
  stX : ∀ u ∈ L, X u ∈ L
  stY : ∀ u ∈ L, Y u ∈ L
  stR : ∀ u ∈ L, scaleLS l u ∈ L

namespace TwData

variable {l : ℂ} (D : TwData l) (N : ℤ)

/-- `F_N = 𝓛 ∩ {coefficients vanish at `m ≥ N`}`. -/
def F : Submodule ℂ LS := D.L ⊓ polyLT N

theorem F_lo : D.F N ≤ ballLS (-(D.M : ℤ)) := fun _ hu => D.hi hu.1

theorem F_hi : D.F N ≤ polyLT N := fun _ hu => hu.2

theorem F_R : ∀ u ∈ D.F N, scaleLS l u ∈ D.F N := fun u hu =>
  ⟨D.stR u hu.1, fun m hm => by rw [scaleLS_coeff, hu.2 m hm, mul_zero]⟩

instance : FiniteDimensional ℂ (D.F N) := finiteDimensional_of_bounds (D.F_lo N) (D.F_hi N)

variable {N}

theorem truncLS_mem (hN : (D.M : ℤ) ≤ N) {u : LS} (hu : u ∈ D.L) : truncLS N u ∈ D.F N := by
  refine ⟨?_, truncLS_mem_polyLT N u⟩
  have h1 : u - truncLS N u ∈ D.L := D.lo (ballLS_anti hN (sub_truncLS_mem N u))
  have := D.L.sub_mem hu h1
  rwa [sub_sub_cancel] at this

theorem single_mem {a : ℤ} (ha : (D.M : ℤ) ≤ a) (ha' : a < N) :
    HahnSeries.single a (1 : ℂ) ∈ D.F N := by
  refine ⟨D.lo fun m hm => ?_, fun m hm => ?_⟩
  · rw [HahnSeries.coeff_single, if_neg (by omega)]
  · rw [HahnSeries.coeff_single, if_neg (by omega)]

/-- The inclusion `F_N → 𝓛`. -/
def iF (N : ℤ) : D.F N →ₗ[ℂ] D.L := Submodule.inclusion inf_le_left

/-- The projection `𝓛 → F_N` along `ξ^N ℂ[[ξ]]`. -/
def pF (hN : (D.M : ℤ) ≤ N) : D.L →ₗ[ℂ] D.F N :=
  ((truncLS N).comp D.L.subtype).codRestrict (D.F N) fun u => D.truncLS_mem hN u.2

theorem pF_iF (hN : (D.M : ℤ) ≤ N) : D.pF hN ∘ₗ D.iF N = LinearMap.id := by
  ext u : 1
  apply Subtype.ext
  ext m
  show (truncLS N (u : LS)).coeff m = (u : LS).coeff m
  rw [truncLS_coeff]
  split_ifs with h
  · rfl
  · rw [u.2.2 m (by omega)]

/-- The restrictions of `X, Y, R_λ` to `𝓛`. -/
def XV : D.L →ₗ[ℂ] D.L := D.X.restrict D.stX
def YV : D.L →ₗ[ℂ] D.L := D.Y.restrict D.stY
def RV : D.L →ₗ[ℂ] D.L := (scaleLS l).restrict D.stR

theorem RXV : D.RV * D.XV = D.XV * D.RV := by
  ext u : 1; apply Subtype.ext; exact D.RX u

theorem RYV : D.RV * D.YV = D.YV * D.RV := by
  ext u : 1; apply Subtype.ext; exact D.RY u

theorem Rp (hN : (D.M : ℤ) ≤ N) :
    D.RV ∘ₗ D.iF N ∘ₗ D.pF hN = D.iF N ∘ₗ D.pF hN ∘ₗ D.RV := by
  ext u : 1; apply Subtype.ext; exact scaleLS_truncLS l N u

theorem pRi (hN : (D.M : ℤ) ≤ N) :
    D.pF hN ∘ₗ D.RV ∘ₗ D.iF N = (scaleLS l).restrict (D.F_R N) := by
  ext u : 1
  apply Subtype.ext
  ext m
  show (truncLS N (scaleLS l (u : LS))).coeff m = (scaleLS l (u : LS)).coeff m
  rw [truncLS_coeff]
  split_ifs with h
  · rfl
  · rw [scaleLS_coeff, u.2.2 m (by omega), mul_zero]

/-- The coefficients in the window `[N - r, N)`. -/
def πw (N : ℤ) : D.F N →ₗ[ℂ] (Finset.Ico (N - D.r) N → ℂ) where
  toFun u a := (u : LS).coeff a
  map_add' u v := by funext a; simp
  map_smul' c u := by funext a; simp

/-- Monomials in the window `[N - r, N)`. -/
def ιw (hN : (D.M : ℤ) + D.r ≤ N) : (Finset.Ico (N - D.r) N → ℂ) →ₗ[ℂ] D.F N :=
  LinearMap.codRestrict (D.F N)
    (∑ a : Finset.Ico (N - D.r) N, (LinearMap.proj a).smulRight (HahnSeries.single (a : ℤ) (1 : ℂ)))
    fun x => by
      rw [LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [LinearMap.smulRight_apply]
      have ha := Finset.mem_Ico.1 a.2
      exact Submodule.smul_mem _ _ (D.single_mem (by omega) ha.2)

theorem ιw_apply (hN : (D.M : ℤ) + D.r ≤ N) (x : Finset.Ico (N - D.r) N → ℂ) :
    ((D.ιw hN x : D.F N) : LS) = ∑ a : Finset.Ico (N - D.r) N, x a • HahnSeries.single (a : ℤ) 1 := by
  simp [ιw, LinearMap.sum_apply]

theorem ιw_single (hN : (D.M : ℤ) + D.r ≤ N) (a : Finset.Ico (N - D.r) N) :
    ((D.ιw hN (Pi.single a 1) : D.F N) : LS) = HahnSeries.single (a : ℤ) 1 := by
  classical
  rw [ιw_apply, Finset.sum_eq_single a]
  · rw [Pi.single_eq_same, one_smul]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb]
    ext m; rw [HahnSeries.coeff_smul, smul_eq_mul, zero_mul, HahnSeries.coeff_zero]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- **Step 3** of `C:lem:twlat`: a boundary trace is a sum over the window `[N - r, N)`. -/
theorem trace_piece (hN : (D.M : ℤ) + D.r ≤ N) (A B : LS →ₗ[ℂ] LS) (PA PB : ℤ → ℂ[X])
    (bA : IsBand A D.r PA) (bB : IsBand B D.r PB) (stA : ∀ u ∈ D.L, A u ∈ D.L)
    (stB : ∀ u ∈ D.L, B u ∈ D.L) (q : D.L →ₗ[ℂ] D.L)
    (hq : ∀ v : D.L, ((q v : D.L) : LS) = (v : LS) - truncLS N v) :
    LinearMap.trace ℂ (D.F N) (D.pF (N := N) (by omega) ∘ₗ D.RV ∘ₗ A.restrict stA ∘ₗ q ∘ₗ
        B.restrict stB ∘ₗ D.iF N) =
      ∑ a ∈ Finset.Ico (N - D.r) N, l ^ a *
        ∑ b ∈ Finset.Ico N (a + D.r + 1), (PA (a - b)).eval (b : ℂ) * (PB (b - a)).eval (a : ℂ) := by
  classical
  set T := D.pF (N := N) (by omega) ∘ₗ D.RV ∘ₗ A.restrict stA ∘ₗ q ∘ₗ B.restrict stB ∘ₗ D.iF N
  have hT : ∀ u : D.F N, ((T u : D.F N) : LS) =
      truncLS N (scaleLS l (A (B u - truncLS N (B u)))) := by
    intro u
    show truncLS N (scaleLS l (A ((q (B.restrict stB (D.iF N u)) : D.L) : LS))) = _
    rw [hq]; rfl
  have hlow : ∀ u : D.F N, ∀ m < N - D.r, ((T u : D.F N) : LS).coeff m = 0 := by
    intro u m hm
    rw [hT, truncLS_coeff]
    split_ifs
    · rw [scaleLS_coeff, bA.mem (sub_truncLS_mem N _) m hm, mul_zero]
    · rfl
  have hfac : T = D.ιw hN ∘ₗ (D.πw N ∘ₗ T) := by
    ext u : 1
    apply Subtype.ext
    show ((T u : D.F N) : LS) = ((D.ιw hN (D.πw N (T u)) : D.F N) : LS)
    rw [ιw_apply]
    ext m
    rw [HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, HahnSeries.coeff_single, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    by_cases hm : m ∈ Finset.Ico (N - D.r) N
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp only [if_true]; rfl
      · intro b _ hb
        rw [if_neg]
        intro h; exact hb (Subtype.ext h.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun a _ => if_neg fun h => hm (by rw [h]; exact a.2)]
      rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hm
      rcases hm with hm | hm
      · exact hlow u m hm
      · exact (T u).2.2 m hm
  have : Module.Free ℂ (D.F N) := Module.Free.of_divisionRing ℂ (D.F N)
  rw [hfac, LinearMap.trace_comp_comm' (M := D.F N) (N := Finset.Ico (N - D.r) N → ℂ),
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _), Matrix.trace,
    ← Finset.sum_coe_sort (Finset.Ico (N - D.r) N)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  have ha := Finset.mem_Ico.1 a.2
  show ((T (D.ιw hN (Pi.single a 1)) : D.F N) : LS).coeff a = _
  rw [hT, ιw_single, truncLS_coeff, if_pos ha.2, scaleLS_coeff,
    bA.2 N _ (sub_truncLS_mem N _)]
  congr 1
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb := Finset.mem_Ico.1 hb
  rw [HahnSeries.coeff_sub, truncLS_coeff, if_neg (by omega), sub_zero]
  have hξ : HahnSeries.single (a : ℤ) (1 : ℂ) ∈ ballLS a := fun m hm => by
    rw [HahnSeries.coeff_single, if_neg (by omega)]
  rw [bB.2 _ _ hξ b, Finset.sum_eq_single (a : ℤ)]
  · rw [HahnSeries.coeff_single, if_pos rfl, mul_one]
  · intro c _ hc; rw [HahnSeries.coeff_single, if_neg hc, mul_zero]
  · intro h; exact absurd (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩) h

theorem sum_Ico_shift (N a b : ℤ) (f : ℤ → ℂ) :
    ∑ x ∈ Finset.Ico (N + a) (N + b), f x = ∑ i ∈ Finset.Ico a b, f (N + i) := by
  rw [← Finset.map_add_left_Ico, Finset.sum_map]; rfl

open Classical in
theorem positions_F (hN : (D.M : ℤ) ≤ N) {n : ℤ} (hn : n < N) :
    n ∈ positions D.L ↔ n ∈ positions (D.F N) := by
  constructor
  · rintro ⟨u, huL, hu0, rfl⟩
    have hc : (truncLS N u).coeff u.order = u.coeff u.order := by
      rw [truncLS_coeff, if_pos hn]
    have hne : u.coeff u.order ≠ 0 := fun h => hu0 (HahnSeries.coeff_order_eq_zero.1 h)
    have ht0 : truncLS N u ≠ 0 := fun h => hne (by rw [← hc, h, HahnSeries.coeff_zero])
    refine ⟨truncLS N u, D.truncLS_mem hN huL, ht0, le_antisymm ?_ ?_⟩
    · exact HahnSeries.order_le_of_coeff_ne_zero (by rw [hc]; exact hne)
    · refine (HahnSeries.le_order_iff_forall ht0).2 fun j hj => ?_
      rw [truncLS_coeff]
      split_ifs
      · exact HahnSeries.coeff_eq_zero_of_lt_order hj
      · rfl
  · rintro ⟨u, hu, hu0, hord⟩
    exact ⟨u, hu.1, hu0, hord⟩

/-- The polynomial `𝒬` of Step 3. -/
def Qpoly : ℂ[X] :=
  ∑ i ∈ Finset.Ico (-(D.r : ℤ)) 0, ∑ k ∈ Finset.Ico (0 : ℤ) (i + D.r + 1),
    C (l ^ i) * ((D.PX (i - k)).comp (Polynomial.X + C (k : ℂ)) * (D.PY (k - i)).comp (Polynomial.X + C (i : ℂ)) -
      (D.PY (i - k)).comp (Polynomial.X + C (k : ℂ)) * (D.PX (k - i)).comp (Polynomial.X + C (i : ℂ)))

open Classical in
/-- **Steps 1–3 of Lemma `C:lem:twlat`**: `Σ_{n ∈ Λ, -M ≤ n < N} λ^n = λ^N 𝒬(N)` for
`N ≥ M + r`. -/
theorem trace_identity_poly (hN : (D.M : ℤ) + D.r ≤ N) :
    ∑ n ∈ (Finset.Ico (-(D.M : ℤ)) N).filter (· ∈ positions D.L), l ^ n =
      l ^ N * D.Qpoly.eval (N : ℂ) := by
  have hMN : (D.M : ℤ) ≤ N := by omega
  -- Step 1
  have h1 : ∑ n ∈ (Finset.Ico (-(D.M : ℤ)) N).filter (· ∈ positions D.L), l ^ n =
      LinearMap.trace ℂ (D.F N) ((scaleLS l).restrict (D.F_R N)) := by
    rw [trace_scale l (D.F_lo N) (D.F_hi N) (D.F_R N), posF]
    congr 1
    exact Finset.filter_congr fun n hn => D.positions_F hMN (Finset.mem_Ico.1 hn).2
  -- Step 2
  have hb := Lattice.trace_boundary (V := D.L) (F := D.F N) (D.iF N) (D.pF hMN) (D.pF_iF hMN)
    (D.X.restrict D.stX) (D.Y.restrict D.stY) D.RV (by
      ext u : 1
      have := congrArg (fun f : Module.End ℂ LS => f u) D.comm
      simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply] at this ⊢
      apply Subtype.ext
      exact this) D.RXV D.RYV (D.Rp hMN)
  rw [D.pRi hMN] at hb
  -- Step 3
  rw [D.trace_piece hN D.X D.Y D.PX D.PY D.bX D.bY D.stX D.stY _ (fun v => rfl),
    D.trace_piece hN D.Y D.X D.PY D.PX D.bY D.bX D.stY D.stX _ (fun v => rfl)] at hb
  rw [h1, hb, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [show Finset.Ico (N - D.r) N = Finset.Ico (N + -(D.r : ℤ)) (N + 0) by congr 1 <;> ring,
    sum_Ico_shift, Qpoly, eval_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show Finset.Ico N (N + i + D.r + 1) = Finset.Ico (N + 0) (N + (i + D.r + 1)) by
    congr 1 <;> ring, sum_Ico_shift, eval_finset_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zpow_add₀ D.hl, show N + i - (N + k) = i - k by ring, show N + k - (N + i) = k - i by ring]
  simp only [eval_mul, eval_sub, eval_C, eval_comp, eval_add, eval_X]
  push_cast
  ring

end TwData

end H1Trace

end DC1
