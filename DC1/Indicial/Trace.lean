import DC1.Indicial.Lattice

/-!
# The boundary trace (Proposition `prop:star`, Step 7 of `prop:log`, `e = 1`, `C = 1`)

`W ⊂ TV 𝕜` a `𝕜`-submodule stable under `P, Q` (`[P, Q] = 1`) with `T^{≥N} ⊂ W`.
`Y_N = {x ∈ W : x has no terms at positions ≥ N}` is a complement of `T^{≥N}` in `W`. If `Y_N` is
free of finite rank over `𝕜`, then

  `rank Y_N · 1 = Σ_{N ≤ n < N+a} [Q π P t^n]_n - Σ_{N ≤ n < N+b} [P π Q t^n]_n`

(`π` the truncation below `N`, `-a`, `-b` lower bounds for the shifts of `P`, `Q`):
`rank · 1 = tr(π[P,Q]) = tr(π P (1-π) Q) - tr(π Q (1-π) P)` and each term factors through the
positions `[N, N+a)` (resp. `[N, N+b)`).
-/

noncomputable section

namespace DC1.Indicial

open DC1 Polynomial

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℂ 𝕜]

/-- Truncation below `N`. -/
def trc (N : ℤ) : TV 𝕜 →ₗ[𝕜] TV 𝕜 where
  toFun u := mkT (fun n => if n < N then cf u n else 0) ((bddBelow_support u).mono (fun n hn => by
    simp only [Function.mem_support, ne_eq] at hn ⊢
    intro h; apply hn; simp [h]))
  map_add' u v := by ext n; simp only [cf_mkT, cf_add]; split_ifs <;> simp
  map_smul' c u := by
    ext n; simp only [cf_mkT, RingHom.id_apply, cf_smulK]; split_ifs <;> simp

@[simp] theorem cf_trc (N : ℤ) (u : TV 𝕜) (n : ℤ) :
    cf (trc N u) n = if n < N then cf u n else 0 := rfl

theorem sgl_add (n : ℤ) (a b : 𝕜) : sgl n (a + b) = sgl n a + sgl n b := by
  ext m; simp only [cf_sgl, cf_add]; split_ifs <;> simp

theorem sgl_mul (n : ℤ) (a b : 𝕜) : sgl n (a * b) = a • sgl n b := by
  ext m; simp only [cf_sgl, cf_smulK]; split_ifs <;> simp

theorem sgl_zero' (n : ℤ) : sgl n (0 : 𝕜) = 0 := by
  ext m; simp [cf_sgl]

/-- `Σ_{n ∈ s} t^n z_n` as a `𝕜`-linear map. -/
def sglSum (s : Finset ℤ) : (s → 𝕜) →ₗ[𝕜] TV 𝕜 where
  toFun z := ∑ n : s, sgl (n : ℤ) (z n)
  map_add' z z' := by simp [sgl_add, Finset.sum_add_distrib]
  map_smul' c z := by simp [sgl_mul, Finset.smul_sum]

theorem cf_sum {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} (s : Finset ι)
    (f : ι → TV V) (m : ℤ) : cf (∑ i ∈ s, f i) m = ∑ i ∈ s, cf (f i) m :=
  map_sum (⟨⟨fun u => cf u m, rfl⟩, fun _ _ => rfl⟩ : TV V →+ V) _ _

theorem cf_sglSum (s : Finset ℤ) (z : s → 𝕜) (m : ℤ) :
    cf (sglSum s z) m = if h : m ∈ s then z ⟨m, h⟩ else 0 := by
  show cf (∑ n : s, sgl (n : ℤ) (z n)) m = _
  rw [cf_sum]
  simp only [cf_sgl]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb; rw [if_neg]; intro h'; apply hb; ext; exact h'.symm
    · simp
  · apply Finset.sum_eq_zero; intro b _; rw [if_neg]; intro h'; apply h; rw [h']; exact b.2

theorem trace_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → 𝕜) →ₗ[𝕜] (ι → 𝕜)) :
    LinearMap.trace 𝕜 _ f = ∑ j, f (Pi.single j 1) j := by
  rw [LinearMap.trace_eq_matrix_trace 𝕜 (Pi.basisFun 𝕜 ι), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]

theorem sglSum_single (s : Finset ℤ) (j : s) : sglSum s (Pi.single j (1 : 𝕜)) = sgl (j : ℤ) 1 := by
  classical
  ext m
  rw [cf_sglSum, cf_sgl]
  split_ifs with h1 h2 h2
  · subst h2; simp
  · rw [Pi.single_apply, if_neg]; intro h; apply h2; rw [← h]
  · exact absurd (h2 ▸ j.2) h1
  · rfl

section trace

variable (β' : 𝕜) (P Q : Rt) (W : Submodule 𝕜 (TV 𝕜)) (N : ℤ)

/-- `Y_N`: elements of `W` without terms at positions `≥ N`. -/
def Yc : Submodule 𝕜 (TV 𝕜) where
  carrier := {x | x ∈ W ∧ ∀ n ≥ N, cf x n = 0}
  zero_mem' := ⟨W.zero_mem, fun n _ => rfl⟩
  add_mem' hx hy := ⟨W.add_mem hx.1 hy.1, fun n hn => by rw [cf_add, hx.2 n hn, hy.2 n hn, add_zero]⟩
  smul_mem' c x hx := ⟨W.smul_mem c hx.1, fun n hn => by
    rw [cf_smulK, hx.2 n hn, mul_zero]⟩

variable (hN : ∀ v, Ge N v → v ∈ W)

include hN in
theorem trc_mem {x : TV 𝕜} (hx : x ∈ W) : trc N x ∈ Yc W N := by
  refine ⟨?_, fun n hn => by simp [not_lt.mpr hn]⟩
  have h1 : x - trc N x ∈ W := hN _ (fun n hn => by simp [hn])
  have := W.sub_mem hx h1
  simpa using this

theorem trc_Yc {y : TV 𝕜} (hy : y ∈ Yc W N) : trc N y = y := by
  ext n; simp only [cf_trc]; split_ifs with h
  · rfl
  · exact (hy.2 n (not_lt.mp h)).symm

/-- `π ∘ L` on `Y_N`. -/
def compr (L : TV 𝕜 →ₗ[𝕜] TV 𝕜) (hL : ∀ x ∈ W, L x ∈ W) : Module.End 𝕜 (Yc W N) where
  toFun y := ⟨trc N (L y), trc_mem W N hN (hL y y.2.1)⟩
  map_add' y y' := by ext1; simp
  map_smul' c y := by ext1; simp

/-- Positions `[N, N+c)` of `L y`. -/
def crossOut (c : ℕ) (L : TV 𝕜 →ₗ[𝕜] TV 𝕜) : Yc W N →ₗ[𝕜] (Finset.Ico N (N + c) → 𝕜) where
  toFun y n := cf (L y) n
  map_add' y y' := by funext n; simp
  map_smul' c y := by funext n; simp [cf_smulK]

/-- `π ∘ L ∘ Σ t^n z_n` from positions `[N, N+c)` back to `Y_N`. -/
def crossIn (c : ℕ) (L : TV 𝕜 →ₗ[𝕜] TV 𝕜) (hL : ∀ x ∈ W, L x ∈ W) :
    (Finset.Ico N (N + c) → 𝕜) →ₗ[𝕜] Yc W N where
  toFun z := ⟨trc N (L (sglSum _ z)), trc_mem W N hN (hL _ (hN _ (fun m hm => by
    rw [cf_sglSum, dif_neg]; intro h; have := (Finset.mem_Ico.mp h).1; omega)))⟩
  map_add' z z' := by ext1; simp
  map_smul' c z := by ext1; simp

theorem cross_eq (c : ℕ) (L₁ : TV 𝕜 →ₗ[𝕜] TV 𝕜) (hL₁ : ∀ x ∈ W, L₁ x ∈ W)
    (hlow : ∀ u, Ge (N + c) u → Ge N (L₁ u)) (u : TV 𝕜) :
    trc N (L₁ u) = trc N (L₁ (trc N u)) + trc N (L₁ (sglSum (Finset.Ico N (N + c))
      (fun n => cf u n))) := by
  have hr : Ge (N + c) (u - trc N u - sglSum (Finset.Ico N (N + c)) (fun n => cf u n)) := by
    intro m hm
    rw [cf_sub, cf_sub, cf_trc, cf_sglSum]
    by_cases h1 : m < N
    · rw [if_pos h1, dif_neg (by simp; omega)]; ring
    · rw [if_neg h1, dif_pos (by simp; omega)]; ring
  have h2 := hlow _ hr
  have h3 : trc N (L₁ (u - trc N u - sglSum (Finset.Ico N (N + c)) (fun n => cf u n))) = 0 := by
    ext m; simp only [cf_trc]; split_ifs with h
    · exact h2 m h
    · rfl
  rw [map_sub, map_sub, map_sub, map_sub, sub_sub, sub_eq_zero] at h3
  exact h3

variable (hPW : ∀ x ∈ W, actK β' P x ∈ W) (hQW : ∀ x ∈ W, actK β' Q x ∈ W)

include hPW hQW in
theorem one_eq_trace_decomp (hPQ : P * Q - Q * P = 1) (a b : ℕ)
    (hPa : LowerBd P (-(a : ℤ))) (hQb : LowerBd Q (-(b : ℤ))) :
    (1 : Module.End 𝕜 (Yc W N)) =
      compr W N hN (actK β' P) hPW * compr W N hN (actK β' Q) hQW
        + crossIn W N hN a (actK β' P) hPW ∘ₗ crossOut W N a (actK β' Q)
        - compr W N hN (actK β' Q) hQW * compr W N hN (actK β' P) hPW
        - crossIn W N hN b (actK β' Q) hQW ∘ₗ crossOut W N b (actK β' P) := by
  have hlowP : ∀ u, Ge (N + a) u → Ge N (actK β' P u) := fun u hu => by
    have := ge_act (scalN β') hPa hu; rwa [show N + (a : ℤ) + -(a : ℤ) = N by ring] at this
  have hlowQ : ∀ u, Ge (N + b) u → Ge N (actK β' Q u) := fun u hu => by
    have := ge_act (scalN β') hQb hu; rwa [show N + (b : ℤ) + -(b : ℤ) = N by ring] at this
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  have hcomm : actK β' P (actK β' Q y) - actK β' Q (actK β' P y) = y := by
    have := congrArg (fun F => F (y : TV 𝕜)) (congrArg (actK β') hPQ)
    simpa [actK_sub, actK_mul, actK_one] using this
  have e1 := cross_eq W N a (actK β' P) hPW hlowP (actK β' Q y)
  have e2 := cross_eq W N b (actK β' Q) hQW hlowQ (actK β' P y)
  simp only [Module.End.one_apply, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply,
    LinearMap.comp_apply, Submodule.coe_add, Submodule.coe_sub]
  show (y : TV 𝕜) = trc N (actK β' P (trc N (actK β' Q y))) + trc N (actK β' P (sglSum _
    (fun n => cf (actK β' Q y) n))) - trc N (actK β' Q (trc N (actK β' P y))) -
    trc N (actK β' Q (sglSum _ (fun n => cf (actK β' P y) n)))
  rw [← e1, sub_sub, ← e2, ← map_sub, hcomm, trc_Yc W N y.2]

theorem trace_decomp_aux {M : Type*} [AddCommGroup M] [Module 𝕜 M] [Module.Free 𝕜 M]
    [Module.Finite 𝕜 M] {A B C D : Module.End 𝕜 M} (h : 1 = A * B + C - B * A - D) :
    (Module.finrank 𝕜 M : 𝕜) = LinearMap.trace 𝕜 M C - LinearMap.trace 𝕜 M D := by
  have := congrArg (LinearMap.trace 𝕜 M) h
  rw [LinearMap.trace_one, map_sub, map_sub, map_add, LinearMap.trace_mul_comm 𝕜 A] at this
  rw [this]; ring

theorem trace_cross (c : ℕ) (L₁ L₂ : TV 𝕜 →ₗ[𝕜] TV 𝕜) (hL₁ : ∀ x ∈ W, L₁ x ∈ W)
    [Module.Free 𝕜 (Yc W N)] [Module.Finite 𝕜 (Yc W N)] :
    LinearMap.trace 𝕜 _ (crossIn W N hN c L₁ hL₁ ∘ₗ crossOut W N c L₂) =
      ∑ n : Finset.Ico N (N + c), cf (L₂ (trc N (L₁ (sgl (n : ℤ) 1)))) n := by
  classical
  rw [LinearMap.trace_comp_comm', trace_pi]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [LinearMap.comp_apply, crossOut, crossIn, LinearMap.coe_mk, AddHom.coe_mk,
    sglSum_single]

include hN hPW hQW in
/-- The trace formula (`e = 1`, `C = 1`). -/
theorem trace_formula (hPQ : P * Q - Q * P = 1) (a b : ℕ)
    (hPa : LowerBd P (-(a : ℤ))) (hQb : LowerBd Q (-(b : ℤ)))
    [Module.Free 𝕜 (Yc W N)] [Module.Finite 𝕜 (Yc W N)] :
    (Module.finrank 𝕜 (Yc W N) : 𝕜) =
      ∑ n : Finset.Ico N (N + a), cf (actK β' Q (trc N (actK β' P (sgl (n : ℤ) 1)))) n -
      ∑ n : Finset.Ico N (N + b), cf (actK β' P (trc N (actK β' Q (sgl (n : ℤ) 1)))) n := by
  have h := trace_decomp_aux (one_eq_trace_decomp β' P Q W N hN hPW hQW hPQ a b hPa hQb)
  rw [trace_cross W N hN a, trace_cross W N hN b] at h
  exact h

end trace

/-! ## The boundary trace as a polynomial in `β' + N` -/

/-- One of the two halves of the boundary polynomial: `Σ_{0 ≤ j < c} Σ_{j-c ≤ k < 0}
q_{j-k}(X+k) p_{k-j}(X+j)` (`p, q` the shift polynomials of `L₁, L₂`). -/
def halfF (L₁ L₂ : Rt) (c : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.Ico (0 : ℤ) c, ∑ k ∈ Finset.Ico (j - c) 0,
    (shiftPoly L₂ (j - k)).comp (X + C (k : ℂ)) * (shiftPoly L₁ (k - j)).comp (X + C (j : ℂ))

/-- The boundary polynomial `F` (`F(β' + N)` is the boundary trace at the cut `N`). -/
def bdF (P Q : Rt) (a b : ℕ) : ℂ[X] := halfF P Q a - halfF Q P b

theorem aeval_comp_shift (β' : 𝕜) (g : ℂ[X]) (k N : ℤ) :
    aeval β' ((g.comp (X + C (k : ℂ))).comp (X + C (N : ℂ))) = aeval β' (g.comp (shX (N + k))) := by
  rw [comp_assoc]
  congr 2
  simp [shX, add_assoc, add_comm (C (N : ℂ))]

theorem trc_act_sgl (β' : 𝕜) (L : Rt) (c N n : ℤ) (hL : LowerBd L (-c)) :
    trc N (actK β' L (sgl n 1)) = ∑ u ∈ Finset.Ico (n - c) N,
      sgl u (aeval β' ((shiftPoly L (u - n)).comp (shX n))) := by
  ext m
  rw [cf_trc, cf_sum]
  simp only [cf_sgl, actK_apply, cf_act_sglK, mul_one]
  rw [Finset.sum_ite_eq]
  by_cases h1 : m < N
  · rw [if_pos h1]
    by_cases h2 : n - c ≤ m
    · rw [if_pos (Finset.mem_Ico.mpr ⟨h2, h1⟩)]
    · rw [if_neg (by simp; omega), shiftPoly_eq_zero_of_lt hL (by omega), zero_comp, map_zero]
  · rw [if_neg h1, if_neg (by simp; omega)]

theorem cf_act_sum (β' : 𝕜) (L : Rt) (s : Finset ℤ) (g : ℤ → 𝕜) (n : ℤ) :
    cf (actK β' L (∑ u ∈ s, sgl u (g u))) n =
      ∑ u ∈ s, aeval β' ((shiftPoly L (n - u)).comp (shX u)) * g u := by
  rw [map_sum, cf_sum]
  simp only [actK_apply, cf_act_sglK]

theorem half_eq (β' : 𝕜) (L₁ L₂ : Rt) (c : ℕ) (N : ℤ) (hL : LowerBd L₁ (-(c : ℤ))) :
    ∑ n : Finset.Ico N (N + c), cf (actK β' L₂ (trc N (actK β' L₁ (sgl (n : ℤ) 1)))) n =
      aeval β' ((halfF L₁ L₂ c).comp (X + C (N : ℂ))) := by
  rw [Finset.sum_coe_sort (Finset.Ico N (N + c))
    (fun n => cf (actK β' L₂ (trc N (actK β' L₁ (sgl n 1)))) n)]
  simp only [trc_act_sgl β' L₁ _ N _ hL, cf_act_sum]
  rw [halfF, sum_comp, map_sum]
  rw [show Finset.Ico N (N + c) = (Finset.Ico (0 : ℤ) c).map (addLeftEmbedding N) by
    rw [Finset.map_add_left_Ico]; simp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_comp, map_sum]
  rw [show Finset.Ico ((addLeftEmbedding N) j - c) N =
      (Finset.Ico (j - c) 0).map (addLeftEmbedding N) by
    rw [Finset.map_add_left_Ico]; simp only [addLeftEmbedding_apply]; congr 1 <;> ring,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [addLeftEmbedding_apply, mul_comp, map_mul]
  rw [aeval_comp_shift, aeval_comp_shift]
  congr 3 <;> ring

/-- The trace formula in polynomial form: `rank Y_N · 1 = F(β' + N)`. -/
theorem trace_formula_poly (β' : 𝕜) (P Q : Rt) (W : Submodule 𝕜 (TV 𝕜)) (N : ℤ)
    (hN : ∀ v, Ge N v → v ∈ W) (hPW : ∀ x ∈ W, actK β' P x ∈ W)
    (hQW : ∀ x ∈ W, actK β' Q x ∈ W) (hPQ : P * Q - Q * P = 1) (a b : ℕ)
    (hPa : LowerBd P (-(a : ℤ))) (hQb : LowerBd Q (-(b : ℤ)))
    [Module.Free 𝕜 (Yc W N)] [Module.Finite 𝕜 (Yc W N)] :
    (Module.finrank 𝕜 (Yc W N) : 𝕜) = aeval β' ((bdF P Q a b).comp (X + C (N : ℂ))) := by
  rw [trace_formula β' P Q W N hN hPW hQW hPQ a b hPa hQb, half_eq β' P Q a N hPa,
    half_eq β' Q P b N hQb, bdF, sub_comp, map_sub]

end DC1.Indicial
