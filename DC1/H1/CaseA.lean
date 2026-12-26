import DC1.H1.Nodes
import DC1.H1.Rot
import DC1.HalfInt.Formal
import DC1.H1.CoverGm
import DC1.H1.Lattice
import DC1.H1.TwTrace

/-!
# Case (A): Theorem `C:thm:A`

Split of `caseA` (`2 ≤ n ≤ e` roots of `σ` is impossible):

* `caseA_steps` (Steps 1–3 of Theorem `roots:thm:A`, input (C6); the paragraph "regularity at
  `ξ = 0`" replaced by the lattice `g⁻¹ L_{g₀}` (K5, K2); Step 4): a twisted local pair `TwLat λ` at
  `ξ = 0` with `λ` a primitive `ℓ`-th root of unity, `ℓ ≥ 2`.
* `twlat_identity` (Lemma `C:lem:twlat`, input (C7)): for `λ ≠ 0, 1`,
  `Σ_{n ∈ Λ, n < N} λ^n = -λ^N/(1-λ)` for all large `N`.
* `twlat_root_of_unity` (Corollary `C:cor:prime`): `TwLat λ` with `λ` of order `ℓ ≥ 2` is impossible.
  **Proved** from `twlat_identity` and `DC1.H1Leaves.cor_prime_core`.

`ℂ((ξ))` is `DC1.HalfInt.LS`, with the action `actL` of `ℂ(ξ)[∂]` taken from
`DC1.HalfInt.actM 0` on log-free series.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open DC1.HalfInt (LS actM Cl positions)
open scoped nonZeroDivisors

/-- The data at `ξ = 0` reached in the proof of Theorem `C:thm:A`: `X, Y ∈ ℂ(ξ)[∂]`, `[X,Y] = 1`,
invariant under `ξ ↦ λ ξ` (`ℓ_j(λ ξ) = λ^j ℓ_j(ξ)`), and a lattice `𝓛` (closed automatically, as
it contains `ξ^M ℂ[[ξ]]`) stable under `X`, `Y` and `R_λ`. -/
structure TwLat (l : ℂ) where
  hl : l ≠ 0
  X : Rt
  Y : Rt
  comm : X * Y - Y * X = 1
  invX : ∀ j, rotK l hl ((coeffs X).coeff j) = l ^ j • (coeffs X).coeff j
  invY : ∀ j, rotK l hl ((coeffs Y).coeff j) = l ^ j • (coeffs Y).coeff j
  L : Submodule ℂ LS
  M : ℕ
  lo : ballLS M ≤ L
  hi : L ≤ ballLS (-(M : ℤ))
  stX : ∀ u ∈ L, actL X u ∈ L
  stY : ∀ u ∈ L, actL Y u ∈ L
  stR : ∀ u ∈ L, scaleLS l u ∈ L

open Classical in
/-- The partial sums `S_N = Σ_{n ∈ Λ, -M ≤ n < N} λ^n` of Lemma `C:lem:twlat`. -/
def TwLat.S {l : ℂ} (D : TwLat l) (N : ℤ) : ℂ :=
  ∑ n ∈ (Finset.Ico (-(D.M : ℤ)) N).filter (· ∈ positions D.L), l ^ n

/-- **Steps 1–3 of Lemma `C:lem:twlat`** (input (C7)): `S_N = tr(R|F_N)` (echelon basis
`u_n`, `R u_n = λ^n u_n`), `tr(R|F_N) = B_N` (`DC1.Lattice.trace_boundary`), and `B_N = λ^N 𝒬(N)`
with `𝒬` a polynomial (the matrix entries of `X, Y` in the monomial basis near the diagonal at
`N` are values of the shift polynomials). -/
theorem twlat_trace_poly {l : ℂ} (hl1 : l ≠ 1) (D : TwLat l) :
    ∃ (Q : ℂ[X]) (N₁ : ℤ), ∀ N ≥ N₁, D.S N = l ^ N * Q.eval (N : ℂ) := by
  obtain ⟨rX, PX, bX⟩ := H1Band.isBand_actL D.X
  obtain ⟨rY, PY, bY⟩ := H1Band.isBand_actL D.Y
  let E : H1Trace.TwData l :=
    { hl := D.hl, X := actL D.X, Y := actL D.Y, r := max rX rY, PX := PX, PY := PY
      bX := bX.mono (le_max_left _ _), bY := bY.mono (le_max_right _ _)
      comm := H1Band.actL_comm D.comm
      RX := H1Band.scaleLS_actL l D.hl D.X D.invX
      RY := H1Band.scaleLS_actL l D.hl D.Y D.invY
      L := D.L, M := D.M, lo := D.lo, hi := D.hi, stX := D.stX, stY := D.stY, stR := D.stR }
  refine ⟨E.Qpoly, (D.M : ℤ) + (max rX rY : ℕ), fun N hN => ?_⟩
  exact E.trace_identity_poly hN

/-- Every `n ≥ M` is a position of the lattice (`ξ^n ∈ ξ^M ℂ[[ξ]] ⊆ 𝓛`). -/
theorem TwLat.mem_positions {l : ℂ} (D : TwLat l) {n : ℤ} (hn : (D.M : ℤ) ≤ n) :
    n ∈ positions D.L := by
  refine ⟨HahnSeries.single n (1 : ℂ), D.lo ?_, ?_, HahnSeries.order_single one_ne_zero⟩
  · intro m hm
    rw [HahnSeries.coeff_single, if_neg (by omega)]
  · exact HahnSeries.single_ne_zero one_ne_zero

theorem TwLat.S_succ {l : ℂ} (D : TwLat l) {N : ℤ} (hN : (D.M : ℤ) ≤ N) :
    D.S (N + 1) = D.S N + l ^ N := by
  classical
  unfold TwLat.S
  have hle : -(D.M : ℤ) ≤ N := by omega
  rw [← Finset.insert_Ico_right_eq_Ico_add_one hle, Finset.filter_insert,
    if_pos (D.mem_positions hN), Finset.sum_insert (by simp), add_comm]

open Classical in
/-- **Lemma `C:lem:twlat`**: the twisted boundary trace identity. Proved from
`twlat_trace_poly` and Step 4 (`DC1.H1Leaves.twlat_step4`). -/
theorem twlat_identity {l : ℂ} (hl1 : l ≠ 1) (D : TwLat l) :
    ∃ N₀ : ℤ, ∀ N ≥ N₀,
      ∑ n ∈ (Finset.Ico (-(D.M : ℤ)) N).filter (· ∈ positions D.L), l ^ n = -l ^ N / (1 - l) := by
  obtain ⟨Q, N₁, hQ⟩ := twlat_trace_poly hl1 D
  have hl0 := D.hl
  have h1l : (1 : ℂ) - l ≠ 0 := sub_ne_zero.2 (Ne.symm hl1)
  set N₂ : ℤ := max (max N₁ D.M) 0
  set c := D.S N₂ + l ^ N₂ / (1 - l)
  have hconst : ∀ N ≥ N₂, D.S N + l ^ N / (1 - l) = c := by
    intro N hN
    induction N, hN using Int.le_induction with
    | base => rfl
    | succ N hN ih =>
      rw [D.S_succ (by omega), ← ih, zpow_add_one₀ hl0]
      field_simp
      ring
  have hc : c = 0 := by
    apply H1Leaves.twlat_step4 l hl0 hl1 Q c N₂.toNat
    intro N hN
    have hN' : N₂ ≤ (N : ℤ) := by omega
    have h := hconst N hN'
    rw [hQ N (by omega), zpow_natCast, Int.cast_natCast] at h
    rw [← h]; ring
  refine ⟨N₂, fun N hN => ?_⟩
  have h := hconst N hN
  rw [hc] at h
  change D.S N = _
  rw [neg_div]
  linear_combination h

/-- Passing from `λ` to `λ^k` (`R_λ^k = R_{λ^k}`). -/
def TwLat.pow {l : ℂ} (D : TwLat l) (k : ℕ) : TwLat (l ^ k) where
  hl := pow_ne_zero k D.hl
  X := D.X
  Y := D.Y
  comm := D.comm
  invX j := by
    rw [rotK_pow l D.hl k]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Algebra.smul_def, map_mul, AlgEquiv.commutes,
        D.invX, Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul]
      congr 2; ring
  invY j := by
    rw [rotK_pow l D.hl k]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Algebra.smul_def, map_mul, AlgEquiv.commutes,
        D.invY, Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul]
      congr 2; ring
  L := D.L
  M := D.M
  lo := D.lo
  hi := D.hi
  stX := D.stX
  stY := D.stY
  stR u hu := by
    induction k generalizing u with
    | zero =>
      have : scaleLS (l ^ 0) u = u := by ext n; simp [scaleLS_coeff]
      rw [this]; exact hu
    | succ k ih =>
      have : scaleLS (l ^ (k + 1)) u = scaleLS (l ^ k) (scaleLS l u) := by
        ext n; simp only [scaleLS_coeff, pow_succ, mul_zpow]; ring
      rw [this]; exact ih _ (D.stR u hu)

open Classical in
/-- **Corollary `C:cor:prime`**: no `TwLat λ` with `λ` a root of unity of order `ℓ ≥ 2`. -/
theorem twlat_root_of_unity {l : ℂ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hl : IsPrimitiveRoot l ℓ)
    (D : TwLat l) : False := by
  obtain ⟨p, hp, hpℓ⟩ := Nat.exists_prime_and_dvd (show ℓ ≠ 1 by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hℓ0 : ℓ ≠ 0 := by omega
  have hq0 : ℓ / p ≠ 0 := by
    have := Nat.div_pos (Nat.le_of_dvd (by omega) hpℓ) hp.pos; omega
  have hl' : IsPrimitiveRoot (l ^ (ℓ / p)) p := by
    have := hl.pow_of_dvd hq0 (Nat.div_dvd_of_dvd hpℓ)
    rwa [Nat.div_div_self hpℓ hℓ0] at this
  have hne1 : l ^ (ℓ / p) ≠ 1 := hl'.ne_one hp.one_lt
  set D' := D.pow (ℓ / p)
  obtain ⟨N₀, hN₀⟩ := twlat_identity hne1 D'
  set N : ℤ := (p : ℤ) * (N₀.toNat + 1)
  have hN : N₀ ≤ N := by
    have h1 : N₀ ≤ (N₀.toNat : ℤ) := Int.self_le_toNat N₀
    have h2 : (1 : ℤ) ≤ p := by exact_mod_cast hp.one_lt.le
    nlinarith
  have h := hN₀ N hN
  have hpow : (l ^ (ℓ / p)) ^ N = 1 := by
    rw [zpow_mul, zpow_natCast, hl'.pow_eq_one, one_zpow]
  rw [hpow, neg_div, one_div] at h
  exact H1Leaves.cor_prime_core hl' _ h

end DC1
