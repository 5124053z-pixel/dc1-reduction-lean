import DC1.Found.API

/-!
# Objects at `x = ∞` and the x-side data of §`C:ssec:xside`

On the x-side (after the Fourier automorphism `t ↦ -∂`, `∂ ↦ t`) the variable is again called `t`
in Lean (`Rt = ℂ(t)[∂]`), but it plays the role of the paper's `x`; the point `t = 0` of the
t-side corresponds to `x = ∞`, `y = 1/x`.

* `coeffInf f n` : the coefficient of `x^n` in the expansion of `f ∈ ℂ(x)` at `x = ∞`.
* `shiftPolyInf L s` : for `L = Σ_j ℓ_j ∂_x^j`, the part of `y`-shift `s` of `L`, as a polynomial in
  `θ_x = x ∂_x`: since `x^i ∂_x^j = x^{i-j} [θ_x]_j` has `y`-shift `j - i`,
  `shiftPolyInf L s = Σ_j c_{j, j - s}(ℓ_j) [θ_x]_j` (this is `φ̂` of `C:lem:I12` for `s = -w`).
* `Heta φ e` : (H`η`) of §`C:ssec:xside`: roots of `φ` with integer difference differ by a multiple of `e`.
* `XSide y a b a' b'` : the data of §`C:ssec:xside` and Lemma `C:lem:I12`.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial
open scoped nonZeroDivisors

/-- The coefficient of `x^n` in the expansion of `f ∈ ℂ(x)` at `x = ∞`. For `f = p/q`,
`f(1/y) = y^{deg q - deg p} · (rev p / rev q)(y)`, so the coefficient of `x^n = y^{-n}` is the
coefficient of `y^{deg p - deg q - n}` of `rev p / rev q` (a power series, `rev q (0) ≠ 0`). -/
def coeffInf (f : Kt) (n : ℤ) : ℂ :=
  let r := toRat f
  ((algebraMap ℂ[X] (RatFunc ℂ) r.num.reverse / algebraMap ℂ[X] (RatFunc ℂ) r.denom.reverse :
      RatFunc ℂ) : LaurentSeries ℂ).coeff
    ((r.num.natDegree : ℤ) - r.denom.natDegree - n)

/-- The part of `y`-shift `s` (`y = 1/x`) of `L = Σ_j ℓ_j ∂_x^j`, as a polynomial in `θ_x`. -/
def shiftPolyInf (L : Rt) (s : ℤ) : ℂ[X] :=
  (coeffs L).support.sum fun j =>
    Polynomial.C (coeffInf ((coeffs L).coeff j) ((j : ℤ) - s)) * descPochhammer ℂ j

/-- `L` has lowest `y`-shift `s` at `x = ∞`. -/
def HasLowestShiftInf (L : Rt) (s : ℤ) : Prop :=
  shiftPolyInf L s ≠ 0 ∧ ∀ s' < s, shiftPolyInf L s' = 0

/-- (H`η`) for a polynomial `φ`: two roots with integer difference differ by a multiple of `e`. -/
def Heta (φ : ℂ[X]) (e : ℕ) : Prop :=
  ∀ r₁ ∈ φ.roots, ∀ r₂ ∈ φ.roots, ∀ k : ℤ, r₁ - r₂ = (k : ℂ) → (e : ℤ) ∣ k

/-- The number `n` of distinct roots of a polynomial. -/
def nRoots (σ : ℂ[X]) : ℕ := σ.roots.toFinset.card

/-- The x-side realisation of §`C:ssec:xside` (Lemma `C:lem:I12`): `z = (κ 𝓕 I, κ 𝓕 B κ⁻¹)` with
`𝓕` the Fourier automorphism `t ↦ -∂`, `∂ ↦ t`, realised; `T = κ 𝓕(P) κ⁻¹`, `V = κ 𝓕(Q) κ⁻¹`
in `ℂ(x)[∂_x]`; (I1) `T` has order `a` and polynomial leading coefficient `σ` of degree `b`
(and `V`: `a'`, `τ`, `b'`); (I2) at `x = ∞` the lowest `y`-shift of `T` is `-w`, `w = b - a`,
with lowest part `φ̂` of degree `a` (likewise for `V` with `w' = b' - a'`). -/
structure XSide (y : CElt) (a b a' b' : ℕ) where
  ψ : A ≃ₐ[ℂ] A
  ψ_t : ψ tA = -dA
  ψ_d : ψ dA = tA
  κ : 𝒟ˣ
  z : CElt
  hI : (z.I : Set 𝒟) = (fun u => (κ : 𝒟) * extAut ψ u) '' (y.I : Set 𝒟)
  hP : z.P = κ * extAut ψ y.P * κ⁻¹
  hQ : z.Q = κ * extAut ψ y.Q * κ⁻¹
  real : z.Realised
  T : Rt
  V : Rt
  hT : ιR T = z.P
  hV : ιR V = z.Q
  σ : ℂ[X]
  τ : ℂ[X]
  ordT : ordR T = a
  ordV : ordR V = a'
  lcT : (coeffs T).coeff a = algebraMap ℂ[X] Kt σ
  lcV : (coeffs V).coeff a' = algebraMap ℂ[X] Kt τ
  degσ : σ.natDegree = b
  degτ : τ.natDegree = b'
  lowT : HasLowestShiftInf T (-((b : ℤ) - a)) ∧ (shiftPolyInf T (-((b : ℤ) - a))).natDegree = a
  lowV : HasLowestShiftInf V (-((b' : ℤ) - a')) ∧
    (shiftPolyInf V (-((b' : ℤ) - a'))).natDegree = a'

/-- `φ̂`, the lowest part of `T` at `x = ∞` (`T = x^w φ̂(θ_x) + …`). -/
def XSide.phiHat {y : CElt} {a b a' b' : ℕ} (_X : XSide y a b a' b') : ℂ[X] :=
  shiftPolyInf _X.T (-((b : ℤ) - a))

end DC1
