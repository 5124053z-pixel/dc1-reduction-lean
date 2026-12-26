import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Basic.Complex.Basic

/-!
# The formal symbol model `𝓜_s` (T5b) and Lemma 3 (T5d)

After the substitution `t = τ^q`, `ξ = t^{-κ} η` (`κ = Kq/q`), an element
`t^{-W s} F₀^s G` of the paper's `𝓜_s` is represented by `G ∈ T((τ))`, where `T` is a
commutative `ℂ`-algebra with a derivation `d` (`= ∂_η`), an element `η` with `d η = 1`, and
`φ` (`= F₀'/F₀`). The formal power `F₀^s` is never formed: it only enters through the
twisted derivation `Dη s = d + s φ` (the derivative of `F₀^s h` is `F₀^s · Dη s h`).

* `Dξ s = τ^{Kq} · Dη s` is `∂_ξ` and `Dt s = τ^{-q} · Eo s` is `∂_t|_ξ`, where on the
  coefficient of `τ^K`, `Eo s K = K/q - W s + κ η Dη s` (`W = Wq/q`).
* `star s₁ s₂ x y = Σ_k (1/k!) Dξ^k x · Dt^k y` is the normal-order symbol product of an
  element of `𝓜_{s₁}` and one of `𝓜_{s₂}` (it lands in `𝓜_{s₁+s₂}`); the `k`-th term
  vanishes below `τ`-order `ord x + ord y + k (Kq - q)`, so the sum is finite in each degree.
* Lemma 3 (algebraic form): if `K/q - W s = κ - 1` at `K = k` (the `t⁻¹ dξ` coefficient), the
  `τ^k`-coefficient of `x ⋆ m - m ⋆ x` (`x ∈ 𝓜_0`, `m ∈ 𝓜_s`) lies in the range of `Dη s`.
-/

set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

noncomputable section

open HahnSeries Finset

namespace DC1.Aprime.Model

variable {T : Type*} [CommRing T] [Algebra ℂ T]

/-- The data of the model. -/
structure Ctx (T : Type*) [CommRing T] [Algebra ℂ T] where
  d : Derivation ℂ T T
  η : T
  φ : T
  q : ℕ
  Kq : ℤ
  Wq : ℤ
  dη : d η = 1
  hq : 0 < q
  he : (q : ℤ) < Kq

/-! ## Vanishing below a bound -/

/-- `x` has no terms of `τ`-degree `< B`. -/
def VB (B : ℤ) (x : LaurentSeries T) : Prop := ∀ K < B, x.coeff K = 0

theorem VB_order (x : LaurentSeries T) : VB x.order x := fun _ hK => coeff_eq_zero_of_lt_order hK

theorem VB.mono {B B' : ℤ} {x : LaurentSeries T} (h : VB B x) (hB : B' ≤ B) : VB B' x :=
  fun K hK => h K (lt_of_lt_of_le hK hB)

theorem VB_zero (B : ℤ) : VB B (0 : LaurentSeries T) := fun _ _ => rfl

theorem VB.add {B : ℤ} {x y : LaurentSeries T} (hx : VB B x) (hy : VB B y) : VB B (x + y) :=
  fun K hK => by rw [coeff_add, hx K hK, hy K hK, add_zero]

theorem VB.sub {B : ℤ} {x y : LaurentSeries T} (hx : VB B x) (hy : VB B y) : VB B (x - y) :=
  fun K hK => by rw [coeff_sub, hx K hK, hy K hK, sub_zero]

theorem VB.smul {B : ℤ} {x : LaurentSeries T} (hx : VB B x) (c : ℂ) : VB B (c • x) :=
  fun K hK => by rw [coeff_smul, hx K hK, smul_zero]

theorem VB_single (m : ℤ) (r : T) : VB m (single m r) := fun K hK => by
  simp [coeff_single, ne_of_lt hK]

/-- The coefficients of a product, as a sum over an interval. -/
theorem coeff_mul_Icc {B₁ B₂ : ℤ} {x y : LaurentSeries T} (hx : VB B₁ x) (hy : VB B₂ y)
    (K : ℤ) : (x * y).coeff K = ∑ i ∈ Icc B₁ (K - B₂), x.coeff i * y.coeff (K - i) := by
  rw [coeff_mul]
  refine Finset.sum_bij_ne_zero (fun ij _ _ => ij.1) ?_ ?_ ?_ ?_
  · intro ij hij _
    rw [Finset.mem_antidiagonal] at hij
    obtain ⟨h1, h2, h3⟩ := hij
    have a1 : B₁ ≤ ij.1 := by
      by_contra hc; exact h1 (hx _ (not_le.mp hc))
    have a2 : B₂ ≤ ij.2 := by
      by_contra hc; exact h2 (hy _ (not_le.mp hc))
    rw [Finset.mem_Icc]; omega
  · intro a ha _ b hb _ hab
    rw [Finset.mem_antidiagonal] at ha hb
    exact Prod.ext hab (by omega)
  · intro i _ hne
    refine ⟨(i, K - i), ?_, ?_, rfl⟩
    · rw [Finset.mem_antidiagonal]
      exact ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne, by ring⟩
    · simpa using hne
  · intro ij hij _
    rw [Finset.mem_antidiagonal] at hij
    have : ij.2 = K - ij.1 := by omega
    rw [this]

theorem VB.mul {B₁ B₂ : ℤ} {x y : LaurentSeries T} (hx : VB B₁ x) (hy : VB B₂ y) :
    VB (B₁ + B₂) (x * y) := fun K hK => by
  rw [coeff_mul_Icc hx hy, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-! ## Coefficientwise operators and shifts -/

/-- Apply `f K` to the coefficient of `τ^K`. -/
def cw (f : ℤ → T →ₗ[ℂ] T) : LaurentSeries T →ₗ[ℂ] LaurentSeries T where
  toFun x :=
    { coeff := fun K => f K (x.coeff K)
      isPWO_support' := x.isPWO_support.mono fun K hK => by
        simp only [Function.mem_support] at hK ⊢
        intro h; apply hK; rw [h, map_zero] }
  map_add' x y := by ext K; simp
  map_smul' c x := by ext K; simp

@[simp] theorem cw_coeff (f : ℤ → T →ₗ[ℂ] T) (x : LaurentSeries T) (K : ℤ) :
    (cw f x).coeff K = f K (x.coeff K) := rfl

theorem VB.cw {B : ℤ} {x : LaurentSeries T} (hx : VB B x) (f : ℤ → T →ₗ[ℂ] T) :
    VB B (cw f x) := fun K hK => by rw [cw_coeff, hx K hK, map_zero]

theorem cw_mul (F F₁ F₂ : ℤ → T →ₗ[ℂ] T)
    (h : ∀ (i j : ℤ) (a b : T), F (i + j) (a * b) = F₁ i a * b + a * F₂ j b)
    (x y : LaurentSeries T) : cw F (x * y) = cw F₁ x * y + x * cw F₂ y := by
  ext K
  have hx := VB_order x
  have hy := VB_order y
  rw [cw_coeff, coeff_add, coeff_mul_Icc hx hy, coeff_mul_Icc (hx.cw F₁) hy,
    coeff_mul_Icc hx (hy.cw F₂), map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := h i (K - i) (x.coeff i) (y.coeff (K - i))
  rw [show i + (K - i) = K by ring] at this
  rw [this, cw_coeff, cw_coeff]

/-- Multiplication by `τ^m`. -/
def sh (m : ℤ) : LaurentSeries T →ₗ[ℂ] LaurentSeries T where
  toFun x := single m (1 : T) * x
  map_add' x y := mul_add _ x y
  map_smul' c x := by
    ext K
    have h1 := coeff_single_mul_add (r := (1 : T)) (x := c • x) (a := K - m) (b := m)
    have h2 := coeff_single_mul_add (r := (1 : T)) (x := x) (a := K - m) (b := m)
    rw [sub_add_cancel] at h1 h2
    simp only [RingHom.id_apply, coeff_smul, h1, h2, one_mul]

theorem sh_coeff (m : ℤ) (x : LaurentSeries T) (K : ℤ) : (sh m x).coeff K = x.coeff (K - m) := by
  have := coeff_single_mul_add (r := (1 : T)) (x := x) (a := K - m) (b := m)
  rw [show K - m + m = K by ring, one_mul] at this
  exact this

theorem sh_apply (m : ℤ) (x : LaurentSeries T) : sh m x = single m (1 : T) * x := rfl

theorem VB.sh {B : ℤ} {x : LaurentSeries T} (hx : VB B x) (m : ℤ) : VB (B + m) (sh m x) :=
  fun K hK => by rw [sh_coeff, hx _ (by omega)]

namespace Ctx

variable (C : Ctx T)

/-! ## The twisted derivations -/

/-- `Dη s = d + s φ`: the derivative of `F₀^s h` is `F₀^s · Dη s h`. -/
def Dη (s : T) : T →ₗ[ℂ] T := C.d.toLinearMap + LinearMap.mulLeft ℂ (s * C.φ)

theorem Dη_apply (s a : T) : C.Dη s a = C.d a + s * C.φ * a := rfl

/-- `Eo s K = K/q - W s + κ η Dη s` on the coefficient of `τ^K`. -/
def Eo (s : T) (K : ℤ) : T →ₗ[ℂ] T :=
  ((K : ℂ) / C.q) • LinearMap.id - ((C.Wq : ℂ) / C.q) • LinearMap.mulLeft ℂ s +
    ((C.Kq : ℂ) / C.q) • (LinearMap.mulLeft ℂ C.η ∘ₗ C.Dη s)

theorem Eo_apply (s : T) (K : ℤ) (a : T) :
    C.Eo s K a = ((K : ℂ) / C.q) • a - ((C.Wq : ℂ) / C.q) • (s * a) +
      ((C.Kq : ℂ) / C.q) • (C.η * C.Dη s a) := rfl

/-- `∂_ξ` on `𝓜_s`. -/
def Dξ (s : T) : LaurentSeries T →ₗ[ℂ] LaurentSeries T := sh C.Kq ∘ₗ cw (fun _ => C.Dη s)

/-- `∂_t|_ξ` on `𝓜_s`. -/
def Dt (s : T) : LaurentSeries T →ₗ[ℂ] LaurentSeries T := sh (-(C.q : ℤ)) ∘ₗ cw (C.Eo s)

theorem Dξ_coeff (s : T) (x : LaurentSeries T) (K : ℤ) :
    (C.Dξ s x).coeff K = C.Dη s (x.coeff (K - C.Kq)) := by
  simp only [Dξ, LinearMap.comp_apply, sh_coeff, cw_coeff]

theorem Dt_coeff (s : T) (x : LaurentSeries T) (K : ℤ) :
    (C.Dt s x).coeff K = C.Eo s (K + C.q) (x.coeff (K + C.q)) := by
  simp only [Dt, LinearMap.comp_apply, sh_coeff, cw_coeff, sub_neg_eq_add]

theorem VB_Dξ {B : ℤ} {x : LaurentSeries T} (hx : VB B x) (s : T) : VB (B + C.Kq) (C.Dξ s x) :=
  (hx.cw _).sh _

theorem VB_Dt {B : ℤ} {x : LaurentSeries T} (hx : VB B x) (s : T) : VB (B - C.q) (C.Dt s x) := by
  have := (hx.cw (C.Eo s)).sh (-(C.q : ℤ)); rwa [← sub_eq_add_neg] at this

theorem VB_Dξ_pow {B : ℤ} {x : LaurentSeries T} (hx : VB B x) (s : T) (k : ℕ) :
    VB (B + k * C.Kq) ((C.Dξ s ^ k) x) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    have := C.VB_Dξ ih s; rwa [show B + k * C.Kq + C.Kq = B + ((k + 1 : ℕ) : ℤ) * C.Kq by
      push_cast; ring] at this

theorem VB_Dt_pow {B : ℤ} {x : LaurentSeries T} (hx : VB B x) (s : T) (k : ℕ) :
    VB (B - k * C.q) ((C.Dt s ^ k) x) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    have := C.VB_Dt ih s; rwa [show B - k * (C.q : ℤ) - C.q = B - ((k + 1 : ℕ) : ℤ) * C.q by
      push_cast; ring] at this

/-! ## Leibniz rules and commutation -/

theorem smul_eq_alg (c : ℂ) (a : T) : c • a = algebraMap ℂ T c * a := Algebra.smul_def c a

theorem Dη_mul (s₁ s₂ : T) (a b : T) :
    C.Dη (s₁ + s₂) (a * b) = C.Dη s₁ a * b + a * C.Dη s₂ b := by
  simp only [Dη_apply, Derivation.leibniz, smul_eq_mul]; ring

theorem Eo_mul (s₁ s₂ : T) (i j : ℤ) (a b : T) :
    C.Eo (s₁ + s₂) (i + j) (a * b) = C.Eo s₁ i a * b + a * C.Eo s₂ j b := by
  simp only [Eo_apply, Dη_mul, smul_eq_alg, Int.cast_add, add_div, map_add]; ring

theorem Dξ_mul (s₁ s₂ : T) (x y : LaurentSeries T) :
    C.Dξ (s₁ + s₂) (x * y) = C.Dξ s₁ x * y + x * C.Dξ s₂ y := by
  simp only [Dξ, LinearMap.comp_apply]
  rw [cw_mul (fun _ => C.Dη (s₁ + s₂)) (fun _ => C.Dη s₁) (fun _ => C.Dη s₂)
    (fun _ _ a b => C.Dη_mul s₁ s₂ a b)]
  simp only [sh_apply]; ring

theorem Dt_mul (s₁ s₂ : T) (x y : LaurentSeries T) :
    C.Dt (s₁ + s₂) (x * y) = C.Dt s₁ x * y + x * C.Dt s₂ y := by
  simp only [Dt, LinearMap.comp_apply]
  rw [cw_mul (C.Eo (s₁ + s₂)) (C.Eo s₁) (C.Eo s₂) (fun i j a b => C.Eo_mul s₁ s₂ i j a b)]
  simp only [sh_apply]; ring

theorem Dη_Eo {s : T} (hs : C.d s = 0) (K : ℤ) (a : T) :
    C.Dη s (C.Eo s K a) = C.Eo s (K + C.Kq) (C.Dη s a) := by
  simp only [Eo_apply, map_add, map_sub, map_smul, Dη_apply, Derivation.leibniz, smul_eq_mul,
    hs, C.dη, smul_eq_alg, Int.cast_add, add_div, map_add, Derivation.map_algebraMap]
  ring_nf

theorem Dξ_Dt {s : T} (hs : C.d s = 0) (x : LaurentSeries T) :
    C.Dξ s (C.Dt s x) = C.Dt s (C.Dξ s x) := by
  ext K
  rw [Dξ_coeff, Dt_coeff, Dt_coeff, Dξ_coeff, C.Dη_Eo hs]
  congr 2 <;> ring_nf

theorem Dξ_Dt_comm {s : T} (hs : C.d s = 0) : Commute (C.Dξ s) (C.Dt s) :=
  LinearMap.ext fun x => C.Dξ_Dt hs x

/-! ## The symbol product -/

/-- The `k`-th term `(1/k!) Dξ^k x · Dt^k y` of the product. -/
def term (s₁ s₂ : T) (x y : LaurentSeries T) (k : ℕ) : LaurentSeries T :=
  ((k.factorial : ℂ)⁻¹) • ((C.Dξ s₁ ^ k) x * (C.Dt s₂ ^ k) y)

theorem VB_term {B₁ B₂ : ℤ} {x y : LaurentSeries T} (hx : VB B₁ x) (hy : VB B₂ y)
    (s₁ s₂ : T) (k : ℕ) : VB (B₁ + B₂ + k * (C.Kq - C.q)) (C.term s₁ s₂ x y k) := by
  have := (C.VB_Dξ_pow hx s₁ k).mul (C.VB_Dt_pow hy s₂ k)
  exact (this.mono (le_of_eq (by ring))).smul _

theorem term_coeff_zero {B₁ B₂ : ℤ} {x y : LaurentSeries T} (hx : VB B₁ x) (hy : VB B₂ y)
    (s₁ s₂ : T) {k : ℕ} {K : ℤ} (h : K - B₁ - B₂ < k) : (C.term s₁ s₂ x y k).coeff K = 0 := by
  apply C.VB_term hx hy s₁ s₂ k K
  have he := C.he
  have : (k : ℤ) ≤ k * (C.Kq - C.q) := by nlinarith
  omega

/-- The normal-order product of `x ∈ 𝓜_{s₁}` and `y ∈ 𝓜_{s₂}`. -/
def star (s₁ s₂ : T) (x y : LaurentSeries T) : LaurentSeries T :=
  ofSuppBddBelow (fun K => ∑ k ∈ range ((K - x.order - y.order).toNat + 1),
      (C.term s₁ s₂ x y k).coeff K)
    ⟨x.order + y.order, fun K hK => by
      by_contra h
      apply hK
      refine Finset.sum_eq_zero fun k _ => C.term_coeff_zero (VB_order x) (VB_order y) s₁ s₂ ?_
      omega⟩

theorem coeff_star {B₁ B₂ : ℤ} {x y : LaurentSeries T} (hx : VB B₁ x) (hy : VB B₂ y)
    (s₁ s₂ : T) {K : ℤ} (M : ℕ) (hM : K - B₁ - B₂ < M) :
    (C.star s₁ s₂ x y).coeff K = ∑ k ∈ range M, (C.term s₁ s₂ x y k).coeff K := by
  have ext : ∀ N : ℕ, (∀ k : ℕ, N ≤ k → (C.term s₁ s₂ x y k).coeff K = 0) →
      ∀ N' : ℕ, N ≤ N' → ∑ k ∈ range N', (C.term s₁ s₂ x y k).coeff K =
        ∑ k ∈ range N, (C.term s₁ s₂ x y k).coeff K := by
    intro N hN N' hNN'
    refine (Finset.sum_subset (Finset.range_subset_range.mpr hNN') fun k _ hk => ?_).symm
    exact hN k (by simpa using hk)
  change ∑ k ∈ range ((K - x.order - y.order).toNat + 1), (C.term s₁ s₂ x y k).coeff K = _
  have h1 := ext ((K - x.order - y.order).toNat + 1) (fun k hk =>
    C.term_coeff_zero (VB_order x) (VB_order y) s₁ s₂ (by omega))
    (max ((K - x.order - y.order).toNat + 1) M) (le_max_left _ _)
  have h2 := ext M (fun k hk => C.term_coeff_zero hx hy s₁ s₂ (by omega))
    (max ((K - x.order - y.order).toNat + 1) M) (le_max_right _ _)
  rw [← h1, h2]

theorem VB_star_sub_mul {B₁ B₂ : ℤ} {x y : LaurentSeries T} (hx : VB B₁ x) (hy : VB B₂ y)
    (s₁ s₂ : T) : VB (B₁ + B₂ + (C.Kq - C.q)) (C.star s₁ s₂ x y - x * y) := by
  intro K hK
  rw [coeff_sub, C.coeff_star hx hy s₁ s₂ ((K - B₁ - B₂).toNat + 1) (by omega),
    Finset.sum_range_succ']
  have h0 : (C.term s₁ s₂ x y 0).coeff K = (x * y).coeff K := by simp [term]
  rw [h0, Finset.sum_eq_zero, zero_add, sub_self]
  intro j _
  apply C.VB_term hx hy s₁ s₂ (j + 1) K
  have he := C.he
  push_cast; nlinarith

theorem VB_star {B₁ B₂ : ℤ} {x y : LaurentSeries T} (hx : VB B₁ x) (hy : VB B₂ y)
    (s₁ s₂ : T) : VB (B₁ + B₂) (C.star s₁ s₂ x y) := by
  have h1 := C.VB_star_sub_mul hx hy s₁ s₂
  have h2 := hx.mul hy
  have he := C.he
  have := (h1.mono (show B₁ + B₂ ≤ B₁ + B₂ + (C.Kq - C.q) by omega)).add h2
  rwa [sub_add_cancel] at this

theorem star_add_right (s₁ s₂ : T) (x y y' : LaurentSeries T) :
    C.star s₁ s₂ x (y + y') = C.star s₁ s₂ x y + C.star s₁ s₂ x y' := by
  ext K
  have hy : VB (min y.order y'.order) y := (VB_order y).mono (min_le_left _ _)
  have hy' : VB (min y.order y'.order) y' := (VB_order y').mono (min_le_right _ _)
  rw [coeff_add, C.coeff_star (VB_order x) (hy.add hy') s₁ s₂ ((K - x.order -
      min y.order y'.order).toNat + 1) (by omega),
    C.coeff_star (VB_order x) hy s₁ s₂ ((K - x.order - min y.order y'.order).toNat + 1)
      (by omega),
    C.coeff_star (VB_order x) hy' s₁ s₂ ((K - x.order - min y.order y'.order).toNat + 1)
      (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [term, map_add, mul_add, smul_add, coeff_add]

theorem star_add_left (s₁ s₂ : T) (x x' y : LaurentSeries T) :
    C.star s₁ s₂ (x + x') y = C.star s₁ s₂ x y + C.star s₁ s₂ x' y := by
  ext K
  have hx : VB (min x.order x'.order) x := (VB_order x).mono (min_le_left _ _)
  have hx' : VB (min x.order x'.order) x' := (VB_order x').mono (min_le_right _ _)
  rw [coeff_add, C.coeff_star (hx.add hx') (VB_order y) s₁ s₂ ((K - min x.order x'.order -
      y.order).toNat + 1) (by omega),
    C.coeff_star hx (VB_order y) s₁ s₂ ((K - min x.order x'.order - y.order).toNat + 1)
      (by omega),
    C.coeff_star hx' (VB_order y) s₁ s₂ ((K - min x.order x'.order - y.order).toNat + 1)
      (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [term, map_add, add_mul, smul_add, coeff_add]

theorem star_zero_left (s₁ s₂ : T) (y : LaurentSeries T) : C.star s₁ s₂ 0 y = 0 := by
  have := C.star_add_left s₁ s₂ 0 0 y
  rw [add_zero] at this
  exact (add_eq_left.mp this.symm)

theorem star_zero_right (s₁ s₂ : T) (x : LaurentSeries T) : C.star s₁ s₂ x 0 = 0 := by
  have := C.star_add_right s₁ s₂ x 0 0
  rw [add_zero] at this
  exact (add_eq_left.mp this.symm)

/-! ## Lemma 3 (algebraic form) -/

/-- The exact elements `Dη s (T)` (the `∇`-exact forms, divided by `F₀^s`). -/
def Ex (s : T) : Submodule ℂ T := LinearMap.range (C.Dη s)

theorem Dξ_coeff_mem (s : T) (x : LaurentSeries T) (k : ℤ) : (C.Dξ s x).coeff k ∈ C.Ex s :=
  ⟨_, (C.Dξ_coeff s x k).symm⟩

/-- The `t⁻¹`-condition: `k/q - W s = κ - 1`, stated at `k + q`. -/
def Idx (s : T) (k : ℤ) : Prop :=
  (((k + C.q : ℤ) : ℂ) / C.q) • (1 : T) - ((C.Wq : ℂ) / C.q) • s = ((C.Kq : ℂ) / C.q) • (1 : T)

theorem Dt_coeff_mem {s : T} {k : ℤ} (hk : C.Idx s k) (x : LaurentSeries T) :
    (C.Dt s x).coeff k ∈ C.Ex s := by
  refine ⟨((C.Kq : ℂ) / C.q) • (C.η * x.coeff (k + C.q)), ?_⟩
  rw [Dt_coeff, Eo_apply, map_smul, Dη_apply, Dη_apply, Derivation.leibniz, C.dη]
  unfold Idx at hk
  simp only [smul_eq_alg, smul_eq_mul, mul_one] at hk ⊢
  linear_combination (-(x.coeff (k + C.q))) * hk

theorem mv_ξ {s₁ s₂ s : T} (hs : s₁ + s₂ = s) (u v : LaurentSeries T) (k : ℤ) :
    (C.Dξ s₁ u * v).coeff k + (u * C.Dξ s₂ v).coeff k ∈ C.Ex s := by
  rw [← coeff_add, ← C.Dξ_mul, hs]; exact C.Dξ_coeff_mem s _ k

theorem mv_t {s₁ s₂ s : T} (hs : s₁ + s₂ = s) {k : ℤ} (hk : C.Idx s k) (u v : LaurentSeries T) :
    (C.Dt s₁ u * v).coeff k + (u * C.Dt s₂ v).coeff k ∈ C.Ex s := by
  rw [← coeff_add, ← C.Dt_mul, hs]; exact C.Dt_coeff_mem hk _

theorem iter_mv (D₁ D₂ : T → LaurentSeries T →ₗ[ℂ] LaurentSeries T) {s₁ s₂ s : T} {k : ℤ}
    (hmv : ∀ u v : LaurentSeries T, (D₁ s₁ u * v).coeff k + (u * D₂ s₂ v).coeff k ∈ C.Ex s) :
    ∀ (a : ℕ) (u v : LaurentSeries T),
      ((D₁ s₁ ^ a) u * v).coeff k - (-1 : ℂ) ^ a • (u * (D₂ s₂ ^ a) v).coeff k ∈ C.Ex s := by
  intro a
  induction a with
  | zero => intro u v; simp
  | succ a ih =>
    intro u v
    have h1 := ih (D₁ s₁ u) v
    have h2 := hmv u ((D₂ s₂ ^ a) v)
    have e : ((D₁ s₁ ^ (a + 1)) u * v).coeff k - (-1 : ℂ) ^ (a + 1) •
        (u * (D₂ s₂ ^ (a + 1)) v).coeff k =
        (((D₁ s₁ ^ a) (D₁ s₁ u) * v).coeff k - (-1 : ℂ) ^ a • (D₁ s₁ u * (D₂ s₂ ^ a) v).coeff k)
        + (-1 : ℂ) ^ a • ((D₁ s₁ u * (D₂ s₂ ^ a) v).coeff k +
          (u * D₂ s₂ ((D₂ s₂ ^ a) v)).coeff k) := by
      rw [pow_succ, Module.End.mul_apply, pow_succ' (D₂ s₂), Module.End.mul_apply]
      simp only [smul_eq_alg, pow_succ, map_mul, map_pow, map_neg, map_one]; ring
    rw [e]
    exact add_mem h1 (Submodule.smul_mem _ _ h2)

/-- **Lemma 3 (algebraic form).** For `x ∈ 𝓜_0` and `m ∈ 𝓜_s` (with `d s = 0`), at the
`t⁻¹`-index `k` the coefficient of `x ⋆ m - m ⋆ x` is `Dη s`-exact. -/
theorem lemma3 {s : T} (hds : C.d s = 0) {k : ℤ} (hk : C.Idx s k) (x m : LaurentSeries T) :
    (C.star 0 s x m - C.star s 0 m x).coeff k ∈ C.Ex s := by
  have hx := VB_order x
  have hm := VB_order m
  rw [coeff_sub, C.coeff_star hx hm 0 s ((k - x.order - m.order).toNat + 1) (by omega),
    C.coeff_star hm hx s 0 ((k - x.order - m.order).toNat + 1) (by omega),
    ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  simp only [term, coeff_smul, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have h1 := C.iter_mv C.Dξ C.Dξ (s₁ := 0) (s₂ := s) (k := k)
    (fun u v => C.mv_ξ (zero_add s) u v k) j x ((C.Dt s ^ j) m)
  have h2 := C.iter_mv C.Dt C.Dt (s₁ := 0) (s₂ := s) (k := k)
    (fun u v => C.mv_t (zero_add s) hk u v) j x ((C.Dξ s ^ j) m)
  have hc : (C.Dξ s ^ j) ((C.Dt s ^ j) m) = (C.Dt s ^ j) ((C.Dξ s ^ j) m) := by
    rw [← Module.End.mul_apply, ((C.Dξ_Dt_comm hds).pow_pow j j).eq, Module.End.mul_apply]
  rw [hc] at h1
  have e : ((C.Dξ 0 ^ j) x * (C.Dt s ^ j) m).coeff k - ((C.Dξ s ^ j) m * (C.Dt 0 ^ j) x).coeff k
      = (((C.Dξ 0 ^ j) x * (C.Dt s ^ j) m).coeff k - (-1 : ℂ) ^ j •
          (x * (C.Dt s ^ j) ((C.Dξ s ^ j) m)).coeff k) -
        (((C.Dt 0 ^ j) x * (C.Dξ s ^ j) m).coeff k - (-1 : ℂ) ^ j •
          (x * (C.Dt s ^ j) ((C.Dξ s ^ j) m)).coeff k) := by
    rw [mul_comm ((C.Dξ s ^ j) m)]; abel
  rw [e]
  exact sub_mem h1 h2

/-! ## Changing the normalisation: `𝓜_{s+1} → 𝓜_s` -/

/-- `G ↦ τ^{-Wq} F G`: with `d F = φ F` this identifies `𝓜_{s+1}` with `𝓜_s`. -/
def jj (F : T) (x : LaurentSeries T) : LaurentSeries T := single (-C.Wq) F * x

theorem jj_coeff (F : T) (x : LaurentSeries T) (K : ℤ) :
    (C.jj F x).coeff K = F * x.coeff (K + C.Wq) := by
  have := coeff_single_mul_add (r := F) (x := x) (a := K + C.Wq) (b := -C.Wq)
  rwa [show K + C.Wq + -C.Wq = K by ring] at this

theorem VB_jj {B : ℤ} {x : LaurentSeries T} (hx : VB B x) (F : T) : VB (B - C.Wq) (C.jj F x) :=
  fun K hK => by rw [jj_coeff, hx _ (by omega), mul_zero]

theorem jj_add (F : T) (x y : LaurentSeries T) : C.jj F (x + y) = C.jj F x + C.jj F y :=
  mul_add _ _ _

theorem jj_mul (F : T) (x y : LaurentSeries T) : x * C.jj F y = C.jj F (x * y) := by
  simp only [jj]; ring

theorem jj_mul' (F : T) (x y : LaurentSeries T) : C.jj F x * y = C.jj F (x * y) := by
  simp only [jj]; ring

theorem Dξ_jj {F : T} (hF : C.d F = C.φ * F) (s : T) (x : LaurentSeries T) :
    C.Dξ s (C.jj F x) = C.jj F (C.Dξ (s + 1) x) := by
  ext K
  rw [Dξ_coeff, jj_coeff, jj_coeff, Dξ_coeff, show K - C.Kq + C.Wq = K + C.Wq - C.Kq by ring]
  simp only [Dη_apply, Derivation.leibniz, smul_eq_mul, hF]; ring

theorem Dt_jj {F : T} (hF : C.d F = C.φ * F) (s : T) (x : LaurentSeries T) :
    C.Dt s (C.jj F x) = C.jj F (C.Dt (s + 1) x) := by
  ext K
  rw [Dt_coeff, jj_coeff, jj_coeff, Dt_coeff, show K + C.q + C.Wq = K + C.Wq + C.q by ring]
  have hq : (C.q : ℂ) ≠ 0 := by have := C.hq; exact_mod_cast this.ne'
  have e1 : (((K + C.Wq + C.q : ℤ) : ℂ) / C.q) = ((K + C.q : ℤ) : ℂ) / C.q + (C.Wq : ℂ) / C.q := by
    push_cast; field_simp; ring
  simp only [Eo_apply, Dη_apply, Derivation.leibniz, smul_eq_mul, hF, smul_eq_alg, e1, map_add,
    map_one]
  ring

theorem Dξ_pow_jj {F : T} (hF : C.d F = C.φ * F) (s : T) (k : ℕ) (x : LaurentSeries T) :
    (C.Dξ s ^ k) (C.jj F x) = C.jj F ((C.Dξ (s + 1) ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, C.Dξ_jj hF, ← Module.End.mul_apply,
      ← pow_succ']

theorem Dt_pow_jj {F : T} (hF : C.d F = C.φ * F) (s : T) (k : ℕ) (x : LaurentSeries T) :
    (C.Dt s ^ k) (C.jj F x) = C.jj F ((C.Dt (s + 1) ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, C.Dt_jj hF, ← Module.End.mul_apply,
      ← pow_succ']

theorem star_jj_right {F : T} (hF : C.d F = C.φ * F) (s₁ s : T) (x y : LaurentSeries T) :
    C.star s₁ s x (C.jj F y) = C.jj F (C.star s₁ (s + 1) x y) := by
  ext K
  rw [jj_coeff, C.coeff_star (VB_order x) (C.VB_jj (VB_order y) F) s₁ s
      ((K + C.Wq - x.order - y.order).toNat + 1) (by omega),
    C.coeff_star (VB_order x) (VB_order y) s₁ (s + 1)
      ((K + C.Wq - x.order - y.order).toNat + 1) (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [term, coeff_smul, C.Dt_pow_jj hF, jj_mul, jj_coeff, smul_eq_alg]; ring

theorem star_jj_left {F : T} (hF : C.d F = C.φ * F) (s s₂ : T) (x y : LaurentSeries T) :
    C.star s s₂ (C.jj F y) x = C.jj F (C.star (s + 1) s₂ y x) := by
  ext K
  rw [jj_coeff, C.coeff_star (C.VB_jj (VB_order y) F) (VB_order x) s s₂
      ((K + C.Wq - x.order - y.order).toNat + 1) (by omega),
    C.coeff_star (VB_order y) (VB_order x) (s + 1) s₂
      ((K + C.Wq - x.order - y.order).toNat + 1) (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [term, coeff_smul, C.Dξ_pow_jj hF, jj_mul', jj_coeff, smul_eq_alg]; ring

end Ctx

/-! ## Compatibility with coefficient maps -/

section Map

variable {T' : Type*} [CommRing T'] [Algebra ℂ T'] (C : Ctx T) (C' : Ctx T') (f : T →ₐ[ℂ] T')

/-- A map of models. -/
structure IsMap : Prop where
  d : ∀ a, f (C.d a) = C'.d (f a)
  η : f C.η = C'.η
  φ : f C.φ = C'.φ
  q : C.q = C'.q
  Kq : C.Kq = C'.Kq
  Wq : C.Wq = C'.Wq

variable {C C' f}

/-- The coefficientwise image. -/
def mapS (f : T →ₐ[ℂ] T') (x : LaurentSeries T) : LaurentSeries T' := x.map f

theorem mapS_coeff (x : LaurentSeries T) (K : ℤ) : (mapS f x).coeff K = f (x.coeff K) := rfl

theorem VB.mapS {B : ℤ} {x : LaurentSeries T} (hx : VB B x) : VB B (mapS f x) :=
  fun K hK => by rw [mapS_coeff, hx K hK, map_zero]

theorem mapS_mul (x y : LaurentSeries T) : mapS f (x * y) = mapS f x * mapS f y :=
  HahnSeries.map_mul (f : T →ₙ+* T')

theorem mapS_add (x y : LaurentSeries T) : mapS f (x + y) = mapS f x + mapS f y := by
  ext K; simp [mapS_coeff]

theorem mapS_sub (x y : LaurentSeries T) : mapS f (x - y) = mapS f x - mapS f y := by
  ext K; simp [mapS_coeff]

theorem mapS_smul (c : ℂ) (x : LaurentSeries T) : mapS f (c • x) = c • mapS f x := by
  ext K; simp [mapS_coeff]

theorem IsMap.Dξ (h : IsMap C C' f) (s : T) (x : LaurentSeries T) :
    mapS f (C.Dξ s x) = C'.Dξ (f s) (mapS f x) := by
  ext K
  simp only [mapS_coeff, Ctx.Dξ_coeff, Ctx.Dη_apply, map_add, map_mul, h.d, h.φ, h.Kq]

theorem IsMap.Dt (h : IsMap C C' f) (s : T) (x : LaurentSeries T) :
    mapS f (C.Dt s x) = C'.Dt (f s) (mapS f x) := by
  ext K
  simp only [mapS_coeff, Ctx.Dt_coeff, Ctx.Eo_apply, Ctx.Dη_apply, map_add, map_sub, map_mul,
    map_smul, h.d, h.φ, h.η, h.q, h.Kq, h.Wq]

theorem IsMap.Dξ_pow (h : IsMap C C' f) (s : T) (k : ℕ) (x : LaurentSeries T) :
    mapS f ((C.Dξ s ^ k) x) = (C'.Dξ (f s) ^ k) (mapS f x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, h.Dξ, ih, ← Module.End.mul_apply, ← pow_succ']

theorem IsMap.Dt_pow (h : IsMap C C' f) (s : T) (k : ℕ) (x : LaurentSeries T) :
    mapS f ((C.Dt s ^ k) x) = (C'.Dt (f s) ^ k) (mapS f x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, h.Dt, ih, ← Module.End.mul_apply, ← pow_succ']

theorem IsMap.star (h : IsMap C C' f) (s₁ s₂ : T) (x y : LaurentSeries T) :
    mapS f (C.star s₁ s₂ x y) = C'.star (f s₁) (f s₂) (mapS f x) (mapS f y) := by
  ext K
  have hx := VB_order x
  have hy := VB_order y
  rw [mapS_coeff, C.coeff_star hx hy s₁ s₂ ((K - x.order - y.order).toNat + 1) (by omega),
    C'.coeff_star hx.mapS hy.mapS (f s₁) (f s₂) ((K - x.order - y.order).toNat + 1) (by omega),
    map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mapS_coeff, Ctx.term, Ctx.term, mapS_smul, mapS_mul, h.Dξ_pow, h.Dt_pow]

theorem IsMap.jj (h : IsMap C C' f) (F : T) (x : LaurentSeries T) :
    mapS f (C.jj F x) = C'.jj (f F) (mapS f x) := by
  ext K; rw [mapS_coeff, Ctx.jj_coeff, Ctx.jj_coeff, map_mul, mapS_coeff, h.Wq]

end Map

end DC1.Aprime.Model

namespace DC1.Aprime.Model.Ctx

variable {T : Type*} [CommRing T] [Algebra ℂ T] (C : Ctx T)

theorem star_eq_sum {s₁ s₂ : T} {x y : LaurentSeries T} (N : ℕ)
    (h : ∀ n, N ≤ n → C.term s₁ s₂ x y n = 0) :
    C.star s₁ s₂ x y = ∑ n ∈ Finset.range N, C.term s₁ s₂ x y n := by
  ext K
  rw [C.coeff_star (VB_order x) (VB_order y) s₁ s₂ (max N ((K - x.order - y.order).toNat + 1))
    (by omega), HahnSeries.coeff_sum]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left _ _)) fun n _ hn => ?_).symm
  rw [h n (by simpa using hn), HahnSeries.coeff_zero]

theorem star_sum_left {ι : Type*} (s₁ s₂ : T) (S : Finset ι) (x : ι → LaurentSeries T)
    (y : LaurentSeries T) : C.star s₁ s₂ (∑ i ∈ S, x i) y = ∑ i ∈ S, C.star s₁ s₂ (x i) y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [star_zero_left]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, star_add_left, ih]

theorem star_sum_right {ι : Type*} (s₁ s₂ : T) (S : Finset ι) (x : LaurentSeries T)
    (y : ι → LaurentSeries T) : C.star s₁ s₂ x (∑ i ∈ S, y i) = ∑ i ∈ S, C.star s₁ s₂ x (y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [star_zero_right]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, star_add_right, ih]

end DC1.Aprime.Model.Ctx

namespace DC1.Aprime.Model

theorem smul_mul_ls {T : Type*} [CommRing T] [Algebra ℂ T] (c : ℂ) (a b : LaurentSeries T) :
    (c • a) * b = c • (a * b) := by
  ext K
  rw [coeff_mul_Icc ((VB_order a).smul c) (VB_order b), HahnSeries.coeff_smul,
    coeff_mul_Icc (VB_order a) (VB_order b), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HahnSeries.coeff_smul, smul_mul_assoc]

end DC1.Aprime.Model
