import DC1.GGV.Lead
import DC1.GGVB.Thm41
import DC1.GGVB.Alg11
import DC1.GGVB.Alg
import DC1.GGVB.Face

/-!
# Statements handed to the GGVB agent (`DC1/GGVB/`)

These are the exact forms consumed by the proof of `ggv_C'` in `DC1/GGV/Main.lean`.
GGVB proves each with the identical statement (same name, primed, e.g. `DC1.GGVB.thm41'`);
each statement below is closed by the corresponding GGVB theorem.

* `thm41`   — GGV Thm 4.1, existence of `F` (via Joseph Cor. 3.5 = B-2, and `DC1.Poisson.B3`);
* `alg11`   — the replacement of GGV Prop 2.4 / Thm 4.1 (1)–(3) at `(1,1)`;
* `alg1k`, `alg1k'` — GGV Lemma 6.4 in the two needed directions;
* `face_step`, `face_step'` — the replacement of the `(−1,1)` arguments of GGV Lemma 6.7 / Prop 6.9
  (see `PLAN.md` §3).
-/

noncomputable section

namespace DC1.GGV

open DC1.Found DC1.Poisson MvPolynomial

/-- **GGV Thm 4.1 (existence of `F`)**, through B-2 (Joseph Cor. 3.5) and B-3.
For a realised `x` and `ρ, σ ≥ 1`, the leading form of `P` is a polynomial `f` of positive weight,
and there is `F` of weight `ρ+σ` with `{f, F} = f`. -/
theorem thm41 {ρ σ : ℕ} (hρ : 1 ≤ ρ) (hσ : 1 ≤ σ) {x : CElt} (hx : x.Realised) {Pt : Rt}
    (hP : ιR Pt = x.P) :
    0 < vR ρ σ Pt ∧ ∃ f F : Pol, ιP f = ℓR ρ σ Pt ∧
      IsWeightedHomogeneous (wt ρ σ) f (vR ρ σ Pt).toNat ∧
      IsWeightedHomogeneous (wt ρ σ) F (ρ + σ) ∧ pb f F = f := by
  exact DC1.GGVB.thm41' hρ hσ hx hP

/-- **Direction `(1,1)`** (replaces GGV Prop 2.4 and Thm 4.1 (1)–(3) where `ggv_C` needs them):
after a linear symplectic change of variables `f` is a monomial `μ t^p ξ^q` with `p ≠ q`. -/
theorem alg11 {f F : Pol} {n : ℕ} (hf : IsWeightedHomogeneous (wt 1 1) f n) (hf0 : f ≠ 0)
    (hF : IsWeightedHomogeneous (wt 1 1) F 2) (h : pb f F = f) :
    ∃ (a b c d μ : ℂ) (p q : ℕ), a * d - b * c = 1 ∧ μ ≠ 0 ∧ p ≠ q ∧
      aeval ![C a * tP + C b * ξP, C c * tP + C d * ξP] f = C μ * tP ^ p * ξP ^ q := by
  exact DC1.GGVB.alg11' hf hf0 hF h

/-- **GGV Lemma 6.4**, direction `σ > ρ ≥ 1`: if `f` is not a monomial then `σ = kρ` and
`f = c t^e (ξ + β t^k)^J`, `β ≠ 0`, `J ≥ 1`. -/
theorem alg1k {ρ σ : ℕ} (hρ : 1 ≤ ρ) (hρσ : ρ < σ) {f F : Pol} {n : ℕ}
    (hf : IsWeightedHomogeneous (wt ρ σ) f n) (hF : IsWeightedHomogeneous (wt ρ σ) F (ρ + σ))
    (h : pb f F = f) {u v : Fin 2 →₀ ℕ} (hu : u ∈ f.support) (hv : v ∈ f.support) (huv : u ≠ v) :
    ∃ (k : ℕ) (c β : ℂ) (e J : ℕ), 1 ≤ k ∧ σ = k * ρ ∧ c ≠ 0 ∧ β ≠ 0 ∧ 1 ≤ J ∧
      f = C c * tP ^ e * (ξP + C β * tP ^ k) ^ J := by
  exact DC1.GGVB.alg1k' hρ hρσ hf hF h hu hv huv

/-- **GGV Lemma 6.4**, direction `ρ > σ ≥ 1` (the mirror image of `alg1k`). -/
theorem alg1k' {ρ σ : ℕ} (hσ : 1 ≤ σ) (hσρ : σ < ρ) {f F : Pol} {n : ℕ}
    (hf : IsWeightedHomogeneous (wt ρ σ) f n) (hF : IsWeightedHomogeneous (wt ρ σ) F (ρ + σ))
    (h : pb f F = f) {u v : Fin 2 →₀ ℕ} (hu : u ∈ f.support) (hv : v ∈ f.support) (huv : u ≠ v) :
    ∃ (k : ℕ) (c β : ℂ) (e J : ℕ), 1 ≤ k ∧ ρ = k * σ ∧ c ≠ 0 ∧ β ≠ 0 ∧ 1 ≤ J ∧
      f = C c * ξP ^ e * (tP + C β * ξP ^ k) ^ J := by
  exact DC1.GGVB.alg1k'' hσ hσρ hf hF h hu hv huv

/-- **Face step** (replaces the direction `(−1,1)` in GGV Lemma 6.7 / Prop 6.9).
`(a,b)` is the unique maximiser of `i + j` on the finite set `T`, and some point lies strictly
above it. Then some direction `(ρ,σ)`, `1 ≤ ρ < σ`, has a face through `(a,b)` and a second point,
contained in `{j ≥ b}`. -/
theorem face_step (T : Finset (ℤ × ℤ)) {a b : ℤ} (hq : (a, b) ∈ T)
    (hmax : ∀ p ∈ T, p.1 + p.2 ≤ a + b) (huniq : ∀ p ∈ T, p.1 + p.2 = a + b → p = (a, b))
    (hex : ∃ p ∈ T, b < p.2) :
    ∃ ρ σ : ℕ, 1 ≤ ρ ∧ ρ < σ ∧ (∀ p ∈ T, (ρ : ℤ) * p.1 + σ * p.2 ≤ ρ * a + σ * b) ∧
      (∃ p ∈ T, p ≠ (a, b) ∧ (ρ : ℤ) * p.1 + σ * p.2 = ρ * a + σ * b) ∧
      (∀ p ∈ T, (ρ : ℤ) * p.1 + σ * p.2 = ρ * a + σ * b → b ≤ p.2) := by
  exact DC1.GGVB.face_step' T hq hmax huniq hex

/-- Mirror image of `face_step`: a point strictly to the right gives `ρ > σ ≥ 1` and a face in
`{i ≥ a}`. -/
theorem face_step' (T : Finset (ℤ × ℤ)) {a b : ℤ} (hq : (a, b) ∈ T)
    (hmax : ∀ p ∈ T, p.1 + p.2 ≤ a + b) (huniq : ∀ p ∈ T, p.1 + p.2 = a + b → p = (a, b))
    (hex : ∃ p ∈ T, a < p.1) :
    ∃ ρ σ : ℕ, 1 ≤ σ ∧ σ < ρ ∧ (∀ p ∈ T, (ρ : ℤ) * p.1 + σ * p.2 ≤ ρ * a + σ * b) ∧
      (∃ p ∈ T, p ≠ (a, b) ∧ (ρ : ℤ) * p.1 + σ * p.2 = ρ * a + σ * b) ∧
      (∀ p ∈ T, (ρ : ℤ) * p.1 + σ * p.2 = ρ * a + σ * b → a ≤ p.1) := by
  exact DC1.GGVB.face_step'' T hq hmax huniq hex

end DC1.GGV
