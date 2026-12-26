import DC1.Aprime.Symbol
import DC1.AprimeB.T5c

/-!
# T5c (handed to AprimeB): exactness of `F₀^{s*}` (Lemmas 4, 5 + Lemma 3 ⇒ Prop. 3.1)

Statement consumed by `edge_case` (`Edge.lean`). `σ hq Kq` is the symbol map of
`Symbol.lean` (`σ_mul`: it turns products in `Rt` into `(ctxK ..).star 0 0`).
Lemma 3 (T5d) is already proved: `DC1.Aprime.Model.Ctx.lemma3` (`Model.lean`).
A partial construction of `P^s` over `Kt[s]` is in `Power.lean` (sorry-free so far:
`PD.G`, `PD.A_eq : mapS shiftHom G = A G`); the remaining steps are listed in `PLAN.md`.
-/

noncomputable section

namespace DC1.Aprime

open Polynomial HahnSeries Model AlgebraicAnalysis

local notation "ι" => algebraMap ℂ[X] Kt

/-- T5c: if `[P, Q] = 1` and the `(q, Kq)`-symbol of `P` is
`τ^{-Wq} F₀(η) + O(τ^{1-Wq})`, then `F₀^{s*}` is `∇`-exact for `s* = (q - Kq)/Wq`:
`g' + s* (F₀'/F₀) g = 1` for some `g ∈ ℂ(η)`. -/
theorem exact_sstar {q : ℕ} (hq : 0 < q) {Kq Wq : ℤ} (he : (q : ℤ) < Kq) (hW : Kq - q < Wq)
    {F₀ : ℂ[X]} (hF : F₀ ≠ 0) {Pt Qt : Rt} (hPQ : Pt * Qt - Qt * Pt = 1)
    (hp1 : VB (-Wq) (σ hq Kq Pt))
    (hp2 : VB (-Wq + 1) (σ hq Kq Pt - single (-Wq) (ι F₀))) :
    ∃ g : Kt, dKt g + algebraMap ℂ Kt ((((q : ℝ) - Kq) / Wq : ℝ) : ℂ) *
      (dKt (ι F₀) / ι F₀) * g = 1 :=
  DC1.AprimeB.exact_sstar' hq he hW hF hPQ hp1 hp2

end DC1.Aprime
