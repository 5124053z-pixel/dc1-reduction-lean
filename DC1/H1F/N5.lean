import DC1.H1F.Global
import DC1.H1F.RH
import DC1.H1F.Transfer

/-!
# N5 `descent_field'` (route via Lüroth)

1. `luroth_gen`: `F₀ = ℂ(s)` (Mathlib's Lüroth, transported along `toRat`), `z = A(s)/B(s)`.
2. `unram_transfer`, `unram_infty`: `hfin`/`hinf` give "`R = A/B` is unramified over `ℂ*`":
   `(A - cB)(r) = 0, c ≠ 0 ⇒ (A - cB)'(r) ≠ 0`, and at `s = ∞`, `deg (A - c_∞ B) = n - 1`.
3. `rh`: elementary Riemann–Hurwitz on `ℙ¹` via `W = A'B - AB'`: `R = c μ^d`, `μ` Möbius.
4. `kummer_step`: `s' = c^{1/d} μ(s)`.
-/

noncomputable section

namespace DC1.H1F

open DC1 DC1.HalfInt DC1.H1Band DC1.H1B Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

theorem descent_field' (hcov : H1Cover.CoverGm) (z : Kt) (hz : dKt z ≠ 0)
    (F₀ : IntermediateField ℂ Kt) (hzF : z ∈ F₀)
    (hfin : ∀ x₀ : ℂ, IsU0 (lser (transK x₀ z)) → IsU0 (lser (transK x₀ (dKt z))))
    (hinf0 : IsU0 (Ψ z)) (w : LS) (hwz : w = Ψ z - HahnSeries.C ((Ψ z).coeff 0))
    (hw : w ∈ ballLS 1) (hw0 : w ≠ 0) (hinf : ∀ f ∈ F₀, ∃ φ : LS, Ψ f = psi w hw hw0 φ) :
    ∃ (d : ℕ) (s : Kt), 0 < d ∧ s ∈ F₀ ∧ s ^ d = z ∧ F₀ ≤ IntermediateField.adjoin ℂ {s} := by
  obtain ⟨s, hst, hsF, hF, A, B, hcop, hB0, hAB⟩ := luroth_gen hz hzF
  have hBs : aeval s B ≠ 0 := fun h => hst ⟨B, hB0, h⟩
  have hU : ∀ r c : ℂ, c ≠ 0 → (A - C c * B).eval r = 0 →
      (derivative (A - C c * B)).eval r ≠ 0 := by
    intro r c hc hr
    have hBr : B.eval r ≠ 0 := by
      intro hB
      have hA : A.eval r = 0 := by
        have := hr; rw [eval_sub, eval_mul, eval_C, hB, mul_zero, sub_zero] at this; exact this
      obtain ⟨u, v, huv⟩ := hcop
      have := congrArg (eval r) huv
      rw [eval_add, eval_mul, eval_mul, hA, hB, mul_zero, mul_zero, add_zero, eval_one] at this
      exact zero_ne_one this
    exact unram_transfer hfin hwz hw hw0 hinf hsF hst hAB hc hBr hr
  have hUi : A.natDegree = B.natDegree →
      (A - C (A.leadingCoeff / B.leadingCoeff) * B).natDegree + 1 = A.natDegree := by
    intro hdeg
    have hn := nonconst hz hBs hAB
    rw [← hdeg, max_self] at hn
    exact unram_infty hfin hwz hw hw0 hinf hsF hst hB0 hAB hdeg hn
  obtain ⟨c, d, α, β, γ, δ, hc, hd, hdet, heq⟩ := rh hcop (nonconst hz hBs hAB) hU hUi
  exact kummer_step hsF hst hF hB0 hAB hc hd hdet heq

end DC1.H1F
