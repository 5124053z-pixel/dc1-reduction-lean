import Mathlib

/-!
# Polynomials in `d/dL` acting on `ℂ[L]`

For `q ≠ 0`, `q(d/dL)` is surjective on `ℂ[L]` with kernel `ℂ[L]_{<μ}`, `μ` the multiplicity of
`0` as a root of `q`. (Used for the lowest coefficients `f(β + n + d/dL)` in the log model.)
-/

noncomputable section

namespace DC1.Indicial

open Polynomial

/-- `d/dL` on `ℂ[L]`. -/
abbrev Dop : Module.End ℂ ℂ[X] := Polynomial.derivative

theorem Dop_pow_apply (k : ℕ) (p : ℂ[X]) : (Dop ^ k) p = derivative^[k] p := by
  rw [Module.End.pow_apply]

theorem Dop_surj : Function.Surjective Dop := by
  intro g
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [map_add, ha, hb]⟩
  | monomial n c =>
    refine ⟨monomial (n + 1) (c / (n + 1)), ?_⟩
    show derivative _ = _
    rw [derivative_monomial]
    congr 1
    push_cast
    field_simp

theorem Dop_pow_surj (k : ℕ) : Function.Surjective (Dop ^ k) := by
  induction k with
  | zero => exact Function.surjective_id
  | succ k ih =>
    rw [pow_succ]
    exact ih.comp Dop_surj

theorem ker_Dop_pow (k : ℕ) : LinearMap.ker (Dop ^ k) = degreeLT ℂ k := by
  ext p
  rw [LinearMap.mem_ker, Dop_pow_apply, mem_degreeLT]
  constructor
  · intro h
    by_contra hd
    push_neg at hd
    have hp : p ≠ 0 := by rintro rfl; simp at hd
    have hk : k ≤ p.natDegree := by
      rw [degree_eq_natDegree hp] at hd; exact_mod_cast hd
    have := congrArg (fun q => q.coeff (p.natDegree - k)) h
    simp only [coeff_iterate_derivative, coeff_zero, Nat.sub_add_cancel hk] at this
    rw [nsmul_eq_mul] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · have : (p.natDegree.descFactorial k : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
      exact this h1
    · exact hp (leadingCoeff_eq_zero.mp h1)
  · intro h
    exact iterate_derivative_eq_zero_of_degree_lt h

theorem finrank_ker_Dop_pow (k : ℕ) : Module.finrank ℂ (LinearMap.ker (Dop ^ k)) = k := by
  rw [ker_Dop_pow, (degreeLTEquiv ℂ k).finrank_eq]
  simp

/-- Polynomials in `d/dL` do not raise the degree. -/
theorem aeval_Dop_mem (q : ℂ[X]) (k : ℕ) {p : ℂ[X]} (hp : p ∈ degreeLT ℂ k) :
    aeval Dop q p ∈ degreeLT ℂ k := by
  induction q using Polynomial.induction_on generalizing p with
  | C c => simpa [Module.algebraMap_end_apply] using Submodule.smul_mem _ c hp
  | add q r hq hr => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ (hq hp) (hr hp)
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply]
    apply ih
    rw [mem_degreeLT] at hp ⊢
    exact lt_of_le_of_lt (degree_derivative_le) hp

theorem aeval_Dop_injective {h : ℂ[X]} (h0 : h.coeff 0 ≠ 0) : Function.Injective (aeval Dop h) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro p hp
  rw [LinearMap.mem_ker] at hp
  rw [Submodule.mem_bot]
  by_contra hne
  have hsplit : aeval Dop h = h.coeff 0 • 1 + Dop * aeval Dop h.divX := by
    conv_lhs => rw [← X_mul_divX_add h]
    rw [map_add, map_mul, aeval_X, aeval_C, add_comm, Algebra.algebraMap_eq_smul_one]
  rw [hsplit] at hp
  have hq : aeval Dop h.divX p ∈ degreeLT ℂ (p.natDegree + 1) :=
    aeval_Dop_mem _ _ (mem_degreeLT.mpr (by
      rw [degree_eq_natDegree hne]; exact_mod_cast Nat.lt_succ_self _))
  have := congrArg (fun q => q.coeff p.natDegree) hp
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    Module.End.mul_apply, coeff_add, coeff_smul, smul_eq_mul, coeff_zero] at this
  have hd : (derivative (aeval Dop h.divX p)).coeff p.natDegree = 0 := by
    rw [coeff_derivative]
    rw [mem_degreeLT] at hq
    rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hq (by exact_mod_cast le_refl _)), zero_mul]
  rw [hd, add_zero] at this
  exact mul_ne_zero h0 (leadingCoeff_ne_zero.mpr hne) this

theorem aeval_Dop_surjective {h : ℂ[X]} (h0 : h.coeff 0 ≠ 0) :
    Function.Surjective (aeval Dop h) := by
  intro g
  let k := g.natDegree + 1
  let f : degreeLT ℂ k →ₗ[ℂ] degreeLT ℂ k :=
    (aeval Dop h).restrict (fun p hp => aeval_Dop_mem h k hp)
  have hinj : Function.Injective f := fun a b hab => Subtype.ext
    (aeval_Dop_injective h0 (congrArg Subtype.val hab))
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  have hg : g ∈ degreeLT ℂ k := by
    rw [mem_degreeLT]
    calc g.degree ≤ g.natDegree := degree_le_natDegree
      _ < k := by exact_mod_cast Nat.lt_succ_self _
  obtain ⟨p, hp⟩ := hsurj ⟨g, hg⟩
  exact ⟨p.1, congrArg Subtype.val hp⟩

/-- For `q ≠ 0`, `q(d/dL)` is surjective, its kernel has dimension `rootMultiplicity 0 q`, and it
is injective iff `q(0) ≠ 0`. -/
theorem aeval_Dop_props {q : ℂ[X]} (hq : q ≠ 0) :
    Function.Surjective (aeval Dop q) ∧
      Module.finrank ℂ (LinearMap.ker (aeval Dop q)) = q.rootMultiplicity 0 ∧
      FiniteDimensional ℂ (LinearMap.ker (aeval Dop q)) := by
  obtain ⟨h, hqh, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq 0
  have h0 : h.coeff 0 ≠ 0 := by
    intro h0; apply hdvd; simpa [X_dvd_iff] using h0
  have hfac : aeval Dop q = aeval Dop h * Dop ^ q.rootMultiplicity 0 := by
    conv_lhs => rw [hqh, C_0, sub_zero, mul_comm]
    rw [map_mul, map_pow, aeval_X]
  have hker : LinearMap.ker (aeval Dop q) = LinearMap.ker (Dop ^ q.rootMultiplicity 0) := by
    rw [hfac, Module.End.mul_eq_comp, LinearMap.ker_comp_of_ker_eq_bot]
    exact LinearMap.ker_eq_bot.mpr (aeval_Dop_injective h0)
  refine ⟨?_, ?_, ?_⟩
  · rw [hfac]; exact (aeval_Dop_surjective h0).comp (Dop_pow_surj _)
  · rw [hker, finrank_ker_Dop_pow]
  · rw [hker, ker_Dop_pow]
    exact LinearEquiv.finiteDimensional (degreeLTEquiv ℂ _).symm

theorem aeval_Dop_injective_iff {q : ℂ[X]} (hq : q ≠ 0) :
    Function.Injective (aeval Dop q) ↔ q.eval 0 ≠ 0 := by
  obtain ⟨-, h2, h3⟩ := aeval_Dop_props hq
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero, h2]
  rw [Ne, ← IsRoot.def, ← rootMultiplicity_pos hq]
  omega

end DC1.Indicial
