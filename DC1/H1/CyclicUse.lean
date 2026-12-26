import DC1.H1G.Nodes
import DC1.H1G.Shape

/-!
# `cyclic_gauge` with the proved nodes

Same statement as `H1Cyc.cyclic_gauge'` (in `Cyclic.lean`), with C1, C2, C4, C5 replaced by the
proved primed copies of `DC1/H1G/` and C3 by `H1RZ.zero_lattice'` (via `zero_lattice`).
`DC1/H1G/Nodes.lean` imports `DC1.H1C.Rotc → Build → ExtD → DC1.H1.Descent`, so this file is
downstream of `Descent.lean` and cannot be imported by it.
-/

noncomputable section

namespace DC1.H1Cyc

open DC1 DC1.HalfInt DC1.H1B Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

theorem cyclic_gauge'' (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) (X : XSide y a b a' b') (hη : Heta X.phiHat e)
    (hn : nRoots X.σ = e + 1) :
    ∃ (c σ₀ κ' ζ : ℂ) (k : ℕ) (μ : Kt), 1 ≤ k ∧ k < a ∧ κ' ≠ 0 ∧
      X.σ = C σ₀ * (Polynomial.X - C c) ^ (a + e * k) *
        ((Polynomial.X - C c) ^ e - C κ') ^ (a - k) ∧ GaugeInv X e c ζ μ := by
  obtain ⟨-, Pt, Qt, -, -, -, -, ha0, hab, -, -, -, -, he2, -⟩ := id hy
  have hb : b = a * (e + 1) := H1Poly.b_eq_of_H1 hab hH
  obtain ⟨G, hG⟩ := lemG X.T X.V a X.σ ha0 X.ordT X.lcT X.comm
  have hσdeg : X.σ.natDegree = a * (e + 1) := X.degσ.trans hb
  have hσ : X.σ ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hσdeg
    have : 0 < a * (e + 1) := Nat.mul_pos ha0 (by omega)
    omega
  have hz := dKt_zfun_ne_zero ha0 hσ hG
  have h2 : 2 ≤ nRoots X.σ := by omega
  obtain ⟨d, s, hd, hs, hP⟩ := descent_root y a b a' b' e hy hH X hη h2 G hG hz
  obtain ⟨pT, hpT, hpTs⟩ := hP X.T (Or.inl rfl)
  obtain ⟨pV, hpV, hpVs⟩ := hP X.V (Or.inr rfl)
  obtain ⟨hs', T', hT'⟩ := pull_of_root' _ s hz hd hs pT hpTs
  obtain ⟨hs'', V', hV'⟩ := pull_of_root' _ s hz hd hs pV hpVs
  rw [hpT] at hT'
  rw [hpV] at hV'
  obtain ⟨hzU, hzo⟩ := H1F.z_infty' ha0.ne' hσdeg hG h2
  obtain ⟨hU, ho⟩ := root_infty' hd hs hzU hzo
  have hs0 : s ≠ 0 := by
    rintro rfl; rw [zero_pow hd.ne'] at hs; exact zfun_ne_zero ha0 hσ hG hs.symm
  have hsq : Squarefree (IsFractionRing.num ℂ[X] s) := by
    by_contra hsq
    have hnum : IsFractionRing.num ℂ[X] s ≠ 0 := fun h0 =>
      hs0 (IsFractionRing.eq_zero_of_num_eq_zero h0)
    obtain ⟨c, hc⟩ := exists_multiple_root hnum hsq
    obtain ⟨l, hl, ⟨D⟩⟩ := zero_lattice y a b a' b' e hy hH X hη hn G hG hd s hs hs' T' V' hT' hV'
      c _ hc rfl
    exact twlat_root_of_unity hc hl D
  obtain ⟨c₀, s₁, κ, κ', σ₀, k, hk1, hka, hκ, hκ', hsf, hσf⟩ :=
    cyclic_shape' ha0 he2 hσdeg hn hG hd hs hsq hU ho
  have he0 : e ≠ 0 := by omega
  set ζ := Complex.exp (2 * Real.pi * Complex.I / e)
  have hζ : IsPrimitiveRoot ζ e := Complex.isPrimitiveRoot_exp e he0
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  subst hsf
  refine ⟨c₀, σ₀, κ', ζ, k, omegaG X.T X.σ a, hk1, hka, hκ', hσf, hζ, hζ0, ?_, ?_⟩
  · have := rotInv_of_pull' hζ hζ0 c₀ s₁ κ hs' T'; rwa [hT'] at this
  · have := rotInv_of_pull' hζ hζ0 c₀ s₁ κ hs' V'; rwa [hV'] at this

end DC1.H1Cyc
