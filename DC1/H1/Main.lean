import DC1.Found.API
import DC1.H1.CaseA
import DC1.H1.Descent
import DC1.ThmX.Main
import DC1.H1.CyclicUse
import DC1.H1C.Main
import DC1.H1B.CaseA

noncomputable section

namespace DC1

/-- Corollary `C:cor:H1`: for `H = 1` there is an element of `𝒞` with smaller `N`. -/
theorem H1 (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) : ∃ z : CElt, z.N < y.N := by
  -- data of type (F)
  have hy' := hy
  obtain ⟨-, Pt, Qt, -, -, -, -, ha0, hab, -, -, -, -, he2, -, -⟩ := hy'
  have hb : b = a * (e + 1) := H1Poly.b_eq_of_H1 hab hH
  -- x-side realisation, Theorem X, Lemma G
  obtain ⟨X⟩ := exists_xside y a b a' b' e hy
  have hη := DC1.ThmX.thmX_Heta' y a b a' b' e hy hH X
  obtain ⟨G, hG⟩ := lemG X.T X.V a X.σ ha0 X.ordT X.lcT X.comm
  have hσdeg : X.σ.natDegree = a * (e + 1) := X.degσ.trans hb
  obtain ⟨h1, hle⟩ := H1Poly.nRoots_bounds (Nat.pos_iff_ne_zero.1 ha0) hσdeg hG
  -- the three cases give `z` with `e · N(z) = N(y)` (case (A) is impossible)
  have key : ∃ z : CElt, e * z.N = y.N := by
    rcases Nat.lt_or_ge (nRoots X.σ) 2 with hn | hn
    · -- one root: gauge (`DC1/H1/Gauge.lean`) and exit (`DC1/H1C/Main.lean`)
      obtain ⟨c, σ₀, ζ, μ, hσ, hg⟩ := H1Skew.onerootdesc_gauge' y a b a' b' e hy X hη
        (by unfold nRoots at hn ⊢; omega)
      exact H1C.onerootdesc_exit' y a b a' b' e hy hH X hη c σ₀ ζ μ hσ hg
    · rcases Nat.lt_or_ge e (nRoots X.σ) with hn' | hn'
      · -- cyclic: gauge (`DC1/H1/CyclicUse.lean`) and exit (`DC1/H1C/Main.lean`)
        obtain ⟨c, σ₀, κ', ζ, k, μ, hk, hka, hκ, hσ, hg⟩ :=
          H1Cyc.cyclic_gauge'' y a b a' b' e hy hH X hη (by unfold nRoots at hn' ⊢; omega)
        exact H1C.cyclic_exit' y a b a' b' e hy hH X hη c σ₀ κ' ζ k μ hk hka hκ hσ hg
      · -- case (A) is impossible (`DC1/H1B/CaseA.lean`)
        obtain ⟨ℓ, l, hℓ, hl, ⟨D⟩⟩ :=
          H1B.caseA_steps_core' H1Cover.cover_Gm y a b a' b' e hy hH X hη hn hn'
        exact (twlat_root_of_unity hℓ hl D).elim
  obtain ⟨z, hz⟩ := key
  have hpos := CElt.N_pos y
  refine ⟨z, ?_⟩
  have : 0 < z.N := by
    rcases Nat.eq_zero_or_pos z.N with h | h
    · rw [h, mul_zero] at hz; omega
    · exact h
  nlinarith

end DC1
