import DC1.H1C.Nodes

/-!
# The exits `onerootdesc_exit'`, `cyclic_exit'` (same types as in `DC1/H1/Descent.lean`)

`descend` (rotation invariants are pull-backs along `z = (x - c)^{-e}`), the local node
(`onerootdesc_lattice` / `cyclic_lattice`, open), and `exit_core` (the descended element of `𝒞`
and `e · N = N(y)`).
-/

noncomputable section

namespace DC1.H1C

open DC1 Polynomial

theorem two_le_e {y : CElt} {a b a' b' e : ℕ} (hy : y.IsTypeF a b a' b' e) : 2 ≤ e := by
  obtain ⟨-, Pt, Qt, -, -, -, -, -, -, -, -, -, -, he2, -, -⟩ := id hy
  exact he2

/-- **D2** (Theorem `C:thm:onerootdesc`, exit). -/
theorem onerootdesc_exit' (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) (X : XSide y a b a' b') (hη : Heta X.phiHat e)
    (c σ₀ ζ : ℂ) (μ : Kt) (hσ : X.σ = C σ₀ * (Polynomial.X - C c) ^ b)
    (hg : GaugeInv X e c ζ μ) : ∃ z : CElt, e * z.N = y.N := by
  have he : 0 < e := by have := two_le_e hy; omega
  obtain ⟨hζ, hζ0, hTinv, hVinv⟩ := hg
  obtain ⟨Tz, hTz⟩ := descend c he hζ hζ0 hTinv
  obtain ⟨Vz, hVz⟩ := descend c he hζ hζ0 hVinv
  obtain ⟨φ, W, s, q, hs0, hq0, hs, hWq, hTW, hVW⟩ :=
    onerootdesc_lattice y a b a' b' e hy hH X hη c σ₀ ζ μ hσ ⟨hζ, hζ0, hTinv, hVinv⟩ he Tz Vz
      hTz hVz
  exact exit_core X he hζ c μ φ Tz Vz hTz hVz W s q hs0 hq0 hs hWq hTW hVW

/-- **C2** (Theorem `C:thm:cyclic`, steps (a)–(f)). -/
theorem cyclic_exit' (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) (X : XSide y a b a' b') (hη : Heta X.phiHat e)
    (c σ₀ κ' ζ : ℂ) (k : ℕ) (μ : Kt) (hk : 1 ≤ k) (hka : k < a) (hκ : κ' ≠ 0)
    (hσ : X.σ = C σ₀ * (Polynomial.X - C c) ^ (a + e * k) *
        ((Polynomial.X - C c) ^ e - C κ') ^ (a - k))
    (hg : GaugeInv X e c ζ μ) : ∃ z : CElt, e * z.N = y.N := by
  have he : 0 < e := by have := two_le_e hy; omega
  obtain ⟨hζ, hζ0, hTinv, hVinv⟩ := hg
  obtain ⟨Tz, hTz⟩ := descend c he hζ hζ0 hTinv
  obtain ⟨Vz, hVz⟩ := descend c he hζ hζ0 hVinv
  obtain ⟨φ, W, s, q, hs0, hq0, hs, hWq, hTW, hVW⟩ :=
    cyclic_lattice y a b a' b' e hy hH X hη c σ₀ κ' ζ k μ hk hka hκ hσ ⟨hζ, hζ0, hTinv, hVinv⟩ he
      Tz Vz hTz hVz
  exact exit_core X he hζ c μ φ Tz Vz hTz hVz W s q hs0 hq0 hs hWq hTW hVW

end DC1.H1C
