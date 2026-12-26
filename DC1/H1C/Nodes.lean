import DC1.H1C.Exit
import DC1.H1C.Descend
import DC1.H1C.RenormUse

/-!
# The local (lattice) nodes of the two exits (open parts: the sub-nodes of `Renorm.lean`)

`onerootdesc_lattice`, `cyclic_lattice` are derived from `glue` (`Local.lean`) and
`onerootdesc_local`, `cyclic_local`, which are derived (`localLattices_of_renorm`, `LocalZ.lean`:
K1 lattices `L_{x_*}`, gauge by `u^k·unit`, pull-back along the unramified `z` at `x_* ≠ c`) from the
nodes `onerootdesc_renorm`, `cyclic_renorm` (derived in `Renorm.lean` from four `sorry` sub-nodes): a `z`-side gauge `φ` and a finite set
`Z ∋ 0` such that the total `x`-side gauge `μ + z'·φ(z)` has at most simple poles with integer
residues at the points `x_* ≠ c` over `z ∉ Z` (regular off a finite set), and stable lattices of
`gaugeR φ T_z, gaugeR φ V_z` at the points of `Z`.
Paper: K5 (`DC1.H1B.K5_res`) at `x_* ≠ c` with `σ(x_*) ≠ 0` for the gauge `-r/(aσ)`; invariance of
`(μ + r/(aσ)) dx` to write it as `z'·φ₁(z)`; `Z = {0}` (onerootdesc: `x = ∞`, `Û`, Claims 1, 2,
`z^{β'/e}`) resp. `Z = {0, 1/κ'}` (cyclic: also the Fuchsian roots, `roots:lem:zero`(i)).

After the descent (`descend`: `z^* T_z = gaugeR μ T`, `z^* V_z = gaugeR μ V`, `z = (x - c)^{-e}`),
the only missing input of `exit_core` is a space `W'' ⊂ ℂ(z)` with `s ℂ[z] ⊂ W'' ⊂ q⁻¹ ℂ[z]`,
stable under a `z`-side gauge `gaugeR φ` of `T_z, V_z`. In the paper `W''` is the set of `u ∈ ℂ(z)`
lying in a stable lattice `𝓛_{z_*}` of `ℂ((z - z_*))` for every `z_* ∈ ℂ`.

**Why a free `z`-side gauge `φ`.** `GaugeInv` fixes only *some* `μ ∈ ℂ(x)` with `gaugeR μ T`,
`gaugeR μ V` rotation invariant, not the paper's `h'/h` (`h = e^{q₀(1/x)} R₀`, Lemma `C:lem:gauge`;
resp. `g` of `roots:prop:z`(4)). Two such `μ` differ by an invariant `ν` (`gaugeR δ` fixes an
operator of order `≥ 1` only for `δ = 0`), and `ν dx = φ₁(z) dz` with `φ₁ ∈ ℂ(z)`; so
`T_z = gaugeR φ₁ T_z^{paper}`. The paper's conjugation by `z^{β'/e}` (onerootdesc) resp.
`h = z^{δ₀}(z-1)^{-β'/e}` (cyclic, step (d)) is again a gauge `gaugeR φ₂` with `φ₂ ∈ ℂ(z)`.
Hence `φ = φ₂ - φ₁` (up to the affine change `z ↦ 1 + κ z` in the cyclic case).

Content of the proofs (paper):
* `onerootdesc_lattice`: Theorem `C:thm:onerootdesc`, paragraphs "Lattices at `z_* ≠ 0`" (K5 at
  `x_* ≠ c`, `h⁻¹ L_{x_*}`), "Lattice at `z = 0`" (`x = ∞`: `Û = U_1(β̂)` of Theorem `C:thm:X`(1),
  Claims 1 and 2 of `C:thm:cyclic`(c), `Γ̂ = h R h⁻¹` from the normal form `C:prop:W2`,
  `roots:prop:rot`), "Conjugation" (`z^{-β'/e}`), and `W'` "exactly as in step (e)".
* `cyclic_lattice`: Theorem `C:thm:cyclic` steps (a)–(d) (K5 at the unramified points,
  `roots:lem:zero`(i) at the zeros of `z`, `Û` at `x = ∞`, Claims 1, 2), with
  `C:prop:ramzero` / `roots:cor:cyclic` for the shape of `z`.
-/

noncomputable section

namespace DC1.H1C

open DC1 Polynomial DC1.H1B DC1.HalfInt DC1.H1Band

local notation "ι" => algebraMap ℂ[X] Kt

/-- **D2-ren** (Theorem `C:thm:onerootdesc`: lattices at `z_* ≠ 0` from `L_{x_*}` and K5, at
`z = 0` from `Û` and Claims 1, 2, conjugation by `z^{-β'/e}`; plus the renormalisation of `μ`). -/
theorem onerootdesc_renorm (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) (X : XSide y a b a' b') (hη : Heta X.phiHat e)
    (c σ₀ ζ : ℂ) (μ : Kt) (hσ : X.σ = C σ₀ * (Polynomial.X - C c) ^ b)
    (hg : GaugeInv X e c ζ μ) (he : 0 < e) (Tz Vz : Rt)
    (hT : zPull (zK c e) (dKt_zK_ne_zero c he) Tz = gaugeR μ X.T)
    (hV : zPull (zK c e) (dKt_zK_ne_zero c he) Vz = gaugeR μ X.V) :
    ∃ (φ : Kt) (Z : Finset ℂ), (0 : ℂ) ∈ Z ∧
      FinitePartOK c e (μ + dKt (zK c e) * compK (zK c e) (dKt_zK_ne_zero c he) φ) Z ∧
      ∀ r ∈ Z, ∃ (L : Submodule ℂ LS) (M : ℕ), ballLS M ≤ L ∧ L ≤ ballLS (-(M : ℤ)) ∧
        (∀ u ∈ L, actL (transR r (gaugeR φ Tz)) u ∈ L) ∧
        (∀ u ∈ L, actL (transR r (gaugeR φ Vz)) u ∈ L) := by
  exact onerootdesc_renorm' y a b a' b' e hy hH X hη c σ₀ ζ μ hσ hg he Tz Vz hT hV

/-- **C2-ren** (Theorem `C:thm:cyclic`, steps (a)–(d); plus the renormalisation of `μ`). -/
theorem cyclic_renorm (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) (X : XSide y a b a' b') (hη : Heta X.phiHat e)
    (c σ₀ κ' ζ : ℂ) (k : ℕ) (μ : Kt) (hk : 1 ≤ k) (hka : k < a) (hκ : κ' ≠ 0)
    (hσ : X.σ = C σ₀ * (Polynomial.X - C c) ^ (a + e * k) *
        ((Polynomial.X - C c) ^ e - C κ') ^ (a - k))
    (hg : GaugeInv X e c ζ μ) (he : 0 < e) (Tz Vz : Rt)
    (hT : zPull (zK c e) (dKt_zK_ne_zero c he) Tz = gaugeR μ X.T)
    (hV : zPull (zK c e) (dKt_zK_ne_zero c he) Vz = gaugeR μ X.V) :
    ∃ (φ : Kt) (Z : Finset ℂ), (0 : ℂ) ∈ Z ∧
      FinitePartOK c e (μ + dKt (zK c e) * compK (zK c e) (dKt_zK_ne_zero c he) φ) Z ∧
      ∀ r ∈ Z, ∃ (L : Submodule ℂ LS) (M : ℕ), ballLS M ≤ L ∧ L ≤ ballLS (-(M : ℤ)) ∧
        (∀ u ∈ L, actL (transR r (gaugeR φ Tz)) u ∈ L) ∧
        (∀ u ∈ L, actL (transR r (gaugeR φ Vz)) u ∈ L) := by
  exact cyclic_renorm' y a b a' b' e hy hH X hη c σ₀ κ' ζ k μ hk hka hκ hσ hg he Tz Vz hT hV

theorem onerootdesc_local (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) (X : XSide y a b a' b') (hη : Heta X.phiHat e)
    (c σ₀ ζ : ℂ) (μ : Kt) (hσ : X.σ = C σ₀ * (Polynomial.X - C c) ^ b)
    (hg : GaugeInv X e c ζ μ) (he : 0 < e) (Tz Vz : Rt)
    (hT : zPull (zK c e) (dKt_zK_ne_zero c he) Tz = gaugeR μ X.T)
    (hV : zPull (zK c e) (dKt_zK_ne_zero c he) Vz = gaugeR μ X.V) :
    ∃ φ : Kt, LocalLattices (gaugeR φ Tz) (gaugeR φ Vz) := by
  obtain ⟨φ, Z, hZ0, hren, hZ⟩ :=
    onerootdesc_renorm y a b a' b' e hy hH X hη c σ₀ ζ μ hσ hg he Tz Vz hT hV
  exact ⟨φ, localLattices_of_renorm X.z X.real X.T X.V (fun w hw => Aprime.act_mem_Wsp X.z X.hT hw)
    (fun w hw => act_mem_Wsp_Q X.z X.hV hw) c he μ φ Tz Vz hT hV Z hZ0 hren hZ⟩

theorem cyclic_local (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) (X : XSide y a b a' b') (hη : Heta X.phiHat e)
    (c σ₀ κ' ζ : ℂ) (k : ℕ) (μ : Kt) (hk : 1 ≤ k) (hka : k < a) (hκ : κ' ≠ 0)
    (hσ : X.σ = C σ₀ * (Polynomial.X - C c) ^ (a + e * k) *
        ((Polynomial.X - C c) ^ e - C κ') ^ (a - k))
    (hg : GaugeInv X e c ζ μ) (he : 0 < e) (Tz Vz : Rt)
    (hT : zPull (zK c e) (dKt_zK_ne_zero c he) Tz = gaugeR μ X.T)
    (hV : zPull (zK c e) (dKt_zK_ne_zero c he) Vz = gaugeR μ X.V) :
    ∃ φ : Kt, LocalLattices (gaugeR φ Tz) (gaugeR φ Vz) := by
  obtain ⟨φ, Z, hZ0, hren, hZ⟩ :=
    cyclic_renorm y a b a' b' e hy hH X hη c σ₀ κ' ζ k μ hk hka hκ hσ hg he Tz Vz hT hV
  exact ⟨φ, localLattices_of_renorm X.z X.real X.T X.V (fun w hw => Aprime.act_mem_Wsp X.z X.hT hw)
    (fun w hw => act_mem_Wsp_Q X.z X.hV hw) c he μ φ Tz Vz hT hV Z hZ0 hren hZ⟩

/-- **D2-lat** (local part of Theorem `C:thm:onerootdesc`). -/
theorem onerootdesc_lattice (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) (X : XSide y a b a' b') (hη : Heta X.phiHat e)
    (c σ₀ ζ : ℂ) (μ : Kt) (hσ : X.σ = C σ₀ * (Polynomial.X - C c) ^ b)
    (hg : GaugeInv X e c ζ μ) (he : 0 < e) (Tz Vz : Rt)
    (hT : zPull (zK c e) (dKt_zK_ne_zero c he) Tz = gaugeR μ X.T)
    (hV : zPull (zK c e) (dKt_zK_ne_zero c he) Vz = gaugeR μ X.V) :
    ∃ (φ : Kt) (W : Submodule ℂ Kt) (s q : ℂ[X]), s ≠ 0 ∧ q ≠ 0 ∧
      (∀ p : ℂ[X], ι (s * p) ∈ W) ∧ (∀ w ∈ W, ι q * w ∈ (algebraMap ℂ[X] Kt).range) ∧
      (∀ w ∈ W, act (gaugeR φ Tz) w ∈ W) ∧ (∀ w ∈ W, act (gaugeR φ Vz) w ∈ W) := by
  obtain ⟨φ, h⟩ := onerootdesc_local y a b a' b' e hy hH X hη c σ₀ ζ μ hσ hg he Tz Vz hT hV
  exact ⟨φ, lattice_of_local h⟩

/-- **C2-lat** (local part of Theorem `C:thm:cyclic`, steps (a)–(d)). -/
theorem cyclic_lattice (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) (X : XSide y a b a' b') (hη : Heta X.phiHat e)
    (c σ₀ κ' ζ : ℂ) (k : ℕ) (μ : Kt) (hk : 1 ≤ k) (hka : k < a) (hκ : κ' ≠ 0)
    (hσ : X.σ = C σ₀ * (Polynomial.X - C c) ^ (a + e * k) *
        ((Polynomial.X - C c) ^ e - C κ') ^ (a - k))
    (hg : GaugeInv X e c ζ μ) (he : 0 < e) (Tz Vz : Rt)
    (hT : zPull (zK c e) (dKt_zK_ne_zero c he) Tz = gaugeR μ X.T)
    (hV : zPull (zK c e) (dKt_zK_ne_zero c he) Vz = gaugeR μ X.V) :
    ∃ (φ : Kt) (W : Submodule ℂ Kt) (s q : ℂ[X]), s ≠ 0 ∧ q ≠ 0 ∧
      (∀ p : ℂ[X], ι (s * p) ∈ W) ∧ (∀ w ∈ W, ι q * w ∈ (algebraMap ℂ[X] Kt).range) ∧
      (∀ w ∈ W, act (gaugeR φ Tz) w ∈ W) ∧ (∀ w ∈ W, act (gaugeR φ Vz) w ∈ W) := by
  obtain ⟨φ, h⟩ := cyclic_local y a b a' b' e hy hH X hη c σ₀ κ' ζ k μ hk hka hκ hσ hg he Tz Vz hT hV
  exact ⟨φ, lattice_of_local h⟩

end DC1.H1C