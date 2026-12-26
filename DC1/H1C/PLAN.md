# H1C — the exit nodes `onerootdesc_exit`, `cyclic_exit` (DC1/H1/Descent.lean)

**Status (round 1):** `onerootdesc_exit'`, `cyclic_exit'` (`Main.lean`) proved with types identical
to `DC1.onerootdesc_exit`, `DC1.cyclic_exit` (checked with `example : type_of% … := …`), modulo the
two local nodes `onerootdesc_lattice`, `cyclic_lattice` (`Nodes.lean`, `sorry`). Everything else
(`descend`, `exit_core` and all below) is sorry-free; `#print axioms DC1.H1C.exit_core` and
`… descend`: `propext, Classical.choice, Quot.sound`.

Targets (identical types, primed): `DC1.H1C.onerootdesc_exit'`, `DC1.H1C.cyclic_exit'`.
Paper: `next/paper_dc1/dc1_paper_C.tex`, Theorem `C:thm:onerootdesc` (l. 3745–3780) and
Theorem `C:thm:cyclic` (l. 3475–3545), steps (a)–(f).

## Architecture

Both exits share one *global, algebraic* part (the descended element of `𝒞` and its index) and
differ only in the *local* part (lattices at the points of the `z`-line). The pull-back is along
`z = (x - c)^{-e}` in both cases (for `C:thm:cyclic` the paper's `z = 1 + κ x^{-e}` differs by an
affine change of `z`, which is an automorphism of `ℂ(z)[∂_z]` and is absorbed in the local node).

```
onerootdesc_exit' / cyclic_exit'
├─ descend       (Descend.lean)  RotInvAt ζ c (gaugeR μ T) ⇒ gaugeR μ T = zPull z T_z      [proved]
│   ├─ rotation about c on ℂ(x)[∂], on 𝒟; fixes zPull z
│   └─ 𝒟 = ⊕_{i<e} K₀ (x-c)^i  (Index.lean), fixed field of the rotation = K₀
├─ exit_core     (Exit.lean)     from T_z, V_z, a z-side gauge φ and a rational space W'':   [proved]
│   ├─ mkCElt    (Build.lean)    J'' = {L : L ℂ[z] ⊂ W''} ∈ 𝒞 with B'' = ℂ⟨T'',V''⟩          [proved]
│   │   └─ K1 (polynomial part): L ℂ[z] ⊂ ℂ[z] ⇒ L ∈ A_z                                    [proved]
│   ├─ f = z s' q' ∉ B'': pole order at x = c (Core.lean)                                   [proved]
│   └─ index     e · N(B'') = N(B):  extD (ExtD.lean), Index.lean ([𝒟 : K₀] = e, Vandermonde),
│                tower law for left dimensions (Tower.lean)                                  [proved]
└─ lattice nodes (Nodes.lean)    onerootdesc_lattice, cyclic_lattice                [from glue + local]
    ├─ glue (Local.lean): stable lattices at every z_* (equal to ℂ[[u]] off a finite set)
    │   ⇒ W'' with s'ℂ[z] ⊂ W'' ⊂ q'⁻¹ℂ[z]; poly_of_regular, transK_act                    [proved]
    └─ onerootdesc_local, cyclic_local  ⇐ localLattices_of_renorm (LocalZ.lean)            [proved]
        (Wsp_sandwich; lattice_at = K1 at x_* (ℂ[[u]] off supp); gauge_lattice (h = u^k E);
         eta_zK + zlattice (pull-back along unramified z, H1B lattice_pullback); zPull_gaugeR)
        └─ onerootdesc_renorm, cyclic_renorm                                                 [sorry]
            ∃ φ, Z ∋ 0: FinitePartOK c e (μ + z'·φ(z)) Z  ∧  lattices at r ∈ Z.
            to do: (i) invariance of (μ + r/(aσ))dx ⇒ = z'·φ₁(z) (coefficient a-1 of gaugeR, rotC);
                   (ii) K5 (DC1.H1B.K5_res) at x_* ≠ c, σ(x_*) ≠ 0 ⇒ -r/(aσ) has integer residues;
                   (iii) Z = {0}: x = ∞, Û, Claims 1, 2, H1NF.normal_form, z^{β'/e} (φ += β'/(e z));
                   (iv) cyclic: Z = {0, 1/κ'}; roots:lem:zero(i) at the Fuchsian roots.
```

## What the paper leaves implicit (to be reported)

1. **The gauge in `GaugeInv` is arbitrary.** The exit statement only knows *some* `μ ∈ ℂ(x)` with
   `gaugeR μ T`, `gaugeR μ V` rotation invariant. The paper's lattice arguments use the specific
   `h = e^{q₀(1/x)} R₀` of Lemma `C:lem:gauge` (resp. `g` of `roots:prop:z`(4)): poles of `h'/h`
   at finite `x_* ≠ c` simple with integer residue, `h = y^k · unit` at `x = ∞`. Two invariant
   gauges differ by an invariant 1-form `ν dx = φ(z) dz`, `φ ∈ ℂ(z)` (since `gaugeR δ` fixes an
   operator of order `≥ 1` only for `δ = 0`); so the lattice node is stated with a free `z`-side
   gauge `φ`. Its proof must either re-derive the paper's gauge or renormalise `μ`.
2. `C:thm:onerootdesc` "exactly as in step (e)": the polynomial is `f = z s' q'`; `f ∈ End(J'')`
   because `f W'' ⊂ s' ℂ[z] ⊂ W''`; `f ∉ B''` by the pole order at `x = c` (not at `x = 0` unless
   `c = 0`). Written out in `Core.lean`.
3. Step (e) needs Lemma `C:lem:K1` in the form "an operator preserving `ℂ[z]` lies in `A_z`" for the
   finite generation of `J''` (`q' J'' ⊂ A_z`) and right noetherianity of `A`; written out in
   `Build.lean`.
4. Step (f) "left dimensions multiplicative in towers": the tower `E'' ⊂ K₀ ⊂ 𝒟_x` with
   `Φ : 𝒟_z → K₀` an isomorphism carrying `E''` to `Ad(g)⁻¹E`; written out in `Tower.lean`.
