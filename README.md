# (G3) ⇒ DC₁ in Lean 4

A machine-checked proof of the main reduction of the paper *A reduction of the Dixmier conjecture
DC₁ to a hypothesis (G3) via Weyl pairs in endomorphism rings of right ideals* ([github.com/5124053z-pixel/dc1-reduction-class-c](https://github.com/5124053z-pixel/dc1-reduction-class-c),
v1.0.0; Zenodo DOI [10.5281/zenodo.25586545](https://doi.org/10.5281/zenodo.25586545)):
if the hypothesis (G3) holds, then every ℂ-algebra endomorphism of the first Weyl algebra is
bijective.

```lean
theorem DC1.dixmierOne_of_G3 (hG3 : DC1.G3) : DC1.DixmierOne
```

- `DixmierOne := ∀ φ : A →ₐ[ℂ] A, Function.Bijective φ`, with `A` the first Weyl algebra over ℂ
  (`DC1/Defs.lean`).
- `G3` is the paper's hypothesis (G3), stated for the class 𝒞 (`DC1/ClassC.lean`): there is no
  type-(F) form of a minimal element with `e ≥ 3` and `e·a/(b−a) ≠ 1`.
- (G3) itself is **not** proved here. The theorem is the implication.

## Status (2026-12-26)

- `lake build DC1` succeeds.
- `#print axioms DC1.dixmierOne_of_G3` gives `[propext, Classical.choice, Quot.sound]`.
  No `sorryAx`, no `native_decide` (`Lean.ofReduceBool`), no added axioms.
- The sources under `DC1/` contain no `sorry`. All 246 files compile.

## Build

Lean `v4.35.0-rc3`, Mathlib `c55e6e7`, and the Weyl algebra from
`itpplasma/algebraic-analysis` (rev `22b3946`, Apache-2.0, see `vendor_license/`).

```
lake exe cache get
lake build DC1
```

`lake build DC1` builds the main theorem and everything it imports. A build from scratch
compiles `algebraic-analysis` and all 246 files of `DC1/`. On a machine with little virtual
memory, a build can fail with `failed to read file '….olean'`; rerunning `lake build DC1`
continues from the files already built. Run at most one or two builds at a time
(`tools/lbuild.sh` enforces two).

## Layout

| Paper | Folder |
|---|---|
| §2–3 setup, class 𝒞, realisation, finiteness, minimal elements | `Defs.lean`, `ClassC.lean`, `Found/`, `Common/`, `Minimal/`, `Empty/`, `Poisson/` |
| §4 GGV reduction in 𝒞 | `GGV/`, `GGVB/` |
| §5 indicial theorem (class sets, prop:log, prop:star, trace) | `Indicial/`, `Sec5B/` |
| §6 Theorem A′ | `Aprime/`, `AprimeB/` |
| §7 reduction to type (F) | `Reduction/` |
| §8 x-side, W1, W2, normal form, `C:lem:halfint` | `HalfInt/`, `H1/` |
| §9–11 Theorem X, Lemma R, case (A), cyclic family, gauge and descent, `C:cor:H1` | `ThmX/`, `H1/`, `H1B/`–`H1G/`, `CoverGm/` |
| assembly | `Main.lean` |

Theorems with a trailing `'` (for example `DC1.H1C.cyclic_exit'`) are proofs of statements that
were fixed first and proved separately. `PLAN.md` and the `PLAN.md` files in the folders
record the dependency trees.

## Findings relative to the paper

No error was found that breaks the argument. The formalization had to make the following
points explicit, and found some shorter routes.

Steps the paper leaves implicit:

- **Gauge in the exits (`C:thm:onerootdesc`, cyclic family).** The lattice argument uses the
  specific gauge `h` of `C:lem:gauge` (integer residues at finite points, `h = y^k·unit` at ∞).
  An arbitrary invariant gauge does not have this property. The local lattice statements are
  therefore stated with a free gauge `φ ∈ ℂ(z)` on the `z` side; in that form they hold.
  A statement "for every admissible `φ` there is a lattice at `z = 0`" is false
  (`φ = z⁻²` gives an essential singularity).
- **"exactly as in step (e)" in `C:thm:onerootdesc`.** The polynomial is `f = z·s'q'`, and the
  pole order has to be read at `x = c`, not at `x = 0`. Finite generation needs K1 in the form
  "preserves ℂ[z] ⇒ lies in A_z" together with right noetherianity of `A`.
- **GGV Lemma 6.7 / Prop 6.9.** The argument with direction `(−1,1)` is replaced by a face-step
  lemma (`GGVB.face_step`).
- **`roots:thm:A` Step 3** uses covers of `G_m` without a reference; proved here
  (`CoverGm/`), by log-derivative eigenvalues.

Shorter routes:

- Lemma G without `K` and the trace; B-3 without geometry.
- Theorem A′ without Lemma 4 and Puiseux.
- `lem:Lfield` by the minimal polynomial.
- One-root gauge: additive Hilbert 90 suffices (no residues, exponentials or multiplicative
  Hilbert 90), because the statement only needs some rational `μ`.
- `C:lem:halfint`, `e = 2`, `β = ½`: no conversion of the positions of `U₂` is needed, only
  `U₂ ≠ 0 ⇒ π₀W ≠ 0`; `U₁ ⊆ π₀W` needs no ℂ-side C-basis.
- prop:star: eigenvectors are obtained by approximation (Lagrange), without closedness of the
  image of `U₂`.
- Descent field (`H1F/N5.lean`): Lüroth (Mathlib) plus an elementary Riemann–Hurwitz on ℙ¹.

## Notes

- A Lean check of a counterexample to DC₂ (second Weyl algebra) is in the separate repository
  [dixmier-a2-lean](https://github.com/5124053z-pixel/dixmier-a2-lean).
- Some small lemmas are proved twice in different folders (identical statements). This does not
  affect correctness.
