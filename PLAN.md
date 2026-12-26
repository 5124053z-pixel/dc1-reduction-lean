# DC1 formalization plan: (G3) ⇒ C = ∅ ⇒ DC₁

Source: `next/paper_dc1/dc1_paper_C.tex` (the class-C main line, §§2–8 and §Conclusion).
Toolchain: Lean v4.35.0-rc3, Mathlib c55e6e7 (pinned through `algebraicAnalysis` 22b3946,
Apache-2.0, see `vendor_license/`).

Status legend: [DONE] no `sorry`, standard axioms only; [STMT] statement compiled, proof `sorry`;
[TODO] not started.

## Layer 0: statements
- `DC1/Statement.lean`: `DC1 : Prop` (every ℂ-algebra endomorphism of `WeylAlg ℂ 1` is bijective).
- `DC1/ClassC.lean`: A = ℂ[t][∂], 𝒟 = Frac A, fractional right ideals, End(I), class 𝒞, N(B),
  v_{ρ,σ}, minimal elements.
- `DC1/TypeF.lean`: ℂ(t)[∂] ⊂ 𝒟, realisation, shifts and lowest shift at 0, indicial polynomial,
  value group of E at 0, subrectangular corners, the space W and ι(W₀), type (F), H.
- `DC1/G3.lean`: `G3 : Prop`.
- `DC1/Main.lean`: `theorem dc1_of_G3 : G3 → DC1`.

## Layer 1: main line (one file per paper section, statements first)
| Paper | Lean file | Content |
|---|---|---|
| §3 | `DC1/C/Ops.lean`, `Real.lean`, `W.lean`, `K.lean`, `Finite.lean` | Lemmas ops, real, W, K1–K5, degen, finite, norm |
| §4 | `DC1/C/GGV.lean` | Theorem GGV in 𝒞 (GGV paper: to be formalized or isolated) |
| §5 | `DC1/C/Indicial.lean` | INDICIAL with lattices, e = 1 case (C:thm:e1) |
| §6 | `DC1/C/Aprime.lean` | Theorem A′ in 𝒞 |
| §7 | `DC1/C/Reduction.lean` | C:lem:G, C:thm:reduction |
| §8 | `DC1/C/XSide.lean` | W1, W2, normal form; C:lem:halfint (e = 2 ⇒ H = 1) |
| §9 | `DC1/C/E3.lean` | Theorem X in 𝒞, C:cor:H1 |
| §10 | `DC1/C/Roots.lean` | Lemma R, twisted trace, C:thm:A, cyclic family |
| §11 | `DC1/C/Descent.lean` | gauge and descent, C:thm:onerootdesc |

## Cited, to be formalized or kept as explicit hypotheses
- GGV reduction (Theorem GGV).
- Fuchs' theorem (formal solutions at a regular singular point), Lemma fuchs(2).
- Deligne's comparison theorem: only in Lemma 6 / Prop 7, which are also special cases of
  GGV Thm 4.1 (Joseph's algebraic trace argument); to be replaced by the algebraic proof.

## Reading of the statement (coordinator's notes)
- "Type-(F) form" of a minimal x (in (G3) and Theorem C:thm:reduction): any y ∈ 𝒞 with
  I_y = κψ(I_x), P_y = κψ(P_x)κ⁻¹, Q_y = κψ(Q_x)κ⁻¹ for an automorphism ψ of A and κ ∈ 𝒟ˣ
  (`CElt.IsFormOf`). The paper's sequence (GGV automorphism, realisation, translation,
  normalisation) is of this form, since such pairs (ψ, κ) are closed under composition. So the Lean
  (G3) quantifies over at least the forms the paper uses; it may be read as a stronger hypothesis.
- H = e·a/w with w = b − a, as a rational number.

## Current layout (2026-12-26)
- Fixed: `DC1/Der.lean`, `DC1/Defs.lean`, `DC1/ClassC.lean`, `DC1/Found/API.lean`, `DC1/Main.lean`.
- Interface theorems: `DC1/{Minimal,Reduction,HalfInt,H1,Empty}/Main.lean`.
- `DC1/Main.lean`: `dixmierOne_of_G3` is assembled from the five interface theorems (compiles).

## Integration log (coordinator)
- 2026-12-26: foundation proofs moved in. `Defs.lean` has no sorry (helpers in namespace
  `DC1.DefsAux`); `ιR_injective` moved to `DC1/Found/API.lean`; `tR`, `dR` moved to
  `DC1/Found/Gen.lean`; API theorems are the primed theorems of `DC1/Found/{Basic,VR,Low,Final}.lean`.
  `#print axioms` of ιR_injective, vD_mul, ν0D_mul, exists_rep: propext, Classical.choice, Quot.sound.

- 2026-12-26 evening: **closed.** `lake build DC1.Main` succeeds and
  `#print axioms DC1.dixmierOne_of_G3` gives `[propext, Classical.choice, Quot.sound]`.
  Final wiring in `DC1/H1/Main.lean` (proof body only): one root via
  `H1Skew.onerootdesc_gauge'` + `H1C.onerootdesc_exit'`; cyclic via `H1Cyc.cyclic_gauge''`
  (`DC1/H1/CyclicUse.lean`) + `H1C.cyclic_exit'`; case (A) via `H1B.caseA_steps_core'`.
  The stubs could not be replaced in place because of import cycles
  (H1G/H1C/H1B import `DC1.H1.Descent`).
- 2026-12-26 evening: cleanup. Deleted the 42 declarations that are unused by the main theorem
  and depend on `sorry` (36 interface stubs superseded by primed proofs, and 6 old assemblies
  that used them), found by a Lean script (constants not reachable from
  `DC1.dixmierOne_of_G3` whose value uses `sorry`, closed under use). Deleted the orphan stub file
  `DC1/Reduction/GGV.lean`. Result: no `sorry` under `DC1/`; all 246 files compile.

The main theorem has the single hypothesis `G3`; no cited input is assumed, and there is no
`axiom` declaration.
