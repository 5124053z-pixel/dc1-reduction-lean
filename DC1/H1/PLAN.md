# H1 — plan for the interface theorem `DC1.H1` (paper Corollary `C:cor:H1`)

Paper: `next/paper_dc1/dc1_paper_C.tex` (line numbers below refer to it).
Interface (fixed, `DC1/H1/Main.lean`):

```lean
theorem H1 (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) : ∃ z : CElt, z.N < y.N
```

Status legend: **[DONE]** proved, no `sorry`; **[STMT]** Lean statement compiled, proof `sorry`;
**[PLAN]** statement only in this file; **[EXT]** owned by another agent / fixed file.

## 0. Top level (how `H1` is assembled) — `DC1/H1/Main.lean` [DONE modulo the nodes]

Paper proof of `C:cor:H1` (l. 4079–4093):
1. x-side realisation `T = κ 𝓕(P) κ⁻¹`, `V = κ 𝓕(Q) κ⁻¹` (`C:ssec:xside`, `C:lem:I12`) — node `X0`.
2. Theorem X in 𝒞 (`C:thm:X`) gives (Hη) — node `X1`.
3. Lemma G for `T` (`C:lem:G`): polynomial `G` with `a σ G' − σ' G = a σ` — node `G0` (existence) and
   `G1` (counting, [DONE]).
4. `H = 1 ⇒ b = a(e+1)` [DONE], so `deg G ∈ {1, e+1}`, every root of `σ` is a root of `G`, hence
   `1 ≤ n ≤ e+1`, `n = #roots σ` [DONE].
5. `n = 1` → `C:thm:onerootdesc` (node `D`); `2 ≤ n ≤ e` → `C:thm:A` (node `A`, contradiction);
   `n = e+1` → `C:thm:cyclic` (node `Cy`). `D`, `Cy` give `z ∈ 𝒞` with `e · N(z) = N(y)`.
6. `0 < N(y)` (`C:lem:finite`, node `F0`) and `e ≥ 2` give `N(z) < N(y)` [DONE].

Lean nodes (all in `DC1/H1/`; round 2 state):

| node | file | Lean name | status |
|---|---|---|---|
| defs at `x = ∞`, (Hη), x-side data | `Defs.lean` | `coeffInf`, `shiftPolyInf`, `HasLowestShiftInf`, `Heta`, `XSide`, `nRoots` | defs |
| arithmetic of `H = 1` | `Poly.lean` | `b_eq_of_H1` | [DONE] |
| `G1` counting from Lemma G | `Poly.lean` | `root_of_lemG`, `natDegree_of_lemG`, `nRoots_le_of_lemG`, `nRoots_bounds` | [DONE] |
| K2 core | `Leaves.lean` | `no_findim_comm` | [DONE] |
| `C:lem:twlat` Step 4 | `Leaves.lean` | `twlat_step4` | [DONE] |
| `C:cor:prime` algebraic core | `Leaves.lean` | `not_isIntegral_inv_one_sub`, `cor_prime_core` | [DONE] |
| `[T,V]=1` on the x-side | `Nodes.lean` | `XSide.comm` | [DONE] (fixed `ιR_injective`) |
| `F0` finiteness | `DC1/Common/Finite.lean` | `CElt.N_pos` | [EXT] |
| `X0` x-side realisation | `Nodes.lean` | `exists_xside` | [STMT] → to be derived from HalfInt (§8) |
| `G0` Lemma G | `Nodes.lean` | `lemG` | [DONE from `Reduction/LemmaG.lean` `lemmaG_exists`] |
| `X1` Theorem X ⇒ (Hη) | `Nodes.lean` | `thmX_Heta` | [STMT] (needs `DC1/Indicial/`) |
| rotations, gauge | `Rot.lean` | `affK`, `rotK`, `rotK_mul`, `rotK_pow`, `RotInvAt`, `gaugeR` | defs + [DONE] |
| Hilbert 90 for `ℂ(x)/ℂ(x^e)` (C:lem:gauge) | `Rot.lean` | `hilbert90_rot` | [DONE] |
| **A** case (A) | `CaseA.lean` | `caseA` | [DONE from sub-nodes] |
| A-steps: Steps 1–3 of roots:thm:A + lattice at g₀ + Step 4 (C6) | `CaseA.lean` | `caseA_steps` ← `caseA_steps_core` + `cover_Gm` | [STMT] core open |
| covers of 𝔾_m (Step 3 classical input) | `CoverGm.lean` | `CoverGm`, `cover_Gm` | [STMT], proof plan in docstring |
| A-twlat: C:lem:twlat (C7) | `CaseA.lean`, `TwTrace.lean`, `Band.lean`, `Lattice.lean` | `twlat_identity` ← `twlat_trace_poly` ← `TwData.trace_identity_poly` (`trace_scale`, `Lattice.trace_boundary`, `trace_piece`) | [DONE] |
| lattice linear algebra (K2 abstract, boundary trace) | `Lattice.lean` | `K2_le`, `K2_eq`, `trace_boundary` | [DONE] |
| `actL` as band matrices, `R_λ` | `Band.lean` | `actL_apply`, `actL_mul`, `isBand_actL`, `lser_rotK`, `scaleLS_actL` | [DONE] |
| A-prime: C:cor:prime | `CaseA.lean` | `TwLat.pow`, `twlat_root_of_unity` | [DONE from `twlat_identity`] |
| **D** one-root descent | `Descent.lean` | `onerootdesc` | [DONE from sub-nodes] |
| D1 gauge (W2, prop:rot, C:lem:gauge) | `Descent.lean` → `Gauge.lean` | `onerootdesc_gauge` | proved from `GaugeAPI` G1–G4 (handed to H1D) |
| D2 exit (lattices, element of 𝒞, index) | `Descent.lean` | `onerootdesc_exit` | [STMT] |
| **Cy** cyclic family | `Descent.lean` | `cyclic` | [DONE from sub-nodes] |
| C1 gauge (C:prop:ramzero, roots:cor:cyclic) | `Descent.lean` -> `Cyclic.lean` | `cyclic_gauge` | proved from C1-C5 below + H1B nodes |
| C2 exit (steps (a)–(f)) | `Descent.lean` | `cyclic_exit` | [STMT] |

`ℂ((ξ))` and the action of `ℂ(ξ)[∂]` on it are taken from `DC1/HalfInt/Formal.lean`
(`LS`, `actM 0`); `actL` in `CaseA.lean` is its log-free part. (`actM` rests on the HalfInt proof
obligation `mulM_relation`.)

Fourier convention: `DC1/Common/Fourier.lean` has `fourier : t ↦ ∂, ∂ ↦ -t`; the paper's x-side map
`t ↦ -∂_x, ∂_t ↦ x` (recorded in `XSide.ψ_t/ψ_d`) is `fourier.symm`.

The node statements are coarse on purpose: each is one theorem of the paper, stated only with the
objects of `Defs.lean`/`ClassC.lean`/`H1/Defs.lean`. Their proofs need the infrastructure of §3 below.

## 1. Dependency tree (down to classical facts)

Notation: `y` type (F) on the t-side, `H = 1`, `w = b − a = ea`, `b = a(e+1)`.

```
C:cor:H1
├─ F0  C:lem:finite (l. 690): [𝒟 : E]_left ≤ c0² — Bernstein filtration count, Ore conditions.   [shared, see §2]
├─ X0  x-side realisation (C:ssec:xside, l. 2651; C:lem:I12, l. 2661)
│   ├─ Fourier automorphism 𝓕 : t ↦ −∂, ∂ ↦ t of A (universal property of WeylAlg: algebraicAnalysis
│   │   `Weyl.freeWeylLift`), extended to 𝒟 (`extAut`, fixed)
│   ├─ C:lem:real (l. 519) on the x-side: κ with κ𝓕I ⊂ ℂ(x)[∂], κ𝓕I ∩ ℂ[x] ≠ 0; End(κ𝓕I) ⊂ ℂ(x)[∂]
│   │   (ℂ(t)[∂] principal right ideal domain; right Ore localisation of A at ℂ[t]∖0)
│   ├─ C:lem:ops (l. 502): N invariant under automorphisms and conjugation   [shared with Reduction]
│   ├─ invariance of v_{ρ,σ}, ℓ_{ρ,σ}, ν under Ad κ; 𝓕 swaps (ρ,σ) ↔ (σ,ρ)   [API: vD_mul, ν0D_mul]
│   ├─ K3 (C:lem:K3, l. 585): leading forms polynomial — normality of ℂ[t,ξ] + determinant trick
│   └─ 𝓕♯ : 𝒮 → 𝒮̂ (e3:lem:transport(a), l. 3800): shift-preserving iso of series skew fields
│       ⇒ lowest shift −w at y=0, deg φ̃ = a, value group eℤ at y = 0
├─ G0  Lemma G in 𝒞 (C:lem:G, l. 2149; lem:G of §7; = GGV Thm 4.1, direction (0,1))
│   └─ trace over K = ℂ(t)(u) of the formal a-th root of T; pole argument uses σ ∈ ℂ[x] (K3)
├─ G1  counting [DONE]: roots of σ ⊂ roots of G; deg G ≤ 1 ∨ a·deg G = b; n ≤ deg G
├─ X1  Theorem X in 𝒞 (C:thm:X, l. 4059) ⇒ (Hη) for φ̂
│   ├─ C:lem:transportk (l. 4031): boundary trace F̂_T(s) = F(s−1−k0), congruence (C:eq:starhat)
│   │   ├─ e3:lem:transport (a),(b),(c) (l. 3800)
│   │   ├─ C:prop:calib (l. 1559): calibration with the lattice, ι(W₀) = 0  [shared with HalfInt]
│   │   └─ prop:log Step 7 (trace formula), prop:star (l. 1080)                [shared with HalfInt]
│   ├─ lem:Lfield (l. 936) — needs F0 (right dimension) and Tr_{ℂ(θ)/L}
│   ├─ lem:C (l. 975) triangular conjugation; lem:S (l. 1000); lem:high (l. 1020)
│   ├─ lem:surj (l. 1420) index & surjectivity — snake lemma
│   ├─ lem:logU2 (l. 1460) logarithms; lem:fuchs (l. 1477) (1) counting, (2) Fuchs' theorem
│   └─ (all of §5 "at y = 0": input (C3))                                     [shared with HalfInt]
├─ W   x-side W1/W2/normal form (C:prop:W1 l. 2690, C:prop:W2 l. 2705; rot:thm:normal l. 2546)
│   ├─ rot:lem:Cchoice (l. 2474): C_x = 1 + Σ_{e∤k} x^{-k} c_k(θ_x)
│   ├─ ring 𝒲_x = ℂ[θ_x]((x⁻¹)) (rot:ssec:W0), operators m·χ̃* in it
│   ├─ W1: c_k polynomial (pole argument with (Hη))
│   └─ W2: Ω = m χ̃*, χ = ζ⁻¹χ̃, Γ̂ commutes with T, V on x^β ℂ((x⁻¹)); σ(χ) = σ χ'^a
├─ D   C:thm:onerootdesc (l. 3745)   [n = 1]
│   ├─ roots:prop:rot (l. 3037): χ(x) = ζ⁻¹ x  (uses the symbol identity of W)
│   ├─ translation of the root to 0 preserves type (F) incl. ι(W₀)=0 (l. 3706–3712)
│   ├─ C:lem:gauge (l. 3716): h = e^{q0(1/x)} R0(x), Γ̂ = h R h⁻¹
│   │   ├─ K5 residue formula (C:lem:K45(2), l. 603) at support points c ≠ 0
│   │   ├─ partial fractions in ℂ(x); exp of nonconstant poly in 1/x is not rational
│   │   └─ **Hilbert 90** for the cyclic extension ℂ(x)/ℂ(x^e)
│   ├─ descent ψ : ℂ(z)[∂_z] → ℂ(x)[∂_x], z = x^{-e}, image = R-invariants ℂ(x^e)[θ_x]
│   ├─ lattices: K1 (C:lem:K1), K2 (C:lem:K2, trace on finite-dim modules), Claim 1/2 of C:thm:cyclic(c)
│   ├─ construction of (J', B'_z) ∈ 𝒞 (step (e) of C:thm:cyclic), B'_z ≠ End(J') (pole order)
│   └─ index: [𝒟_x : 𝒦0]_left = e (Vandermonde), towers of left dimensions, Ad h, Ad z^{β'/e}
├─ A   C:thm:A (l. 3433)   [2 ≤ n ≤ e]
│   ├─ roots:lem:R (l. 2989) = G0; roots:lem:onerat (l. 3020); case distinction (roots:ssec:multi)
│   ├─ **Steps 1–3 of roots:thm:A (l. 3107–3150) — input (C6)**: the curve Σ of ℂ(x, σ^{1/a}),
│   │   ξ = G/ϖ, Kummer automorphism ι, gauge g, descent field F, Σ_F ≅ ℙ¹ with ξ_F = s^d
│   │   ├─ Kummer theory, smooth projective curves = function fields of transcendence degree 1
│   │   ├─ ramification of rational functions on curves; **Riemann–Hurwitz** (or π₁(ℂ*) = ℤ)
│   │   └─ W (normal form) for χ
│   ├─ K5 at g0, K2, twisted trace C:lem:twlat (l. 3395) — input (C7)
│   └─ C:cor:prime (l. 3423): 1/(1−λ') not an algebraic integer (λ' primitive p-th root of unity)
└─ Cy  C:thm:cyclic (l. 3475)   [n = e+1]
    ├─ C:prop:ramzero (l. 3455): roots:prop:z(1)–(4), roots:lem:zero(i), K2, C:cor:prime — (C6)
    ├─ roots:cor:cyclic (l. 3341): z = z1 + κ X^{-e}, σ = σ0 X^{a+ek}(X^e − κ')^{a−k}
    ├─ lattices at z* ∉ {0,1} (K5), at 0 (roots:lem:zero), at 1 (Claims 1, 2; lem:fuchs criterion)
    ├─ construction of (J'', B'') ∈ 𝒞, B'' ≠ End(J'')
    └─ index N(B) = e·N(B'') (as in D)
```

### Classical facts used (not in Mathlib / algebraicAnalysis unless marked)
- Hilbert 90 (multiplicative, finite Galois): **in Mathlib** (`groupCohomology`, Hilbert90.lean);
  needed: Galois structure of `ℂ(x)/ℂ(x^e)` with generator `x ↦ ζx` (Kummer) — **not in Mathlib** as such.
- Snake lemma: **in Mathlib** (`CategoryTheory.ShortComplex.SnakeInput`); its use in `lem:surj` needs
  the formal-series modules `t^β ℂ((t))` with `ε`-deformations — **infrastructure missing**.
- Fuchs' theorem (formal solutions at a regular singular point, `lem:fuchs(2)`): **not in Mathlib**.
- Riemann–Hurwitz / covers of ℙ¹ unramified over ℂ* (Step 3 of roots:thm:A): **not in Mathlib**.
- `1 − ζ_p` has norm `p` (C:cor:prime): **in Mathlib** for cyclotomic fields (`IsPrimitiveRoot.sub_one_norm_prime`).
- Normality of `ℂ[t,ξ]` (UFD ⇒ integrally closed) and the determinant trick: **in Mathlib**.
- Simplicity of `A₁`, Ore localisation: **algebraicAnalysis / fixed Defs**.
- Wronskian/Cramer (not used in the 𝒞 line: `desc:prop:exp` is not used, l. 3774).

### Infrastructure missing (needed by X0, X1, W, D, A, Cy)
1. Fourier automorphism of `A` (buildable from `Weyl.freeWeylLift`).
2. Expansion of `ℂ(x)[∂]` at `x = ∞` as a ring map (`x ↦ 1/y`, `∂_x ↦ −y²∂_y`); `H1/Defs.lean` only
   defines the coefficient-level version `coeffInf`/`shiftPolyInf`.
3. The series skew field `𝒮 = {Σ_{i≥i0} t^i c_i(θ)}`, `c_i ∈ ℂ(θ)`, embedding `𝒟 ↪ 𝒮`, valuation `ν`,
   and `𝓕♯ : 𝒮 → 𝒮̂`. (Shared with HalfInt/Reduction: the t-side `𝒮` is §5.)
4. The ring `𝒲_x = ℂ[θ_x]((x⁻¹))` and its action on `x^β ℂ((x⁻¹))`; operators `m·χ*`.
5. Spaces `t^β ℂ((t))` (`β ∈ ℂ`), closed subspaces, lattices, `U_r(β)`, `ε`-deformations.
6. Function fields of curves, ramification, Kummer extensions (Steps 1–3).
7. Pull-back `z^* : ℂ(z)[∂_z] → ℂ(x)[∂_x]` along a rational map and its image (R-invariants).
8. Left dimension in towers of skew fields (`Module.finrank` multiplicativity over division rings:
   Mathlib `Module.finrank_mul_finrank` for division rings — to check).

## 2. Shared nodes (external dependencies)
- **Reduction (`DC1/Reduction`)**: C:lem:ops (N invariant under forms), C:lem:real, C:lem:W, C:lem:norm,
  K1–K5, C:lem:G (Lemma G in 𝒞 — also our `G0`), C:lem:finite (`F0`), Theorem A′ in 𝒞 (used by
  roots:lem:zero(i), node `Cy`). If the Reduction agent proves these in a reusable form, `N_pos`,
  `lemG` and the realisation part of `exists_xside` should be re-derived from theirs.
- **HalfInt (`DC1/HalfInt`)**: §8 x-side (C:lem:I12, C:prop:W1, C:prop:W2), §5 local machinery
  (lem:Lfield … lem:fuchs, prop:log, C:prop:calib). `exists_xside` and `thmX_Heta` overlap with it.
- **Found (`DC1/Found/API.lean`)**: `vD_mul`, `ν0D_mul`, `exists_rep`, `ιR_tR`, `ιR_dR` [EXT].

## 3. Lean statements of the inner nodes (to be added when the infrastructure of §1 exists)
- `C:lem:K2` : `X Y : Kt⟦…⟧`-operators with `[X,Y] = 1`, `L₁ L₂` closed stable, finite codimension ⇒ `L₁ = L₂`.
  Core fact (provable now): no nonzero finite-dimensional `ℂ`-space carries `[X,Y] = 1`
  (`trace (XY − YX) = 0 ≠ dim`).
- `C:lem:twlat` Step 4: `λ ≠ 0, 1`, polynomial `p` with `λ^N (p N + 1/(1−λ)) = c` for all large `N` ⇒ `c = 0`.
- `C:cor:prime` core: `ζ` primitive `p`-th root of unity in `ℂ`, `p` prime ⇒ `¬ IsIntegral ℤ (1 − ζ)⁻¹`.
- `roots:lem:onerat`, `roots:prop:rot` (one-line coefficient comparisons once (Hη)/W2 exist).
- `C:lem:gauge`: `∃ q0 R0, Γ̂ = h R h⁻¹`; Hilbert 90 piece: `R ∈ ℂ(x)ˣ`, `∏_{i<e} R(ζ^i x) = 1 ⇒
  ∃ R0, R = R0 / (R0 ∘ (ζ⁻¹ ·))`.
- index node: `[𝒟 : 𝒦0]_left = e` for `𝒦0 = Frac ℂ⟨x^{-e}, x^{e+1}∂⟩`.

## 4. Places where the paper looks incomplete (to be checked; none is fatal so far)
1. **`N` finite** (l. 4092 "index N(B')/e < N(B)"): needs `N(B') ≥ 1`, i.e. `C:lem:finite`; in Lean
   `Module.finrank` is `0` for infinite dimension, so `F0` is a genuine input of `H1` (`N_pos`).
2. **Which form is the x-side.** `C:lem:I12` and Theorem X need the automorphism to be exactly the
   Fourier map (t=0 ↦ x=∞); `XSide` records `ψ tA = -dA`, `ψ dA = tA`.
3. `C:thm:onerootdesc` "exactly as in step (e)" (l. 3766): the polynomial `f ∈ End(J') ∖ B'_z` is
   `f = z s' q'` of `C:thm:cyclic`(e); the pole-order argument at `x = 0` needs `f(x^{-e})^m s_x` with
   `ord_0 s_x` fixed — fine, but not written out.
4. `C:thm:A` relies on Steps 1–3 of `roots:thm:A` (input (C6)); Step 3 uses the classification of
   connected covers of ℙ¹ unramified over ℂ* (Riemann–Hurwitz), cited implicitly ("Σ_F ≅ ℙ¹ with
   ξ_F = s^d", l. 3142). This is a classical fact but not stated as cited in §1.4 of the paper.
5. In `C:thm:X` the proof is "verbatim" `e3:thm:X` with replacements; Step 1 uses `lem:fuchs(1)` at
   `y = 0` for the operator `T − λ` whose coefficients are only rational (infinitely many shifts at
   `y = 0`, l. 3863); the paper says `lem:adm` only needs a lower bound. Not re-checked here.

## 5. Step 3 of roots:thm:A: choice of the classical input (round 2)

Step 3 needs: (*) *a finite extension `F` of `ℂ(ξ)` unramified over every point of `ℂ*` with `Σ_F`
connected is `ℂ(s)`, `ξ = c s^d`.* Options examined:
- Puiseux expansions at `0` and `∞` alone do not suffice: they control ramification at `0, ∞`, not
  the global monodromy.
- Using the specific function: `dξ/ξ = dx/G` with rational residues `1/G'(c)`, so `ξ^N ∈ ℂ(Σ)` is a
  Kummer-type element; but this does not show that the coefficients `c_i^0` lie in `ℂ(ξ^{1/d})`,
  which is the content of Step 3. Not a replacement.
- **Chosen route (algebraic, no Riemann–Roch):** state (*) as a separate classical node
  `cover_Gm` (Lean sketch: `F/RatFunc ℂ` finite, for every `c ≠ 0` every prime of the integral
  closure of `ℂ[ξ]` over `(ξ - c)` has `Ideal.ramificationIdx = 1` ⇒ `∃ d s, F = ℂ(ξ)(s) ∧ s^d = ξ`).
  Proof plan: (i) Galois closure `F'` is again unramified over `ℂ*`; (ii) Abhyankar's lemma (tame,
  `ℂ`): `F'(ξ^{1/n})/ℂ(ξ^{1/n})` is unramified everywhere; (iii) `ℙ¹` has no connected unramified
  covers, by the discriminant + Birkhoff splitting argument: the integral closure `O` of `ℂ[u]` is
  free with constant discriminant; choose a basis `ω_i` with `u^{k_i} ω_i` a basis at `∞`
  (Birkhoff factorisation `GL_m(ℂ((u⁻¹))) = GL_m(ℂ[u]) · diag(u^k) · GL_m(ℂ[[u⁻¹]])`, elementary
  over the PID `ℂ[u]`); unramified at `∞` gives `Σ k_i = 0`; the everywhere regular elements are
  algebraic over `ℂ`, so form `ℂ`, while their dimension is `Σ_{k_i ≥ 0}(k_i + 1)`; hence all
  `k_i = 0` and `m = 1`; (iv) a cyclic Kummer extension `ℂ(ξ^{1/n})^H` is `ℂ(ξ^{1/d})`.
  Needed from Mathlib: `Algebra.discr`, `IsIntegralClosure`, Dedekind ramification indices (present);
  Abhyankar's lemma and Birkhoff factorisation (absent).
Stated in `CoverGm.lean` (round 3) as `CoverGm` (ramification index 1 at every prime of the integral closure of `ℂ[ξ]` not over `(ξ)`); `caseA_steps` is derived from `caseA_steps_core` with `cover_Gm` as hypothesis. Its proof (steps 1–4) is not formalised: Abhyankar's lemma, Birkhoff factorisation and the discriminant/ramification relation are missing from Mathlib.

Step 1 of `C:lem:twlat` is done without the echelon basis: the coefficient map `G → ℂ^{Λ(G)}` is bijective (triangular matrix of elements of distinct orders) and intertwines `R_λ` with a diagonal map (`TwTrace.trace_scale`). The complement `F_N = 𝓛 ∩ {coeff_m = 0, m ≥ N}` with the truncation as projection replaces the span of the echelon vectors (valid for `N ≥ M`). In Step 3 only the image of the boundary operator lies in the window `[N-r, N)`; the paper's remark that only exponents in `[N-r, N+r)` enter is correct for the diagonal entries.

## 6. Common core of D2 and C2
Both exits descend along a function `z` that is an affine function of `(x - c)^{-e}`; the lattice at
the image of `x = ∞` comes from `Û` of Theorem X (Claims 1, 2), the others from K5 / roots:lem:zero(i);
the construction of `(J, B) ∈ 𝒞` (step (e)) and the index count (step (f), `[𝒟_x : 𝒦₀] = e`) are the
same. A shared Lean statement `descent_exit_core` should be extracted once the lattice infrastructure
(`L_c` closure of `V_x` in `ℂ((x - c))`, pull-back `z^*`) exists.

## 7. Round 4: what `caseA_steps_core` and the four descent nodes need

All five nodes rest on the **normal form at `x = ∞`** (`C:prop:W1`, `C:prop:W2`, Theorem
`rot:thm:normal`): `m ∈ 1 + x⁻¹ℂ[[x⁻¹]]`, `χ = ζ⁻¹ x + O(1)` with `T Γ̂ = Γ̂ T`, `V Γ̂ = Γ̂ V`
(`Γ̂ u = m · u∘χ`) and `σ(χ) = σ χ'^a`. Checked: no other folder has it (`HalfInt/LowInf.lean` has the
expansion `Ψ : ℂ(x) → ℂ((y))`, `Dinf`, lowest shift at `∞`; `Indicial/Model.lean` is the formal-solution
engine on `HahnModule`; neither has `𝒲_x = ℂ[θ_x]((x⁻¹))`, `C_x`, `Ω` or the substitution operator).
Sub-nodes, bottom-up:

| node | content | status |
|---|---|---|
| `SX` | `𝒮_x = ℂ(θ)((x⁻¹))` as a `Ring` (`Skew.lean`); `ιS : Rt →+* 𝒮_x`, rotation `rotS ζ`, substitution element `subst m h = m χ̃*` (`SkewEmb.lean`); inverse of `1 + (shifts ≥ 1)` (`SkewInv.lean`) | **[DONE]** (sorry-free) |
| `SXdiv` | `SX` is a `DivisionRing`; `ιS` injective; `ιD : 𝒟 →+* SX` with `ιD ∘ ιR = ιS` (`SkewInv.lean`, `SkewEmb.lean`) | **[DONE]** |
| `lemC` | `lem:C` in `SX`: `ϑ(1+D) = (1+D)θ` solved shift by shift; all shifts of `C⁻¹E'C` in `eℤ` via `ad θ` (`LemC.lean`) | **[DONE]** |
| `cchoice` | `rot:lem:Cchoice`: `C_I = C·D_e` (`Cchoice.lean`); `Cx_of_inputs` combines both | **[DONE]** |
| `bridge` | `ord (ιD x) = extendD lowShiftInf x`, `cf (ιS L) k = shiftPolyInf L k` (`Bridge.lean`) | **[DONE]** |
| `Lfield` | `lem:Lfield` in `SX` (`Lfield.lean`): `periodic_const`, residue field `resL`, `theta_algebraic`, `theta_mem_of_shift` (minimal-polynomial form of the trace argument), `exists_vartheta` | **[DONE]** |
| `Cx_exists` | `DC1.H1Skew.Cx_exists` (`XCx.lean`): from `CElt.finiteDimensional`, value group at `y=0` (`Ehat_dvd`, via `HalfInt.extendD_fourierX`/`ext_conj`), `ord_T`, `Lfield`, `lemC`, `cchoice` | **[DONE]** |
| `W1_induction` | `DC1.H1Skew.W1_x` (`W1.lean`): `C_x ∈ 𝒲_x` (`IsPolyS`), via `W1_main` (induction, shift `k-w` of `MU = UN`) and `W1_step` (→ `W1_core`) | **[DONE]** |
| `subst_calculus` | (S0)–(S3) in `SubstAPI.lean`; proved in `DC1/H1D` (primed names, consumed by `NFcomm`, `NFsymbol`) | DONE (H1D) |
| `W2_step` | `W2.lean`: `W2_step_S`, `W2_hstep` | DONE |
| `limit`, `symbol` | `NFsteps.lean` (`subst_stable'`, `subst_perturb`, `subst_limit`), `NFcomm.lean` (`normal_form_comm`), `NFsymbol.lean` (`top_identity`, `compHom`, `compLS_yinv`) | DONE |
| `W1_core` | `φ̂(θ-k)c(θ) - c(θ+w)φ̂(θ) ∈ ℂ[θ]`, (Hη), `e ∤ k`, `e ∣ w` ⇒ `c ∈ ℂ[θ]` | **[DONE]** `Wcore.lean` (with `c = p/q` coprime) |
| `W2_degree` | top coefficient `-(ka + w deg n) lc φ̂ lc n` ⇒ `deg n ≤ 1` | **[DONE]** `Wcore.lean` |
| `normal_form_symbol` | **exported for H1B**: `DC1.H1NF.normal_form_symbol` (`NormalForm.lean`). Statement fixed. Axioms: standard only. | DONE |
| `normal_form` | commutation part, derived from `normal_form_symbol` | proved from it |
| `rot_symbol` | `roots:prop:rot`, symbol part: `(1+ψ-yψ_y)^a = (1+ψ)^b ⇒ ψ = 0` | **[DONE]** `Symbol.lean` |
| `gauge_rational` | replaced: `GaugeAPI.lean` G2 `mu_rational`, G4 `trace_mu_zero` (handed to H1D) + additive Hilbert 90 `Gauge.lean` `exists_mu` (proved); no residue/exp argument needed for `GaugeInv` | split |
| case (A) Steps 1–3 | curve `Σ` of `ℂ(x, ϖ)`, `ξ = G/ϖ`, branch values (Step 1), gauge `g` and `χ`-invariance (Step 2), field `F`, `cover_Gm`, `d = 1` (Step 3), regularity at `g₀`, lattice at `g₀` (K5, K2) | not stated; function-field/curve infrastructure missing |
| `onerootdesc_exit`, `cyclic_exit` | descent along `z`, lattices at finite `z_*`, index `N/e` | not stated |

### Handed to H1D (statements in `DC1/H1/SubstAPI.lean`, `sorry`; H1D proves primed copies)
- `cf_sumS_eq`, `mul_sumS`, `sumS_mul`, `sumS_add`, `subst_eq_sumS` (summation of shift-convergent families; `sumS` itself is defined)
- `dX_pow_mul_ofLS` (S0, Leibniz)
- `order_Dinf_iter_ge`, `subst_mul_ofLS` (S1, Taylor; `compLS` is defined)
- `subst_mul_dX` (S2)
- `subst_conj_ordLe` (S3, `OrdLe` is defined)
Proved there by me: `dX_mul_ofLS` (order-one relation for all `f ∈ ℂ((y))`).

### Handed to H1D, round 8 (statements in `DC1/H1/GaugeAPI.lean`, `sorry`)
- G1 `symbol_one_root`: `σ = σ₀(x-c)^b` and `σ(χ) = σχ'^a` ⇒ `h = (ζ-1)c` (prop `roots:prop:rot`)
- G2 `mu_rational`: `χ̃` a translation ⇒ `m'/m ∈ Ψ(ℂ(x))` (∂^{a-1} coefficients)
- G3 `rotInv_of_comm`: `μ - ζ⁻¹ ρ(μ) = m'/m` ⇒ `RotInvAt ζ c (gaugeR μ L)` (hint: `σ_ρ ∘ G_μ = G_{ζ⁻¹ρ(μ)} ∘ σ_ρ`, so it reduces to `G_{m'/m} L = σ_ρ L`, i.e. `m⁻¹ L m = S L S⁻¹` in `𝒮_x`)
- G4 `trace_mu_zero`: `Σ_{i<e} ζ^{-i} ρ^i(m'/m) = 0` (`𝒩(m) = Π γ^i(Π)` commutes with `T`)

### `cyclic_gauge` dependency tree (`Cyclic.lean`, namespace `DC1.H1Cyc`)
`cyclic_gauge'` (assembly, proved) uses:
- C0 `descent_root` — **proved**. Steps 1–3 without `d = 1`, reusing H1B's N1, N3c, N3d, N4, N5 (`descent_field` with `H1Cover.cover_Gm`), N7, N8. Result: `s^d = z` and the D_z-coefficients of T⁰, V⁰ lie in `ℂ(s)`.
- C1 `pull_of_root` — sorry, stands alone (Pull calculus): D_z-expansion with coefficients in ℂ(s), `s^d = z` ⇒ `zPull s`.
- C2 `root_infty` — sorry, stands alone (LS algebra): `IsU0`, and `ord_∞(s - s(∞)) = e` passes from `z = s^d` to `s`.
- C3 `zero_lattice` — DONE (2026-12-26): `DC1/H1/RamZero.lean`, `H1RZ.zero_lattice'` (axioms: propext, Classical.choice, Quot.sound). Route: `Mc_lt` (ord_c z = ℓ·g − m > 0 with g ≤ 1 by `G_simple_root` ⇒ M_c = kk·m < a); A′ at c (`aprime_C'` on the translated form) ⇒ `t_{a-1}` ∈ ball(M_c − 1) ⇒ ω has a simple pole, residue δ; gauge T'' = gaugeR (β/x) T' with β = −δ/ν so ω_t = ω + β s'/s is regular at c; K1 lattice at c, `exists_exp` gauge E, η = u·W^{1/ν}, `lattice_pullback`, `rotR_zPull_pow`, `lattice_rot_stable`. Wired into `Cyclic.zero_lattice`.
- `twlat_root_of_unity` (C:cor:prime) — proved: it turns C3 into "zeros of s are simple".
- C4 `cyclic_shape` — sorry, stands alone (polynomial counting).
- C5 `rotInv_of_pull` — sorry, stands alone (Pull + affK).
- `exists_multiple_root` — proved.


## Assembly (2026-12-26)

`DC1/H1/Main.lean` (proof body only) now calls the proved versions directly:
`H1Skew.onerootdesc_gauge'` + `H1C.onerootdesc_exit'`, `H1Cyc.cyclic_gauge''` (`CyclicUse.lean`,
H1G primes + C3 `RamZero`) + `H1C.cyclic_exit'`, and `H1B.caseA_steps_core'`. The stubs in
`Descent.lean` / `CaseA.lean` / `Cyclic.lean` stay (they cannot import the proofs: H1G → H1C.Rotc →
ExtD → `DC1.H1.Descent` is a cycle) but are no longer used by `DC1.H1`.
`Gauge.lean` uses the H1D primes G1–G4; `Cyclic.lean` C0 uses the H1F primes N5, N7, N8.
