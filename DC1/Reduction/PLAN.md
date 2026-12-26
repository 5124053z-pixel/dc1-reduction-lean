# `DC1/Reduction`: plan for `reduction` (paper Theorem `C:thm:reduction`)

Paper: `next/paper_dc1/dc1_paper_C.tex`. GGV: `next/sources/ggv/a/p.txt` (arXiv 1111.6100v3).
Status legend: **[DONE]** proved without `sorry` in this folder; **[STMT]** Lean statement compiled,
proof `sorry`; **[USED]** a statement of `Defs.lean`/`ClassC.lean`/`Found/API.lean` used as given.

## 0. How the Lean assembly runs (file `Assembly.lean`, used by `Main.lean`)

Starting from a minimal `x`:

1. `ggv_C` (GGV in 𝒞): an automorphism `ψ` of `A` with `extAut ψ x.P`, `extAut ψ x.Q`
   intrinsically subrectangular (`SubrectD`), corners `(a,b)`, `(a',b')`, `0<a<b`, `0<a'`,
   `a b' = a' b`. Put `x₁ = x.form ψ 1`.
2. `exists_realised` (`C:lem:real`): `κ` with `x₂ = x₁.form id κ` realised; then `P₂,Q₂ ∈ ℂ(t)[∂]`
   (`Realised.P_mem`), `Subrect P₂ a b`, `Subrect Q₂ a' b'` (`subrect_iff_subrectD`, `SubrectD.conj`).
3. K3 (`C:lem:K3`): `lead P₂ = p ∈ ℂ[t]`, `deg p = a`. Lemma G (`C:lem:G`) gives `G ∈ ℂ[t]` with
   `b p G' − p' G = b p`; `single_root` (polynomial algebra) gives `p = c (t − r)^a`.
4. Translation `t ↦ t + r` (`translate r` of `DC1/Common/Fourier.lean`): `x₃ = x₂.form (translate r) 1`,
   realised, `lead P₃ = c t^a`.
5. Normalisation (`C:lem:W(1)` + `C:lem:norm`): `x₄ = x₃.form id (t^k)` with `ι(W₀) = 0`;
   `lead`, order, subrectangularity unchanged.
6. At `x₄`, point `t = 0`: `ord₀ lead P₄ = a < b`, so Theorem A′ in 𝒞 (`aprime_C`) gives
   `RegSingFull P₄ w`, `a = b − w`. For `Q₄`: `propor` gives `(lead P₄)^{b'} = λ (lead Q₄)^b`, so
   `ord₀ lead Q₄ = a' < b'`, and `aprime_C` for `x₄.swap` (generators `(Q,−P)`) gives `RegSingFull Q₄ w'`.
7. Value group `= eℤ` (cyclic subgroup of `ℤ`), `−w = ν₀(P)` in it, so `e ≠ 0`; `e = 1` contradicts
   `e1_C` (`ord P₄ ≤ w = b − a < b`). So `e ≥ 2`.
8. `x₄` is a form of `x` (`IsFormOf.trans`) and `N(x₄) = N(x)` (`form_N`).

## 1. Dependency tree (down to classical facts)

Each node: paper reference — Lean name (file) — status — what it needs.

### R0. Forms, transport (Lemma `C:lem:ops`) — `Forms.lean` — [DONE]
- `extAut_refl`, `extAut_trans`, `extAut_ιA`, `extAut_bijective` — [DONE target]; `OreLocalization.universalHom_unique`.
- `CElt.form x ψ κ : CElt` (the element `(κψ(I), κψ(P)κ⁻¹, κψ(Q)κ⁻¹)`), `form_isFormOf`,
  `IsFormOf.trans`, `form_N` (`N` unchanged: `Ad κ ∘ ψ̃` carries `E_x` onto `E_y`;
  `rank_eq_of_equiv_equiv`). `CElt.swap` (generators `(Q,−P)`, same `B`, `E`, value group).
- Needs only Mathlib; no new infrastructure.

### R1. GGV in 𝒞 (`C:thm:GGV`, paper l. 793–915) — `ggv_C` (`GGV.lean`) — [STMT; owned by `DC1/GGV/`]
```
theorem ggv_C (x : CElt) (hx : x.IsMinimal) : ∃ (ψ : A ≃ₐ[ℂ] A) (a b a' b' : ℕ),
  SubrectD (extAut ψ x.P) a b ∧ SubrectD (extAut ψ x.Q) a' b' ∧ 0 < a ∧ a < b ∧ 0 < a' ∧ a*b' = a'*b
```
Sub-nodes (all [STMT] or not started):
- **Leading forms** `ℓ_{ρ,σ} : 𝒟 → ℂ(t,ξ)` (expansion at `t = ∞`), multiplicativity
  (`C:lem:ops`, l. 488–500). *Infrastructure*: Laurent expansion of `ℂ(t)` at `∞` as `HahnSeries`
  in `t⁻¹`, symbol of `ℂ(t)[∂]` as finitely supported in `ξ`, weight filtration; not in Mathlib.
  `vR_mul` (API) is the valuation part.
- **B-1** (l. 836): `ℓ([L,R])` at weight `v(L)+v(R)−ρ−σ` is the Poisson bracket — needs leading forms and the
  monomial product formula `t^i∂^j·t^k∂^l = Σ_r C(j,r)[k]_r t^{i+k−r}∂^{j+l−r}`.
- **B-0** (l. 847): homogeneous `g` of weight 0 Poisson-commuting with `f` of positive weight is constant —
  needs Jacobian criterion for algebraic dependence in `ℂ(t,ξ)` (char 0) and the weighted torus action
  on minimal polynomials. *Infrastructure*: Jacobian criterion (not in Mathlib in usable form).
- **B-2** (Joseph Cor. 3.5): needs B-0, B-1, K3, `B ≅ A₁` (local nilpotence of `ad P`), dimension count.
- **B-3** (Joseph Lemma 2.2, polynomial form): needs B-0, unique factorisation in `ℂ[t,ξ]`, and geometry
  of weighted-homogeneous plane curves (orbit, reducedness, singular points).
- **GGV Thm 4.1** (`F` with `[P,F]_{ρ,σ} = ℓ(P)`, statements (1)–(3)): B-2, B-3, GGV Prop. 2.4.
- **GGV Prop 4.3 / Cor 4.4(1)** (equation PE, multiplicities): polynomial algebra.
- **GGV §1–3**: directions, `Dir(P)`, `st`, `en`, Prop. 1.9, 3.7, 3.9, Remark 3.8 — Newton polygon at `∞`
  of an element of `ℂ(t)[∂]` (support in `ℤ×ℕ`, `i` unbounded below). *Infrastructure*: Newton polygon.
- **Degenerate case** `C:lem:degen` (`v_{0,1}, v_{1,0} ≥ 1`): K3, realisation, `C:lem:W`, Fourier.
- **Lemma 6.2, Prop 6.3, Lemmas 6.4, 6.5, 6.7, 6.8, Prop 6.9, Cor 6.11 (first half)**; minimality enters in
  6.3 and the one-factor case of 6.9.
- **B-4** (l. 907): order-1 pair impossible — coefficient of `∂` of `[c∂+r, c'∂+r']`, constants of `d/dt`,
  degenerate case.
- **Fourier** `t ↦ ∂, ∂ ↦ −t` and linear automorphisms of `A` — `fourier` (`Auts.lean`), via
  `AlgebraicAnalysis.Weyl.Universal.freeWeylLift`; elementary.

### R2. Realisation (`C:lem:real`, l. 519) — `exists_realised` (`Realise.lean`) — [DONE]
Proof: common left denominator (`Common/Denom`), minimal-order monic generator of `(dI)ℂ(t)[∂]` (right
division, `right_division_exists`), right polynomial denominators in `ℂ(t)[∂]` (`exists_right_poly`:
`r · q^{ord r+1} ∈ A` when the coefficients of `r` lie in `q⁻¹ℂ[t]`). `endI_mem_range` (`Basic.lean`) — [DONE].

### R3. K3 (`C:lem:K3`, l. 585) — `K3_lead` (`K3.lean`) — [DONE] for realised `x`, `(ρ,σ) = (0,1)`
Proof: coefficients of all elements of `I` lie in one `q⁻¹ℂ[t]`; the `ℂ[t]`-span of the leading
coefficients of `I` is f.g., nonzero and stable under `· lead L`; determinant trick
(`isIntegral_of_smul_mem_submodule`); `ℂ[t]` integrally closed. The general `(ρ,σ)` version is not stated.

### R4. Lemma G in 𝒞 (`C:lem:G`, l. 2149; `lem:G`, l. 1939) — `lemmaG_exists` (`LemmaG.lean`) — [DONE]
`∃ G ∈ ℂ[t], n A G' − A' G = n A` for `[T,V]=1`, `ord T = n ≥ 1`, `A = lead T ∈ ℂ[t]`.
No explicit `Ψ = ℂ(t)((∂⁻¹))`: everything is done inside the division ring `𝒟` (associativity free),
with a graded symbol calculus, since every step only needs finitely many orders.
- `Symbol.lean`: `ordD`, `leadD : 𝒟 →*₀ ℂ(t)` (multiplicative principal symbol), `Le d x`
  (`x = 0 ∨ ord x ≤ d`), `cf d x` (coefficient of `ξ^d`), `Le_add/neg/sub/mul`, `Le_ιR`,
  `commR` and `comm_symbol` (symbol of `[T, Z]`, `Z ∈ 𝒟`: `n a v' − j a' v` at order `n+j−1`).
- `Root.lean`: `Le_pow`, `Le_pow_add`, `mono c k = c ∂^k`, `exists_root` (approximate `n`-th root to any
  order with prescribed symbol), `comm_pow_symbol`, `ncR_const_comm`.
- `LemmaGCore.lean`: `InvG T Z` (`[T,Z] − 1` of negative order), `pow_rel` (`vⁿ = c aʲ`), `InvG.step`
  (subtract an approximate root of `c Tʲ`), `exists_final`, `lemmaG_rat` (`G ∈ ℂ(t)`).
- `LemmaG.lean`: `rat_sol_poly` (pole argument, multiplicities at a root of the denominator), `lemmaG_exists`.
The paper's field `K = ℂ(t)(u)` and the trace are not needed.
- `single_root` (l. 1967–1977, 2176–2178) — [DONE].
- `propor` (`lem:propor`, l. 771) — [DONE] (`coeff_commutator_top`, `dKt_eq_zero` in `Ore.lean`).

### R5. Translation and normalisation — `Translate.lean`, `Normalise.lean`
- `transA r` (automorphism `t ↦ t + r` of `A`), `transK r`, `transR r` (`ℂ(t)[∂]`), compatibility
  `extAut (transA r) ∘ ιR = ιR ∘ transR r`, `coeffs (transR r L) = (coeffs L).map (transK r)`,
  `Subrect`/`Realised` preserved — elementary, [STMT → DONE target].
- conjugation by `h ∈ ℂ(t)ˣ`: `lead`, `ordR`, `Realised` preserved — elementary.
- `exists_indexZero` (`C:lem:W(1)` + `C:lem:norm`, `Index.lean`) — [DONE] (uses `Aprime.Wsp_bdd`,
  `Aprime.Wsp_large` of `DC1/Aprime/K4.lean`).
- Translation, conjugation by `h ∈ ℂ(t)ˣ` (`Translate.lean`, `Normalise.lean`) — [DONE].

### R6. Theorem A′ in 𝒞 at `t = 0` (§6, l. 1593–1916) — `aprime_C` (`Aprime.lean`) — [STMT; owned by `DC1/Aprime/`]
```
theorem aprime_C (y : CElt) (hy : y.Realised) (Pt : Rt) (hP : ιR Pt = y.P)
  (hlt : ord0 (lead Pt) < ordR Pt) : ∃ w : ℤ, 1 ≤ w ∧ RegSingFull Pt w ∧ ord0 (lead Pt) = ordR Pt - w
```
(contrapositive of cases (1), (2) plus case (3)). Sub-nodes:
- Lemma 1′ (Newton polygon at `0`): *infrastructure* Newton polygon of `ℂ((t))[∂]`.
- `d ≥ w` (K4 = `C:lem:K45`(1)) on the lattice `W₀` (needs `C:lem:W`, `C:lem:K1`, lattices in `ℂ((t))`).
- Lemma 4 (functional calculus `P^s`), Lemma 5 (`[P,P^s]=0`, `[Q,P^{s+1}] = −(s+1)P^s`): *infrastructure*
  Puiseux symbol calculus `𝓜_s` (series in `τ = t^{1/q}` with coefficients in `F₀^s ℂ[η, F₀⁻¹]`).
- Lemma 3, Prop 3.1, Lemma 6, Prop 7. **Algebraic route (no Deligne, no cycles):** Lemma 3's proof
  shows that the `[t⁻¹]`-coefficient of `x∘m − m∘x` is, as a twisted form in `η`, of the shape
  `∇(·)` with `∇ = ∂_η + s F₀'/F₀` (parts (i), (ii) are identities, `∮` is never needed). Hence
  `F₀^{s*} dη` is `∇`-exact in `ℂ[η, Π(η−αᵢ)⁻¹]`, which is directly equation (`eq:g`); the rest of
  Lemma 6 (no poles, `g(αᵢ)=0`, `deg g = δ ≥ N ≥ 2`) is elementary. Only the direction
  "exact ⇒ polynomial `g`" is used. This replaces the comparison theorem and the duality.
- Convexity of the Newton polygon (case (2)).

### R7. The case `e = 1` in 𝒞 (`C:thm:e1`, l. 1574; §5) — `e1_C` (`Indicial.lean`) — [DONE from
`DC1.Indicial.e1`, owned by `DC1/Indicial/`]
```
theorem e1_C (y : CElt) (hy : y.Realised) (Pt : Rt) (hP : ιR Pt = y.P) (w : ℤ) (hw : 1 ≤ w)
  (hreg : RegSingFull Pt w) (he : y.valueGroup = ⊤) : (ordR Pt : ℤ) ≤ w
```
(only `d ≤ w` is used, as the paper notes, l. 1591). Sub-nodes (all need *new infrastructure*):
- skew field `𝒮` of shift series `Σ tⁱcᵢ(θ)`, `𝒟 ↪ 𝒮`, `ν₀` (API gives `ν0D_mul`);
- `C:lem:finite` (right dimension of `𝒟` over `E`), Lemma `Lfield`, triangular conjugation `C` (Lemma C);
- spaces `T_β = t^β ℂ((t))`, `T_{β,r}` over `R_r = ℂ[ε]/εʳ`, bounded orbits `S`, `U_r`, linear compactness;
- Lemma high, Lemma Fs, Prop star (trace formula), `C:prop:calib` (calibration with `W₀`);
- Prop log (Steps 0–9), Lemma surj, Lemma logU2;
- Lemma fuchs(2): only *formal* solutions are used, so the formal Frobenius method at a regular
  singular point suffices (convergence/Fuchs' theorem not needed); infrastructure `t^β ℂ((t))[log t]`.

### R8. Small facts — `Basic.lean`, `Ore.lean` — [DONE]
- `subrect_iff_subrectD` (`Subrect L a b ↔` intrinsic statement through `vD`), `SubrectD.conj`.
- `lowShift_eq_of_has`, `lowShift_one`, `ν0D_ιR`; value group is `eℤ`.
- `ord0` (order at `0` of a rational function), multiplicativity.
- `lead_mul`, `ordR_mul` (top coefficient of a product in `ℂ(t)[∂]`).

## 2. Infrastructure not present in Mathlib / algebraicAnalysis
Newton polygons (at `0` and at `∞`); leading forms `ℓ_{ρ,σ}` on `𝒟`; Poisson bracket on `ℂ(t,ξ)`, Jacobian
criterion; Puiseux symbol calculus (`𝓜_s`, `P^s`); formal pseudo-differential operators over a
finite extension of `ℂ(t)`; the skew field `𝒮` of shift series; spaces `t^β ℂ((t))[log t]` and over
`ℂ[ε]/εʳ`; lattices in `ℂ((t))` and their index; formal Frobenius method. `HahnSeries`/`LaurentSeries`
and `RatFunc` (with the coercion to `LaurentSeries`) exist in Mathlib and are the natural base.

## 3. Remarks on the paper
1. **GGV Lemma 6.7 and Prop 6.9 use the direction `(−1,1)` (`ρ<0`).** In 6.7 ("if `Dirsup P(1,1)=∅` then
   `j−i ≤ v_{−1,1}(P)`", GGV l. 2449) and in the one-factor case of 6.9 (GGV l. 2583–2586).
   In 𝒞 the support is unbounded below in `i`, so `v_{−1,1}` can be `+∞`; the table of `C:thm:GGV`
   (l. 806–826) says "the directions with `ρ<0` are not used" but does not give the replacement for these
   two places. A replacement exists: if no direction strictly between `(1,1)` and `(0,1)` is in `Dir(P)`,
   then `ℓ_{0,1}(P)` is the monomial of `ℓ_{1,1}(P)` (6.7: `ord P = b`; 6.9: `ord P̈ = 0`, contradicting
   `C:lem:degen`). Not written in the paper; it should be added to the table.
2. **Lemma 6 (l. 1827)**: the comparison theorem is avoidable (see R6); only "exact ⇒ `g`" is used.
3. **Lemma fuchs(2)** in 𝒞 (l. 1479): only formal solutions are counted, so convergence is not needed.
4. **Order of normalisations in `C:thm:reduction`**: the paper computes `w, d, e` at the root `t₀` before the
   translation and the conjugation by `t^k`; the Lean assembly computes them at the final element (all
   theorems are stated for any realised element), which only needs the transport of `lead`, `ord`,
   subrectangularity. No gap.
5. `C:thm:e1` states `d = w`; only `d ≤ w` is used (l. 1591). The Lean node states `≤`.
6. `ℂ(t)(u)` in Lemma G (l. 1949) must be read as `ℂ(t)` adjoin one root `u` of `uⁿ = A` in an algebraic closure
   (the polynomial `Xⁿ − A` may be reducible, e.g. `A = tⁿ`); the argument is unchanged.
