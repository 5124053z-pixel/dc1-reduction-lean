# `DC1/GGV`: plan for `ggv_C'` (GGV in 𝒞, node R1 of `DC1/Reduction/PLAN.md`)

Target (identical to `DC1.ggv_C`, `DC1/Reduction/GGV.lean`):
```
theorem ggv_C' (x : CElt) (hx : x.IsMinimal) :
    ∃ (ψ : A ≃ₐ[ℂ] A) (a b a' b' : ℕ), SubrectD (extAut ψ x.P) a b ∧
      SubrectD (extAut ψ x.Q) a' b' ∧ 0 < a ∧ a < b ∧ 0 < a' ∧ a * b' = a' * b
```
Paper: `dc1_paper_C.tex` §`C:ssec:GGV` (l. 780–915). GGV: `next/sources/ggv/a/p.txt`.

## 0. Route (shorter than a literal transcription of GGV)

Only directions `(ρ,σ)` with `ρ, σ ≥ 1` are used, so every leading form is computed in the
expansion at `t = ∞` and no direction with `ρ ≤ 0` (in particular not `(−1,1)`) occurs.
Newton polygons are replaced by one finite-combinatorics lemma (`face_step`, §F) applied to the
finite set `T(L) = {(intDeg ℓ_j, j)}` of a *realised* operator (`exists_realised`,
`endI_mem_range` of `DC1/Reduction`). GGV Thm 4.1 is used only through the existence of `F`
(B-2 + B-3); its statements (1)–(3), Cor. 4.4, Prop. 2.4 and §§1–3 are replaced by the two
explicit computations `alg11`, `alg1k` (§E), which are exactly the cases needed in GGV
Lemma 6.4 and Prop. 6.9. Lemma 6.8 and Prop. 6.3 are not needed (no (ND) in `ggv_C`).

Proof of `ggv_C'` from the nodes below:
1. `thm41` at `(1,1)`: `F ≠ 0` of degree 2 with `{ℓ₁₁P, F} = ℓ₁₁P`. Two shears `ψ₁` (`t ↦ t+λ∂`,
   `∂ ↦ ∂+μt`) bring `F` to `c·tξ` or `c·t²` (`alg11`); `c·t²` is impossible, and for `c·tξ`,
   `ℓ₁₁(ψ₁P) = μ t^p ξ^q` with `c(q−p) = 1`, so `p ≠ q`. If `p > q` compose with Fourier.
2. **Two factors** (`p, q ≥ 1`): `twoFactor` — realise, `face_step` + `lemma64` give
   `Subrect` for `P` with corner `(a,b) = (p,q)`; for `Q` use `nondeg` + B-0 at every direction.
   `a < b`, `0 < a'`, `a b' = a' b` from `ℓ₁₁P = λR^k`, `ℓ₁₁Q = λ'R^l`.
3. **One factor** (`q = 0` or `p = 0`; after Fourier `ℓ₁₁P̈ = μ t^m`): `oneFactor` — realise,
   `degen` gives a point with `j ≥ 1`, `face_step` a direction `(ρ,σ)`, `σ > ρ ≥ 1`, `lemma64`:
   `σ = kρ`, `ℓ = c t^e (ξ+βt^k)^J`; the automorphism `∂ ↦ ∂ − βt^k` (`autLemma` at `(1,k)`)
   lowers `v₁₁(P)` and, by the same argument for `Q` (`nondeg`, B-0, unique factorisation),
   `v₁₁(Q)`; `N` is unchanged (`form_N`): contradiction with minimality.

## 1. Nodes (bottom-up; file — Lean name — status)

### A. Top coefficients at `∞` — `Top.lean`
- `lcInf c` (leading coefficient at `∞`), `tpow k = t^k ∈ Kt` (`k ∈ ℤ`), `topC k c`
  (`= lcInf c` if `c ≠ 0 ∧ intDeg c = k`, else `0`); `topC_add`, `topC_mul`, `topC_sum`
  under degree bounds; `intDeg_sub_top_lt` (`c − topC·t^k` has lower degree).
### B. Weighted symbols on `ℂ(t)[ξ]` and `ℂ(t)[∂]` — `Symb.lean`
- `symbK ρ σ m f : Kt[X]` (weight-`m` part of the top parts), `symbK_add`, `symbK_mul`,
  `symbK_eq_zero_of_lt`; `ℓR ρ σ L := symbK ρ σ (vR ρ σ L) (coeffs L)`, `ℓR_ne_zero`,
  `ℓR_mul` (`ρ ≥ 1`, Found's decomposition `coeffs(LM) = coeffs L·coeffs M + E`).
### C. B-1 — `Bracket.lean`
- `pbK f g = f'·∂ₜg − ∂ₜf·g'` on `Kt[X]`; `B1`: `symbK (vL+vM−ρ−σ) (coeffs [L,M]) = pbK (ℓR L) (ℓR M)`.
### D. Polynomial leading forms — `PolEmb.lean`, `LD.lean`, `K3P.lean`, `Aut.lean`
- `ιP : Pol →+* Kt[X]` (`t ↦ C t`, `ξ ↦ X`), injective, `ιP (pb f g) = pbK (ιP f) (ιP g)`,
  homogeneity transfer.
- `ℓD ρ σ : 𝒟 → FractionRing Kt[X]` via representatives; multiplicative, conjugation invariant.
- `K3P` (C:lem:K3, polynomial part): realised `x`, `ιR L ∈ End(I)` ⇒ `ℓR L ∈ range ιP`.
- `autLemma`: an automorphism `ψ` of `A` whose generator images have leading forms `g₁, g₂` of
  weights `ρ, σ`, with `t ↦ g₁, ξ ↦ g₂` an automorphism `θ` of `Pol`, satisfies
  `vD(ψz) = vD z`, `ℓD(ψz) = θ(ℓD z)`. Instances: shears and Fourier at `(1,1)`, `∂ ↦ ∂−βt^k` at `(1,k)`.
### E. Polynomial algebra (Pol) — `Alg.lean`
- `alg11`: `F ≠ 0` homogeneous of degree 2, `{f,F} = f`, `f ≠ 0` homogeneous ⇒ after two shears
  `F = c tξ` and `f = μ t^p ξ^q`, `c(q−p)=1`.
- `alg1k` (GGV Lemma 6.4): `σ > ρ ≥ 1`, `F` of weight `ρ+σ`, `{f,F} = f`, `f` not a monomial ⇒
  `σ = kρ` and `f = c t^e (ξ+βt^k)^J`, `β ≠ 0`, `J ≥ 1`; symmetric version for `ρ > σ`.
- `monomial_of_dvd`, `irreducible_xi_add`, divisors of `t^e(ξ+βt^k)^J`.
### F. Faces — `Face.lean`
- `face_step`: finite `T ⊂ ℤ×ℤ`, `q = (a,b)` unique maximiser of `i+j`, `p ∈ T`, `p.2 > b` ⇒
  `∃ ρ σ, 1 ≤ ρ < σ`, `q` and some `p' ≠ q` maximise `ρi+σj`, every maximiser has `j ≥ b`.
  Symmetric version for `p.1 > a`.
### G. B-2, Thm 4.1 (existence of `F`) — `B2.lean`
- `B2` (Joseph Cor. 3.5): realised `x`, `ρ,σ ≥ 1`: `∃ R ∈ B`, `u = {f, ℓR} ≠ 0`, `{f,u} = 0`.
  Step 1: counting in `B ≅ A₁` (`weylHom`, `linIndep_tpow_dpow`) with B-0. Step 2: `ad P` locally
  nilpotent on `B`, B-1.
- `thm41`: `∃ F` homogeneous of weight `ρ+σ`, `{ℓP, F} = ℓP` (B-2 + `DC1.Poisson.B3`).
### H. Degenerate case, B-4, non-degeneracy — `Degen.lean`
- `degen` (C:lem:degen): realised, `ord P ≥ 1` and some `intDeg ℓ_j ≥ 1`; same for `Q`.
  Proof as in the paper (K3, coefficient of `∂^{m−1}`, `W = hℂ[t]`, `D(W) = hAh⁻¹ = B`).
- `B4` (C:lem:B4), `nondeg` (GGV 6.2(2)): `ρ,σ ≥ 1` ⇒ `vP + vQ ≠ ρ+σ`, hence `{ℓP, ℓQ} = 0`.
### I. Assembly — `Main.lean`: `twoFactor`, `oneFactor`, `ggv_C'`.

## 2. Status
**Closed.** `DC1.GGV.ggv_C'` (`Main.lean`) has exactly the type of `DC1.ggv_C`
(checked by `rfl` on the two types) and depends only on `propext`, `Classical.choice`,
`Quot.sound`. No `sorry` in `DC1/GGV/`. Every file builds with `lake build DC1.GGV.<File>`.

Files: `Top`, `Symb`, `Bracket` (B-1), `PolEmb`, `K3P`, `PBWExp`, `Lead`, `LD`, `Aut`, `Inst`
(linear and shear automorphisms with transport of leading forms), `Degen` (degenerate case,
B-4, `nondeg`), `Handed` (statements closed by `DC1/GGVB/`), `Supp` (support set `T(L)`,
faces, boxes ⇒ `SubrectD`), `Cent` (centraliser of a monomial, shapes), `Step` (states
`Good`, re-realisation, `pb_zero`), `Box` (`box_of_mono`, `two_factor`), `One` (`one_factor`),
`Main` (`ggv_C'`).

Imports from other folders: `DC1.HalfInt.FourierV` (Fourier automorphism and `vD` lemmas),
`DC1.GGVB.{Thm41,Alg11,Alg,Face}` (no cycle: GGVB imports only `DC1.GGV.Lead` and below).

The degenerate case is done without `W`/`D(W)` (`Degen.degen_ord`: if `ord P = 0`, then
`End(I) ⊂ ℂ[P,Q]` by induction on the order).

## 3. Remark on the paper (direction `(−1,1)`, GGV Lemma 6.7 / Prop. 6.9)
GGV use `v_{−1,1}` in Lemma 6.7 (l. 2449: "if `Dirsup P(1,1)=∅` then `j−i ≤ v_{−1,1}(P)`") and in
the one-factor case of Prop. 6.9 (l. 2583–2586: proof that `Dirsup P̈(1,1) ≠ ∅`). In 𝒞 the
support is unbounded below in `i`, so `v_{−1,1}` may be `+∞`, and the table of `C:thm:GGV`
(l. 806–826) gives no replacement. Replacement used here (`face_step`): realise, and let
`T = {(intDeg ℓ_j, j)}` (finite). If `(a,b)` is the unique maximiser of `i+j` on `T` and some
point has `j > b`, take the point `p` above `(a,b)` minimising `(a−i)/(j−b)`; its direction
`(ρ,σ) ∝ (j−b, a−i)` satisfies `σ > ρ ≥ 1`, its face contains `(a,b)` and `p` and lies in
`{j ≥ b}`. In 6.7 (`b ≥ 1`) GGV Lemma 6.4 at this direction puts a point with `j = 0` on the
face: contradiction, so `j ≤ b` on `T`. In 6.9 (`ℓ₁₁P̈ = μt^m`, `b = 0`) a point with `j > 0`
exists by `C:lem:degen` (`ord P̈ ≥ 1`), which replaces "`Dirsup P̈(1,1) ≠ ∅`" and also GGV's
"`v_{0,1}(en) ≥ 0`". In the same place GGV obtain `v₁,₁(Q₁) < v₁,₁(Q)` from the ratio identity
Lemma 6.2(6); here it is obtained directly by the same face argument for `Q` (the `j = 0` point
of `T(Q̈)` lies on the `(1,k)`-face because `ℓ_{1,k}(Q̈) ∝ t^{e'}(ξ+βt^k)^{J'}`).

## 4. Handed to GGVB
Statements (with `sorry`) in `DC1/GGV/Handed.lean`, namespace `DC1.GGV`; these are the exact forms
`Main.lean` consumes. GGVB proves them in `DC1/GGVB/` under primed names with identical
statements (`DC1.GGVB.thm41'`, …), importing `DC1.GGV.Lead` (or `DC1.GGV.Handed` for the
statement text only); the GGV agent then replaces each `sorry` by the GGVB theorem.

| name | GGV / paper | content |
|---|---|---|
| `thm41` | Thm 4.1 (existence of `F`), Joseph Cor. 3.5 (B-2), B-3 | realised `x`, `ιR Pt = x.P`, `ρ,σ ≥ 1` ⇒ `0 < vR Pt`, `ℓR Pt = ιP f`, `f` of weight `vR Pt`, `∃ F` of weight `ρ+σ`, `pb f F = f` |
| `alg11` | Prop 2.4, Thm 4.1 (1)–(3) at `(1,1)` | `f ≠ 0`, `F` of degree 2, `pb f F = f` ⇒ `∃` `SL₂` substitution `t ↦ at+bξ, ξ ↦ ct+dξ` making `f = μ t^p ξ^q`, `p ≠ q` |
| `alg1k`, `alg1k'` | Lemma 6.4 | `σ > ρ ≥ 1` (resp. `ρ > σ ≥ 1`), `F` of weight `ρ+σ`, `pb f F = f`, `f` has two monomials ⇒ `σ = kρ`, `f = c t^e (ξ+βt^k)^J` (resp. mirror), `β ≠ 0`, `J ≥ 1` |
| `face_step`, `face_step'` | replacement of `(−1,1)` in Lemma 6.7 / Prop 6.9 (§3) | finite `T ⊂ ℤ²`, unique `i+j` maximiser `(a,b)`, a point above (resp. right) ⇒ direction `1 ≤ ρ < σ` (resp. `1 ≤ σ < ρ`) whose face contains `(a,b)` and another point and lies in `{j ≥ b}` (resp. `{i ≥ a}`) |

Available tools for `thm41` (all sorry-free, in `DC1/GGV/`): `K3P` (leading forms of `End(I)` are
polynomial), `PolEmb` (`ιP`, `ιP_pb`, `isWeightedHomogeneous_of_symbK'`), `B1` (`Bracket`),
`ℓR_mul`, `Lead` (`ℓR_eq_of_symbK`, `bnd_comm`, `symbK_C_mul`), `PBWExp` (`φB = weylHom Q P`
injective, `bsub_endI`, `ad_nilpotent`, `pbw_expand`), `DC1.Common.Bernstein.linIndep_tpow_dpow`,
`DC1.Poisson.B0` (one-dimensionality per weight of the centraliser), `DC1.Poisson.B3`.
Suggested proof of B-2: if `pb f (ℓR Z) = 0` for all `0 ≠ Z ∈ B`, then by `B0` the weight-`M`
leading forms span `≤ 1` dimension, so `dim (span{Q^iP^j : i,j ≤ n} ∩ {v ≤ M}) ≤ M+1`
(`vR ≥ 0` by `K3_vD_nonneg`), contradicting `(n+1)^2` for `M = 2n·max(vP,vQ)`, `n` large. Then
iterate `ad P` (locally nilpotent) and use `B1` / `ℓR_eq_of_symbK` at the last step with
`pb f (ℓR Z_k) ≠ 0`. `0 < vR Pt`: `vR Pt = 0` makes `ℓR Pt` a constant `c`, so `Pt − c` is `0`
(contradicts `[P,Q]=1`) or has `vR < 0` (contradicts `K3_vD_nonneg`).
