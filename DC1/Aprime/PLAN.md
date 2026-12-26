# Plan: Theorem A′ in 𝒞 at `t = 0` (`aprime_C'`)

Target (identical to `DC1.aprime_C`, `DC1/Reduction/Aprime.lean`):
```
theorem aprime_C' (y : CElt) (hy : y.Realised) (Pt : Rt) (hP : ιR Pt = y.P)
    (hlt : ord0 (lead Pt) < ordR Pt) :
    ∃ w : ℤ, 1 ≤ w ∧ RegSingFull Pt w ∧ ord0 (lead Pt) = ordR Pt - w
```
Paper: `dc1_paper_C.tex` §6 (l. 1593–1916). Notation: `s₀ = lowShift Pt`, `w = -s₀`,
`f = shiftPoly Pt s₀` (indicial polynomial), `d = natDegree f`, `n = ordR Pt`, `ℓ_n = lead Pt`.

## Tree

- **T0 `aprime_C'`** (`Main.lean`) — assembly, from T1–T5.
- **T1 low bounds** (`Shift.lean`): for `L ≠ 0` with lowest shift `s`:
  `ord0 ℓ_j ≥ s + j` for every nonzero coefficient; `natDegree (shiftPoly L s) ≤ ordR L`;
  the coefficient of `θ^n` in `shiftPoly L s` is `coeff0 ℓ_n (s+n)`.  [elementary; uses
  `DC1.Found.low_vanish`, `lowShift_spec`]
- **T2 case (1)** `w ≤ 0 → ord0 ℓ_n ≥ n` (from T1).  [elementary]
- **T3 case (3)** `w ≥ 1`, `d = n` → `RegSingFull Pt w ∧ ord0 ℓ_n = n - w` (from T1).  [elementary]
- **T4 K4 = `C:lem:K45`(1) on `W₀`** (`K4.lean`): `w ≥ 1 → w ≤ d`.
  - T4a `Wsp y.I` is `act Pt`-stable (`P ∈ End(I)`, `act` is a ring map).
  - T4b the orders at `0` of nonzero elements of `Wsp y.I` are bounded below (`I` f.g.,
    generators in `ℂ(t)[∂]`, `act (jA a) 1 ∈ ℂ[t]`, `ord0 (act L g) ≥ ord0 g + lowShift L`).
  - T4c every large integer is such an order (`p t^k ∈ W` for `0 ≠ p ∈ I ∩ ℂ[t]`).
  - T4d if `g ∈ W`, `ord0 g = μ`, `f(μ) ≠ 0` then `μ - w` is an order of `W`
    (`DC1.Found.act_low`); hence the least order in each class mod `w` is a root of `f`;
    `w` distinct roots, `f ≠ 0` ⇒ `d ≥ w`.
  No closure in `ℂ((t))` is needed: the set of orders of `W` itself is used.
- **T5 case (2) excluded** (`Edge.lean`, Prop. 7 + convexity): if `[Pt, Qt] = 1` in `ℂ(t)[∂]`,
  `w ≥ 1`, `d ≥ w`, `n > d`, then `ord0 ℓ_n > n`.
  - T5a Lemma 1′ + first edge `E₁` (Newton polygon at `0` of `ℂ((t))[∂]`): slope `κ > 1`,
    `κ ∈ (1/q)ℤ`, `W = (κ-1)d + w > 0`, edge polynomial `F₀ = cη^d Π(η-α)^μ`, `deg F₀ = b₁ > d`,
    `N ≥ 2` roots; convexity `ord ℓ_n ≥ a₁ + κ(n - b₁)`; `δ - 1 = (a₁ - b₁)/W`.
    [infrastructure: Newton polygon]
  - T5b Puiseux symbol calculus `𝓜_s` (series in `τ = t^{1/q}` with coefficients
    `F₀^s ℂ[η, F₀⁻¹]`), bimodule structure over `ℂ((t))[∂]` (τ-adic convergence).
    [infrastructure]
  - T5c Lemma 4 (functional calculus `P^s`, universal `D_{n,k}`), Lemma 5
    (`[P,P^s] = 0`, `[Q,P^{s+1}] = -(s+1)P^s`, polynomial-identity-in-`N` argument). [infrastructure]
  - T5d Lemma 3, algebraic form (PLAN R6): the `[t⁻¹]`-coefficient of `x∘m − m∘x` is
    `∇`-exact, `∇ = ∂_η + s F₀'/F₀`, in `ℂ[η, Π(η−αᵢ)⁻¹]`. With T5c: `F₀^{s*}` is `∇`-exact,
    i.e. `g' + Σ xᵢ g/(η−αᵢ) = 1` for some `g ∈ ℂ[η, Π(η−αᵢ)⁻¹]`.
  - T5e Lemma 6 (elementary part): such `g` has no poles (`xᵢ < 0`), `g(αᵢ) = 0`,
    `deg g = δ`, so `δ ∈ ℤ`, `δ ≥ N ≥ 2`.
  - T5f conclusion `m - n ≥ W(δ - 1) > 0`.

## Status (2026-12-26)
- Proved (no `sorry`): T0 `DC1.aprime_C'` (`Main.lean`) from T5; T1–T3 (`Shift.lean`:
  `le_ord0_coeff`, `shiftPoly_natDegree_le`, `shiftPoly_coeff_top`, `case1`, `case3`);
  T4 (`K4.lean`: `act_jA_poly`, `Van`-lemmas, `act_mem_Wsp`, `Wsp_bdd`, `Wsp_large`, `K4`).
- T5 `DC1.Aprime.edge_case` (`Edge.lean`) is proved from T5a `first_edge` (`Newton.lean`),
  T5c `exact_sstar` (`T5c.lean`), T5e `lemma6` (`Lemma6.lean`) and convexity; T5b
  (`Model.lean`, `Symbol.lean`: `σ_mul`) and T5d (`Model.Ctx.lemma3`) are proved.
- Open: only T5c `exact_sstar` (one `sorry`, handed to AprimeB; see below).
- `#print axioms DC1.aprime_C'`: `sorryAx` present; the only `sorry` in `DC1/Aprime/` is
  `exact_sstar`. `first_edge`, `lemma6`, `lemma3`, `σ_mul`, `PD.A_eq`: no `sorryAx`.

## Formal model for `𝓜_s` (T5b, chosen 2026-12-26)
No formal symbol `F₀^s` and no Puiseux ring: `Model.lean` works with `LaurentSeries T` over
any commutative `ℂ`-algebra `T` with a derivation `d`, `η` (`dη = 1`) and `φ` (= `F₀'/F₀`).
A series `G` in model `s ∈ T` stands for `t^{-W s} F₀^s G`; `F₀^s` only enters through the
twisted derivation `Dη s = d + s φ`. `τ = t^{1/q}` is the series variable; `Dξ = τ^{Kq} Dη`,
`Dt = τ^{-q} Eo`; `star s₁ s₂ x y = Σ_k Dξ^k x · Dt^k y / k!` (finite per coefficient).
`ctxK` (`Symbol.lean`) is the instance `T = Kt = ℂ(η)`; the symbol map `σ hq Kq : Rt →
LaurentSeries Kt` is multiplicative (`σ_mul`). The resolvent of Lemma 4 is replaced by a
model over `T = Kt[s]` (`Power.lean`): `P^s` is the solution of `G(s+1) = A_s G(s)`,
`G(0) = 1` (antidifferences via Bernoulli polynomials); Lemma 5 is proved at `s = N ∈ ℕ`
and transported by `Polynomial.eq_zero_of_infinite_isRoot`.
Prop 7 for a general direction `(ρ, σ)`: not done; the model is tied to the first edge.

## Handed to AprimeB
- **T5c** `DC1.Aprime.exact_sstar` in `DC1/Aprime/T5c.lean` (statement fixed, `sorry`).
  Consumed by `edge_case` with `Wq = (Kq-q)d + qw`, `F₀`, `hp1`, `hp2` from
  `DC1.Aprime.first_edge` (`Newton.lean`).
- **T5d** is already proved: `DC1.Aprime.Model.Ctx.lemma3` (`Model.lean`); nothing to hand off.
- Usable partial work for T5c (`Power.lean`, sorry-free): `dP`, `antidiff`, `ctxP`, `ev`,
  `isMap_ev`, `isMap_incl`, `star_jj_iter_right/left`, `jj_iter_*`, `jj_inj`, `PD.G`,
  `PD.U_bound`, `PD.A_eq : mapS shiftHom D.G = D.A D.G`.
  Remaining route: (i) `mapS (ev N) G` satisfies `g₀ = 1`, `g_{N+1} = jj⁻¹(p ⋆_{0,N} g_N)`
  (from `A_eq`, `IsMap.star`, `ev N ∘ shiftHom = ev (N+1)`); (ii) `σ(P^N) = jj^[N] g_N`
  (`σ_mul`, `star_jj_iter_right`, `σ_one`); (iii) `Z := jj(q ⋆_{0,s+1} G' - G' ⋆_{s+1,0} q)
  + (s+1)G = 0` with `G' = mapS shiftHom G`, `q = mapS incl (σ Qt)`: `ev N Z = 0` from
  `Qt P^{N+1} - P^{N+1} Qt = -(N+1) P^N` and `jj_inj`, then coefficientwise
  `eq_zero_of_infinite_isRoot`; (iv) at `s = s*`: coefficient `0` of `ev s* Z` gives
  `F₀ · H.coeff Wq + (s*+1) = 0`, `lemma3` at `s = s*+1`, `k = Wq` (`Idx` ⇔ `Wq s* = q-Kq`)
  gives `H.coeff Wq = Dη (s*+1) h`, and `g = -F₀ h/(s*+1)` (`s*+1 > 0` by `hW`).
