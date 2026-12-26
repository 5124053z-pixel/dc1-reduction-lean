# `DC1/HalfInt`: plan for `halfint` (paper Lemma `C:lem:halfint`) and the x-side of §8

Paper: `next/paper_dc1/dc1_paper_C.tex`. Status: **[DONE]** no `sorry`; **[STMT]** compiled, `sorry`;
**[EXT]** statement placed here, but the result belongs to another part (to be replaced by theirs).

## 0. What `C:lem:halfint` really depends on

Lemma `C:lem:halfint` (l. 2724–2737) is placed in §8, but its proof uses **only §5** (INDICIAL
machinery in 𝒞: `C:prop:calib`, `prop:star` (*), `cor:rational`, `lem:S`, `lem:high`, `prop:log`,
`lem:logU2`, `lem:surj`, `lem:fuchs`(2)) and the type-(F) data. It does **not** use the x-side
realisation, W1, W2 or the normal form of §8 (l. 2651–2722). The x-side nodes are formalised here
only because `DC1/H1` needs them (`exists_xside`), see §3.

## 1. Dependency tree of `halfint`

```
halfint (Main.lean)                                            [DONE modulo the nodes below]
└─ count_e2 (Count.lean): ord P = w + d, d = 0 ∨ 2d = w          [DONE modulo §5 nodes]
   ├─ roots_e2: roots of f in ℤ ∪ (½+ℤ)                          [DONE]  ← U1_ne_bot_of_root, exists_classSet_U1, star_U1
   ├─ U2_zero_eq_bot: U_2(0) = 0                                 [DONE]  ← classSet_U1_zero, card_classSet_U2_lt, star_U2
   ├─ card_classSet_U1_half: |I_1(½)| = 1 if U_1(½) ≠ 0          [DONE]  ← star_U1
   ├─ U2_half_eq_bot: U_2(½) = 0                                 [DONE]  ← U2_le_U1 [DONE, LogDer], card_classSet_U2_lt
   ├─ noLog_of_U2: no log solutions where U_2 = 0                [DONE]  ← logU2 [DONE, LogDer]
   ├─ finrank_kerM_eq: no logs ⇒ dim K_β = dim ker(P|T_β)        [DONE]  (Formal.lean)
   ├─ kerT_le_U1: ker(P|T_β) ⊂ U_1(β)                            [DONE]  (Formal.lean)
   ├─ finrank_kerT (lem:surj)                                    [EXT, STMT]
   └─ fuchs_full (lem:fuchs(2), Fuchs' theorem)                  [EXT, STMT]
```
Arithmetic at the end (`b = w + d`, `a ≥ 1` ⇒ `2a = w`, `H = 1`): [DONE] in `Main.lean`.

### §5 nodes, stated in `IndicialExt.lean` [EXT, STMT] (owner: `DC1/Indicial/`)
Lean objects (`Formal.lean`): `T_β = t^β ℂ((t))` as `LaurentSeries ℂ` (positions relative to `β`);
log-series as `ℕ → LaurentSeries ℂ`, solutions cut down to finite support (`kerM`);
`actM β : ℂ(t)[∂] →+* End(ℕ → ℂ((t)))` via `oreLift`; `U1 β P` (bounded orbit), `U2 β P`
(through the map `j` of Lemma `lem:logU2`: `v₁ ∈ U_2` iff `v₁ L + v₀` has bounded orbit),
`positions`, `IsClassSet`, `At0` (the §5 setting in 𝒞 with `ι(W₀) = 0`).

| Lean | paper | content |
|---|---|---|
| `U1_ne_bot_of_root` | proof of `cor:rational` | `f(β)=0 ⇒ U_1(β) ≠ 0` |
| `exists_classSet_U1/U2` | `lem:high`, `rem:highproof` | class set exists, nonempty if `U ≠ 0` |
| `star_U1/U2` | `prop:star` + `C:prop:calib` | (*) with `c = -(e-1)/2e` (uses `ι(W₀)=0`) |
| `classSet_U1_zero` | `C:prop:calib` | `U_1(0) = W₀`, class set `ℤ/e` |
| `U2_le_U1` | §`ssec:S` | `U_2 ⊂ U_1` — **proved** (`LogDer.lean`: `∂_L` commutes with the action) |
| `card_classSet_U2_lt` | `prop:log` | `|I_2| < |I_1|` if `U_2 ≠ 0` |
| `logU2` | `lem:logU2` | log solution ⇒ `U_2 ≠ 0` — **proved** (`LogDer.lean`) |
| `finrank_kerT` | `lem:surj` | `e·dim ker(P|U_1) = w·|I|` |
| `fuchs_full` | `lem:fuchs`(2) | `Σ_β dim K_β = ord L` at a regular singular point of full degree |

Below these: `lem:Lfield` (needs `C:lem:finite`, = `DC1/Common/Finite.lean`), `lem:C` (triangular
conjugation in the skew field `𝒮` of shift series), `lem:adm`, `lem:Fs`, Steps 0–9 of `prop:log`,
`C:lem:W`, `C:lem:K1` (lattice `W₀`), absence of finite-dimensional `B`-modules (trace), Fuchs'
theorem (convergent solutions at a regular singular point; classical, not in Mathlib).

Infrastructure not in Mathlib/algebraicAnalysis: the shift-series skew field `𝒮 = ℂ(θ)((t;·))`,
the action on `t^β ℂ((t))[log t]` and on `t^{β+ε} R_r((t))`, linear compactness of closed subspaces,
Fuchs' theorem.

### Infrastructure node in `Formal.lean`
- `mulM_relation` [STMT]: Leibniz rule `∂·f = f·∂ + f'` on log-series, i.e. the Laurent expansion at
  `0` of `ℂ(t)` commutes with `d/dt` (`θ(fu) = fθu + t f' u`). Needed to define `actM`.

## 2. Remarks on the paper
- The proof of `C:lem:halfint` is complete given §5; I found no gap. Two implicit points:
  (i) "a root of `f` in the class `β` gives `U_1(β) ≠ 0`" and (*) are applied with `U_r(β)` relative to
  the representative `β` itself (positions relative to `β`), which is how the Lean nodes are stated;
  (ii) `U_2 ⊂ U_1` is needed in the class `½` to get a class set `I_1(½)` (used implicitly, l. 2733).
- `w/2 ∈ ℕ` is not needed separately: `finrank_kerT` with `|I| = 1` gives `2d = w`.
- The task description says `halfint` is "built on §8's x-side realisation, W1, W2, normal form";
  it is not (see §0). Remark l. 2738: parts (a), (b), (d) of `rot:lem:halfint` are not needed in 𝒞.

## 3. x-side of §8 (for `DC1/H1`): `XSide.lean`, `XSideAux.lean`, `FourierV.lean`, `LowInf.lean`, `FourierLow.lean`
`exists_xside'` has exactly the statement of `DC1.exists_xside` (`DC1/H1/Nodes.lean`).
| Lean | paper | status |
|---|---|---|
| `fourierX`, `fourierX_tA`, `fourierX_dA`, `fourierX_four` | `𝓕 = fourier.symm`, `𝓕⁴ = id` | [DONE] (`FourierV`) |
| `xside_realise` | `C:lem:ops`(2) + `C:lem:real` in `x` | [DONE] from `DC1.exists_realised` |
| `realised_endI_mem` | `C:lem:real`, last sentence | [DONE] = `DC1.endI_mem_range` |
| `xside_I1` | (I1) of `C:lem:I12` | [DONE] from **F1** and `DC1.K3_lead` (now needs `z.Realised`) |
| `xside_I2` | (I2) of `C:lem:I12` | [DONE] from **F2** |
| `typeF_wQ` | l. 2679–2681 | [DONE] from `DC1.propor` + `Found.low_vanish` |
| **F1** `vD_fourierX` | `lem:fourier`: `v_{σ,ρ}(𝓕z) = v_{ρ,σ}(z)`, `z ≠ 0` | [DONE] (`FourierV`) |
| **F2** `lowShiftInf_transport` | `e3:lem:transport`(a) + `Ad κ` | [DONE] (`FourierLow`, `LowInf`) |

F1: PBW expansion `a = Σ c_m t^i ∂^j`; `v_{ρ,σ}(a) ≥ ρi+σj` for each monomial (coefficient
extraction `coeffs_jA_coeff`), `v_{σ,ρ}(𝓕 a) ≤ max(ρi+σj)` (`Found.Bnd`); the cycle `𝓕⁴ = id`
gives equality; extend by `z = (ιA u)⁻¹ ιA w`. The hypothesis `z ≠ 0` is needed: `vD _ _ 0` is
`-vR(M₀)` for a chosen `M₀`.
`LowInf` (reusable): expansion at `∞`, `Ψ : ℂ(x) →+* ℂ((y))` with `coeffInf f n = (Ψ f).coeff (-n)`
and `Ψ(f') = -y² Ψ(f)'`; `lowShiftInf`, `lowShiftInf_spec`, `lowShiftInf_mul`; shifts of monomial
operators at `0`/`∞`; `Vanish0`/`VanishInf` lower bounds closed under sums.
F2: `lowShift(a) ≤ i-j`, `lowShiftInf(a) ≤ j-i` (extraction); `lowShiftInf(𝓕a) ≥ min(i-j)`,
`lowShift(𝓕a) ≥ min(j-i)` (term shifts); cycle `𝓕⁴ = id`; extend `extendD` to `𝒟`, `Ad κ`-invariance.
W1 (`C:prop:W1`), W2/normal form (`C:prop:W2`) are not stated: `exists_xside` does not need them.

## 4. Status (round 3)
The x-side is sorry-free: `#print axioms exists_xside'` = `[propext, Classical.choice, Quot.sound]`.
`sorry` remains only in the 9 EXT statements of `IndicialExt.lean` (Indicial agent), hence in `halfint`.
