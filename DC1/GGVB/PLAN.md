# `DC1/GGVB`: proofs of the statements of `DC1/GGV/Handed.lean`

Each `DC1.GGV.X` is proved as `DC1.GGVB.X'` with the identical statement (checked with
`example : type_of% @DC1.GGV.X := @DC1.GGVB.X'`); `#print axioms`: no `sorryAx`.

| `DC1.GGV` | `DC1.GGVB` | file | status |
|---|---|---|---|
| `face_step` | `face_step'` | `Face.lean` | proved |
| `face_step'` | `face_step''` | `Face.lean` | proved |
| `alg1k` | `alg1k'` | `Alg.lean` | proved |
| `alg1k'` | `alg1k''` | `Alg.lean` | proved |
| `alg11` | `alg11'` | `Alg11.lean` | proved |
| `thm41` | `thm41'` | `Thm41.lean` | proved |

Routes. `alg1k'`: `F = c tξ + d t^{k+1}` (`F_shape`); `{·,F}` is a derivation with eigenvectors
`t` (`-c`) and `ξ + (d/c) t^k` (`c`); a solution vanishing at the top-`ξ` point is `0` (`uniq`).
`alg1k''`: swap `t ↔ ξ` (`rename sw`, `pb_rename_sw`). `alg11'`: substitutions `S a b c d` of
determinant 1 preserve `pb` (`pb_S`), bring `F` to `κ tξ` (then `mono_txi`) or `κ ξ²`
(impossible, `no_xi2`). `face_step'`: minimise `(a-i)/(j-b)` over the points above `(a,b)`.
`thm41'`: `vR_pos` (`v(P) = 0` makes `P - c` zero or of negative weight in `B`, contradicting K3);
Step 1 `exists_nonprop`: otherwise leading forms of equal weight are proportional (`one_dim`, B-0),
so `finrank (Sk k ⊓ V) ≤ k + 1` (`finrank_Sk`, `Sk k ⊂ A` pulled back along `φB`), against
`(n+1)²` for `V = span{t^i ∂^j}`, `n = v(P) + v(Q)`; Step 2 `exists_R'`: iterate `ad P`
(`ad_nilpotent`), B-1 (`step`); then `DC1.Poisson.B3`.
Note: counting is done in `A` (not `𝒟`): `Submodule ℂ 𝒟` has no `AddCommGroup` instance
(the `OreLocalization` additive structures are not reducibly those of `Ring 𝒟`).
