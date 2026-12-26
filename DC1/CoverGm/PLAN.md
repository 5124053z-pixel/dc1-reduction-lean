# CoverGm — plan

**Status: DONE.** `DC1.CoverGmAux.cover_Gm'` (Main.lean) is sorry-free; axioms: propext,
Classical.choice, Quot.sound. Its type is that of `DC1.H1Cover.cover_Gm` (checked with
`example : type_of% @DC1.H1Cover.cover_Gm := @DC1.CoverGmAux.cover_Gm'`). Main.lean does not import
`DC1.H1.CoverGm`, so that file can import `DC1.CoverGm.Main` and close `cover_Gm` with it.

Goal: `DC1.CoverGmAux.cover_Gm' : DC1.H1Cover.CoverGm` (same type as `DC1.H1Cover.cover_Gm`).

Route (algebraic, no Riemann–Hurwitz): the logarithmic derivation `D = ξ d/dξ` acts locally
finitely on the ring of functions with poles only over `0, ∞`; its eigenvectors give `s`.

## Dependency tree
```
cover_Gm' (Main.lean)
├─ exists_theta (Deriv.lean)            D : Der(F), D(p(ξ)) = ξ p'(ξ)   [Kähler, formally étale]  DONE
├─ tame (Tame.lean)                     abstract: D π = π, v π = exp(-e), e ≠ 0, residue field of
│                                        constants, v(Dx)/v(x) bounded ⇒ v(Dx) ≤ v(x)          DONE
├─ Local.lean   (generic F, B = ringOfIntegers ℂ F, w : HeightOneSpectrum B)
│   ├─ residue: B/w = ℂ (Zariski + alg. closed)
│   ├─ bound: v_w(Dx) ≤ exp γ · v_w(x) on integral x (B f.g. over ℂ[X]; uniformizer)
│   ├─ L1: w over (X):  v_w(Dx) ≤ v_w(x) for all x      (tame with π = ξ, e = ramificationIdx)
│   └─ L2: w over (X-a), a ≠ 0, e = 1: v_w(x) ≤ 1 ⇒ v_w(Dx) ≤ 1  (tame with π = ξ-a, D' = π/ξ·D)
├─ Infty.lean   σ : ℂ(ξ) ≃ ℂ(ξ), ξ ↦ ξ⁻¹; F∞ := F with the σ-twisted structure; −D on F∞
│   └─ B ∩ (integral at the places of F∞ over (X)) = ℂ   (minpoly: coefficients in ℂ[ξ] ∩ ℂ[ξ⁻¹])
├─ Filt.lean    W_N = {x : v_w(x) ≤ 1 (w ∤ ξ), v_w(ξ^N x) ≤ 1 (w | ξ), v_Q(ξ^{-N} x) ≤ 1 (Q | ∞)}
│   ├─ D(W_N) ⊂ W_N (L1, L2, L1 on F∞)
│   ├─ dim W_N < ∞  (x ↦ ξ^N x mod ξ^{2N} B; kernel ⊂ ℂ ξ^N)
│   └─ B ⊂ ⋃ W_N, W_N W_M ⊂ W_{N+M}
└─ Eigen.lean   algebra: constants of D are ℂ; D r = 1 impossible (ξ f' = c in ℂ(ξ));
                D semisimple on ⋃ W_N; eigenspaces 1-dim; eigenvalues = (1/d)ℤ; s^d = ξ; K(s) = F
```
