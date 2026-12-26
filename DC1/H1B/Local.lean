import DC1.H1B.K5
import DC1.H1B.AtZero

/-!
# Reusable local-lattice lemmas at a finite point (umbrella import)

All sorry-free.

* `LSBasic.lean` : `mem_ballLS_iff` (ball vs order), `mul_mem_ballLS`, `IsU0` (units of `ℂ[[u]]`),
  `dLS_mul`, `dLS_pow`, `dLS_inv`, `lser_dKt` (`lser ∘ d/dx = ∂ ∘ lser`), `eq_C_of_dLS_eq_zero`.
* `Subst.lean` : `psi w` (substitution `u ↦ w(ξ)`, `w ∈ ξℂ[[ξ]]`, `w ≠ 0`), `psi_coe`, `psi_single`,
  `psi_mem_ballLS`, chain rule `dLS_psi`.
* `Ode.lean` : `psi_mem_ballLS_iff` (order preserved if `w'(0) ≠ 0`), `exists_exp` (`E' = qE`,
  `E(0) = 1`), `exists_root` (`ℓ`-th roots of units of `ℂ[[ξ]]`), `order_zpow`.
* `ChangeVar.lean` : `actL_ncR`, `actL_dR`, `actL_add`, `transR_dR`, `intertwine`
  (`psi η ∘ (ξ ↦ ξ^ℓ)^*P = τ_{g₀}(z^*P) ∘ psi η` if `η^ℓ = lser (z(x+g₀))`), `lattice_pullback`.
* `K1.lean` : `lser_act`, `actL_ball`, `lattice_of_W` (K1 from `W = {L(1)}`), `actL_gauge`.
* `K5.lean` : `actL_coeff_low`, `K4_root`, `K5_res` (no shift below `-a`, `Res₀ m_{a-1} ∈ aℤ·m_a(0)`).
* `AtZero.lean` : `G_simple_root`, `exists_g0`, `exists_eta`.
-/
