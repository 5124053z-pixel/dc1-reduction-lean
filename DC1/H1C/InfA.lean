import DC1.H1C.LocalZ
import DC1.Sec5B.Calib
import DC1.Sec5B.U1

/-!
# Tools for the lattice at `z = 0` (sub-node 3): twisted action as a gauge, bounded orbits,
rotations and the projections `π_r`

* `actR_eq_actL` : the action on `t^β ℂ((t))` is `actL (gaugeR (β/t) ·)`.
* `Bdd F` : vectors with `F`-orbit bounded below; `U1 β P = Bdd (actL (gaugeR (β/t) P))`.
* `Bdd` is transported by order-preserving intertwiners (`bdd_transport`), and preserved by
  ball-preserving maps commuting with `F` (`bdd_map`).
* `piR e r` : keep the exponents `≡ r (mod e)`; it is an average of rotations (`piR_eq_sum`).
-/

noncomputable section

namespace DC1.H1C

open DC1 DC1.HalfInt DC1.H1Band DC1.H1B AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity
  OreLocalization Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

set_option synthInstance.maxHeartbeats 400000

/-! ## The twist `t^β` is the gauge `β/t` -/

/-- `β/t`. -/
def betaT (β : ℂ) : Kt := algebraMap ℂ Kt β * (ι X)⁻¹

theorem lser_betaT (β : ℂ) : lser (betaT β) = HahnSeries.C β * tinv := by
  rw [betaT, map_mul, lser_algebraMap_C, map_inv₀, lser_X]
  congr 1
  rw [tinv]
  refine inv_eq_of_mul_eq_one_left ?_
  rw [HahnSeries.single_mul_single]; simp

theorem thetaL_shift (β : ℂ) (v : LS) : thetaL β v = thetaL 0 v + HahnSeries.C β * v := by
  ext n
  rw [HahnSeries.coeff_add, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  show (β + n) * v.coeff n = (0 + n) * v.coeff n + β * v.coeff n
  ring

theorem actM_gauge (β : ℂ) (L : Rt) : actM β L = actM 0 (gaugeR (betaT β) L) := by
  have h1 : ∀ c : Kt, actM β (ncR c) = actM 0 (ncR c) := by
    intro c; ext g j : 2
    rw [Sec5B.actM_coeff_apply, Sec5B.actM_coeff_apply]
  have h2 : actM β dR = actM 0 (dR + ncR (betaT β)) := by
    ext g j : 2
    rw [Sec5B.actM_dR_apply, map_add, LinearMap.add_apply, Sec5B.actM_dR_apply,
      Sec5B.actM_coeff_apply]
    show tinv * (thetaL β (g j) + ((j : ℂ) + 1) • g (j + 1)) =
      tinv * (thetaL 0 (g j) + ((j : ℂ) + 1) • g (j + 1)) + lser (betaT β) * g j
    rw [thetaL_shift β (g j), lser_betaT]
    ring
  induction L using Found.Rt_induction with
  | hadd L M hL hM => rw [map_add, map_add, map_add, hL, hM]
  | hmono n c =>
    rw [map_mul (gaugeR _), map_pow (gaugeR _), gaugeR_ncR, gaugeR_dR, map_mul, map_pow, map_mul,
      map_pow, h1, h2]

theorem actR_eq_actL (β : ℂ) (L : Rt) (u : LS) :
    Sec5B.actR β L u = actL (gaugeR (betaT β) L) u := by
  have h := Sec5B.Cl_actR β L u
  rw [actM_gauge, actM_Cl] at h
  have := congrFun h 0
  simpa [Cl] using this.symm

/-! ## Bounded orbits -/

/-- Vectors whose `F`-orbit is bounded below. -/
def Bdd (F : LS →ₗ[ℂ] LS) : Submodule ℂ LS where
  carrier := {u | ∃ N : ℤ, ∀ k : ℕ, (F ^ k) u ∈ ballLS N}
  zero_mem' := ⟨0, fun k => by rw [map_zero]; exact zero_mem_ballLS 0⟩
  add_mem' := by
    rintro u v ⟨N, hN⟩ ⟨N', hN'⟩
    exact ⟨min N N', fun k => by
      rw [map_add]
      exact Submodule.add_mem _ (ballLS_mono (min_le_left _ _) (hN k))
        (ballLS_mono (min_le_right _ _) (hN' k))⟩
  smul_mem' := by
    rintro c u ⟨N, hN⟩
    exact ⟨N, fun k => by rw [map_smul]; exact Submodule.smul_mem _ c (hN k)⟩

theorem bdd_stable (F : LS →ₗ[ℂ] LS) {u : LS} (hu : u ∈ Bdd F) : F u ∈ Bdd F := by
  obtain ⟨N, hN⟩ := hu
  exact ⟨N, fun k => by rw [← Module.End.mul_apply, ← pow_succ]; exact hN (k + 1)⟩

theorem mem_U1_iff_bdd {β : ℂ} {P : Rt} {u : LS} :
    u ∈ U1 β P ↔ u ∈ Bdd (actL (gaugeR (betaT β) P)) := by
  rw [Sec5B.mem_U1_iff]
  have hpow : ∀ k : ℕ, (Sec5B.actR β P ^ k) u = (actL (gaugeR (betaT β) P) ^ k) u := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
      exact actR_eq_actL β P _
  simp only [hpow]
  rfl

/-- Order-preserving intertwiners transport `Bdd`. -/
theorem bdd_transport (Φ : LS →ₗ[ℂ] LS) (F G : LS →ₗ[ℂ] LS) (hΦ : ∀ v, Φ (F v) = G (Φ v))
    (hord : ∀ n v, Φ v ∈ ballLS n ↔ v ∈ ballLS n) (v : LS) :
    Φ v ∈ Bdd G ↔ v ∈ Bdd F := by
  have hpow : ∀ k : ℕ, Φ ((F ^ k) v) = (G ^ k) (Φ v) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Module.End.mul_apply, hΦ, ih, pow_succ', Module.End.mul_apply]
  constructor
  · rintro ⟨N, hN⟩; exact ⟨N, fun k => (hord N _).1 (by rw [hpow]; exact hN k)⟩
  · rintro ⟨N, hN⟩; exact ⟨N, fun k => by rw [← hpow]; exact (hord N _).2 (hN k)⟩

/-- Ball-preserving maps commuting with `F` preserve `Bdd F`. -/
theorem bdd_map (Φ : LS →ₗ[ℂ] LS) (F : LS →ₗ[ℂ] LS) (hΦ : ∀ v, Φ (F v) = F (Φ v))
    (hball : ∀ n v, v ∈ ballLS n → Φ v ∈ ballLS n) {v : LS} (hv : v ∈ Bdd F) : Φ v ∈ Bdd F := by
  obtain ⟨N, hN⟩ := hv
  have hpow : ∀ k : ℕ, Φ ((F ^ k) v) = (F ^ k) (Φ v) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Module.End.mul_apply, hΦ, ih]; rfl
  exact ⟨N, fun k => by rw [← hpow]; exact hball N _ (hN k)⟩

/-! ## Rotations and the projections `π_r` -/

/-- Keep the coefficients at `n ≡ r (mod e)`. -/
def piR (e : ℕ) (r : ℤ) : LS →ₗ[ℂ] LS where
  toFun u :=
    { coeff := fun n => if n % (e : ℤ) = r % e then u.coeff n else 0
      isPWO_support' := u.isPWO_support.mono (fun n hn => by
        simp only [Function.mem_support, ne_eq] at hn ⊢
        split_ifs at hn with h
        · exact hn
        · exact absurd rfl hn) }
  map_add' u v := by ext n; simp only [HahnSeries.coeff_add]; split_ifs <;> simp
  map_smul' c u := by ext n; simp only [HahnSeries.coeff_smul, RingHom.id_apply]; split_ifs <;> simp

theorem piR_coeff (e : ℕ) (r : ℤ) (u : LS) (n : ℤ) :
    (piR e r u).coeff n = if n % (e : ℤ) = r % e then u.coeff n else 0 := rfl

theorem piR_mem_ballLS (e : ℕ) (r : ℤ) {N : ℤ} {u : LS} (hu : u ∈ ballLS N) :
    piR e r u ∈ ballLS N := fun n hn => by rw [piR_coeff, hu n hn]; simp

/-- `π_r = (1/e) Σ_k ζ^{-kr} R_{ζ^k}`. -/
theorem piR_eq_sum {e : ℕ} (he : 0 < e) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ e) (r : ℤ) (u : LS) :
    piR e r u = ((e : ℂ)⁻¹) • ∑ k ∈ Finset.range e, (ζ ^ k) ^ (-r) • scaleLS (ζ ^ k) u := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero he.ne'
  ext n
  rw [piR_coeff, HahnSeries.coeff_smul, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, scaleLS_coeff, smul_eq_mul]
  have hsum : ∑ k ∈ Finset.range e, (ζ ^ k) ^ (-r) * ((ζ ^ k) ^ n * u.coeff n) =
      (∑ k ∈ Finset.range e, (ζ ^ (n - r)) ^ k) * u.coeff n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, ← zpow_add₀ (pow_ne_zero _ hζ0)]
    congr 1
    rw [← zpow_natCast (ζ ^ (n - r)), ← zpow_mul, ← zpow_natCast ζ k, ← zpow_mul]
    congr 1; ring
  rw [hsum]
  split_ifs with h
  · have h1 : ζ ^ (n - r) = 1 := by
      have : (e : ℤ) ∣ n - r := Int.ModEq.dvd h.symm
      obtain ⟨m, hm⟩ := this
      rw [hm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    rw [h1]; simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
    rw [mul_div_assoc, div_self (by exact_mod_cast he.ne'), mul_one]
  · have h1 : ζ ^ (n - r) ≠ 1 := by
      intro h1
      apply h
      have := (hζ.zpow_eq_one_iff_dvd (n - r)).1 h1
      exact (Int.ModEq.symm (Int.ModEq.symm ((Int.modEq_iff_dvd).2 (by
        obtain ⟨m, hm⟩ := this; exact ⟨-m, by linarith⟩))))
    have hpow : (ζ ^ (n - r)) ^ e = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    rw [geom_sum_eq h1, hpow, sub_self, zero_div, zero_mul, mul_zero]

/-- An operator fixed by all rotations `x ↦ ζ^k x` commutes with `π_r`. -/
theorem piR_actL {e : ℕ} (he : 0 < e) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ e) (r : ℤ) (A : Rt)
    (hA : ∀ k : ℕ, ∀ hk : ζ ^ k ≠ 0, rotR (ζ ^ k) hk A = A) (u : LS) :
    piR e r (actL A u) = actL A (piR e r u) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero he.ne'
  rw [piR_eq_sum he hζ, piR_eq_sum he hζ, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, scaleLS_actL (ζ ^ k) (pow_ne_zero _ hζ0) A
    (rot_inv_of_fixed _ _ (hA k (pow_ne_zero _ hζ0)))]

end DC1.H1C
