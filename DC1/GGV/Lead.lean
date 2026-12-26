import DC1.GGV.PBWExp

/-!
# Auxiliary facts on leading forms in `ℂ(t)[∂]`

* `vR_le_of_bnd`, `ℓR_eq_of_symbK`: a nonzero weight-`m` part with all weights `≤ m` is the leading
  form, and the weight is exactly `m`;
* `bnd_comm`: `[L,M]` has all weights `≤ v(L)+v(M)−ρ−σ`;
* `symbK_C_mul`, `bnd_C_mul`: compatibility with scalars `c ∈ ℂ`.
-/

noncomputable section

namespace DC1.GGV

open Polynomial DC1.Found DC1.Poisson AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity

variable {ρ σ : ℕ}

theorem vR_le_of_bnd {L : Rt} (hL : L ≠ 0) {m : ℤ} (h : Bnd (ρ := ρ) (σ := σ) m (coeffs L)) :
    vR ρ σ L ≤ m := by
  obtain ⟨n, hn, hv, -⟩ := exists_top (ρ := ρ) (σ := σ) hL
  rcases h n with h0 | h1
  · exact absurd h0 (mem_support_iff.mp hn)
  · omega

theorem coeffs_zero' : coeffs (0 : Rt) = 0 := map_zero (normalFormAddEquiv oreD).symm

theorem coeffs_add' (L M : Rt) : coeffs (L + M) = coeffs L + coeffs M :=
  map_add (normalFormAddEquiv oreD).symm L M

theorem coeffs_eq_zero {L : Rt} (h : coeffs L = 0) : L = 0 :=
  (normalFormAddEquiv oreD).symm.injective (h.trans coeffs_zero'.symm)

theorem ℓR_eq_of_symbK (hρ : 1 ≤ ρ) {L : Rt} {m : ℤ} (h : Bnd (ρ := ρ) (σ := σ) m (coeffs L))
    (hs : symbK ρ σ m (coeffs L) ≠ 0) :
    L ≠ 0 ∧ vR ρ σ L = m ∧ ℓR ρ σ L = symbK ρ σ m (coeffs L) := by
  have hL : L ≠ 0 := by
    rintro rfl; rw [coeffs_zero', symbK_zero hρ] at hs; exact hs rfl
  have hle := vR_le_of_bnd hL h
  have hv : vR ρ σ L = m := by
    by_contra hne
    exact hs (symbK_eq_zero_of_lt hρ (bnd_mono (bnd_vR L) (by omega)))
  exact ⟨hL, hv, by rw [ℓR, hv]⟩

theorem bnd_comm (L M : Rt) :
    Bnd (ρ := ρ) (σ := σ) (vR ρ σ L + vR ρ σ M - (ρ + σ)) (coeffs (L * M - M * L)) := by
  have hP : Bnd (ρ := ρ) (σ := σ) (vR ρ σ L) (coeffs L) := bnd_vR L
  have hQ : Bnd (ρ := ρ) (σ := σ) (vR ρ σ M) (coeffs M) := bnd_vR M
  have hdec : coeffs (L * M - M * L) = corr (coeffs L) (coeffs M) - corr (coeffs M) (coeffs L) := by
    rw [coeffs_sub, coeffs_mul_decomp, coeffs_mul_decomp, mul_comm (coeffs M)]; ring
  have hc2 := bnd_corr hQ hP
  rw [show vR ρ σ M + vR ρ σ L - (ρ + σ) = vR ρ σ L + vR ρ σ M - (ρ + σ) by ring] at hc2
  rw [hdec, sub_eq_add_neg]
  exact bnd_add (bnd_corr hP hQ) (bnd_neg hc2)

theorem bnd_C (a : ℂ) : Bnd (ρ := ρ) (σ := σ) 0 (C (algebraMap ℂ Kt a)) := fun N => by
  rw [coeff_C]
  split_ifs with h
  · subst h; right; rw [intDeg_algebraMap_C]; simp
  · exact Or.inl rfl

theorem symbK_C (hρ : 1 ≤ ρ) (a : ℂ) :
    symbK ρ σ 0 (C (algebraMap ℂ Kt a)) = C (algebraMap ℂ Kt a) := by
  ext j
  rw [coeff_symbK hρ, coeff_C]
  split_ifs with h
  · subst h
    rw [symbCoeff_of hρ (k := 0) (by simp), topC_C, tpow, zpow_zero, mul_one]
  · exact symbCoeff_zero hρ _ _

theorem symbK_C_mul (hρ : 1 ≤ ρ) {m : ℤ} {f : Kt[X]} (hf : Bnd (ρ := ρ) (σ := σ) m f) (a : ℂ) :
    symbK ρ σ m (C (algebraMap ℂ Kt a) * f) = C (algebraMap ℂ Kt a) * symbK ρ σ m f := by
  have := symbK_mul hρ (bnd_C (σ := σ) a) hf
  rwa [zero_add, symbK_C hρ] at this

theorem bnd_C_mul {m : ℤ} {f : Kt[X]} (hf : Bnd (ρ := ρ) (σ := σ) m f) (a : ℂ) :
    Bnd (ρ := ρ) (σ := σ) m (C (algebraMap ℂ Kt a) * f) := by
  have := bnd_mul (bnd_C (ρ := ρ) (σ := σ) a) hf
  rwa [zero_add] at this

theorem smul_eq_C_mul' (a : ℂ) (f : Kt[X]) : a • f = C (algebraMap ℂ Kt a) * f := by
  rw [Algebra.smul_def]; rfl

end DC1.GGV
