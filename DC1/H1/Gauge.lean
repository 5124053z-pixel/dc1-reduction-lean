import DC1.H1.GaugeAPI
import DC1.H1D.Gauge1
import DC1.H1D.Gauge2
import DC1.H1D.Gauge3
import DC1.H1D.Gauge4

/-!
# The one-root gauge (Lemma `C:lem:gauge`), assembled

`onerootdesc_gauge'` proves the statement of `DC1.onerootdesc_gauge` from the normal form, the
hand-off statements of `GaugeAPI` (G1–G4) and an additive Hilbert 90 for `μ ↦ μ - χ' · μ ∘ χ`.
-/

noncomputable section

namespace DC1.H1Skew

open DC1 Polynomial
open DC1.HalfInt (Ψ Dinf)

/-! ## Additive Hilbert 90 -/

/-- If `S^e = 1` and `Σ_{k<e} S^k ν = 0`, then `ν = μ - S μ` for some `μ`. -/
theorem additive_h90 {V : Type*} [AddCommGroup V] [Module ℂ V] (S : Module.End ℂ V) {e : ℕ}
    (he : 0 < e) (hSe : S ^ e = 1) (ν : V) (htr : ∑ k ∈ Finset.range e, (S ^ k) ν = 0) :
    ∃ μ : V, μ - S μ = ν := by
  set A := ∑ k ∈ Finset.range e, (k : ℂ) • (S ^ k) ν
  refine ⟨-((e : ℂ)⁻¹ • A), ?_⟩
  have hSA : S A = A + (e : ℂ) • ν := by
    have h1 : S A = ∑ k ∈ Finset.range e, (k : ℂ) • (S ^ (k + 1)) ν := by
      simp only [A, map_sum, map_smul, ← Module.End.mul_apply, ← pow_succ']
    have h2 : ∑ k ∈ Finset.range e, (k : ℂ) • (S ^ (k + 1)) ν =
        ∑ k ∈ Finset.range e, ((k + 1 : ℕ) : ℂ) • (S ^ (k + 1)) ν -
          ∑ k ∈ Finset.range e, (S ^ (k + 1)) ν := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by push_cast; rw [add_smul, one_smul, add_sub_cancel_right]
    have h3 : ∑ k ∈ Finset.range e, ((k + 1 : ℕ) : ℂ) • (S ^ (k + 1)) ν = A + (e : ℂ) • ν := by
      have := Finset.sum_range_succ' (fun k => (k : ℂ) • (S ^ k) ν) e
      rw [Finset.sum_range_succ, hSe] at this
      simp only [Nat.cast_zero, zero_smul, add_zero, Module.End.one_apply] at this
      exact this.symm
    have h4 : ∑ k ∈ Finset.range e, (S ^ (k + 1)) ν = 0 := by
      have := Finset.sum_range_succ' (fun k => (S ^ k) ν) e
      rw [Finset.sum_range_succ, hSe, htr] at this
      simp only [pow_zero, Module.End.one_apply] at this
      have h5 : (0 : V) + ν = ∑ k ∈ Finset.range e, (S ^ (k + 1)) ν + ν := by
        rw [this]
      exact (add_right_cancel h5).symm
    rw [h1, h2, h3, h4, sub_zero]
  have he0 : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  rw [map_neg, map_smul, hSA, smul_add, smul_smul, inv_mul_cancel₀ he0, one_smul]
  abel

/-! ## Iterates of `ρ` -/

theorem rhoK_iter_X (ζ c : ℂ) (hζ0 : ζ ≠ 0) (i : ℕ) :
    (rhoK ζ c hζ0)^[i] (algebraMap ℂ[X] Kt X) =
      algebraMap ℂ[X] Kt (C (ζ⁻¹ ^ i) * X + C (c - ζ⁻¹ ^ i * c)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, rhoK, affK_algebraMap]
    congr 1
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [pow_succ]
    simp only [C_mul, C_sub, C_add]
    ring

theorem rhoK_iter_e {e : ℕ} (ζ c : ℂ) (hζ : IsPrimitiveRoot ζ e) (hζ0 : ζ ≠ 0) (f : Kt) :
    (rhoK ζ c hζ0)^[e] f = f := by
  have h : ((rhoK ζ c hζ0 : Kt →ₐ[ℂ] Kt) ^ e) = AlgHom.id ℂ Kt := by
    apply Kt_algHom_ext
    rw [AlgHom.coe_pow, AlgEquiv.coe_toAlgHom, rhoK_iter_X, inv_pow, hζ.pow_eq_one, inv_one]
    simp
  have := congrArg (fun φ : Kt →ₐ[ℂ] Kt => φ f) h
  simpa [AlgHom.coe_pow] using this

/-- The twisted operator `S μ = χ' · μ ∘ χ = ζ⁻¹ ρ(μ)`. -/
def twistS (ζ c : ℂ) (hζ0 : ζ ≠ 0) : Module.End ℂ Kt :=
  ζ⁻¹ • (rhoK ζ c hζ0).toLinearEquiv.toLinearMap

theorem twistS_pow_apply (ζ c : ℂ) (hζ0 : ζ ≠ 0) (k : ℕ) (f : Kt) :
    (twistS ζ c hζ0 ^ k) f = (ζ⁻¹) ^ k • (rhoK ζ c hζ0)^[k] f := by
  rw [twistS, _root_.smul_pow, LinearMap.smul_apply, Module.End.pow_apply]
  rfl

theorem exists_mu {e : ℕ} (he : 0 < e) (ζ c : ℂ) (hζ : IsPrimitiveRoot ζ e) (hζ0 : ζ ≠ 0)
    (ν : Kt) (htr : ∑ i ∈ Finset.range e, (ζ⁻¹) ^ i • (rhoK ζ c hζ0)^[i] ν = 0) :
    ∃ μ : Kt, μ - ζ⁻¹ • rhoK ζ c hζ0 μ = ν := by
  have hSe : twistS ζ c hζ0 ^ e = 1 := by
    ext f
    rw [twistS_pow_apply, rhoK_iter_e ζ c hζ hζ0, inv_pow, hζ.pow_eq_one, inv_one, one_smul]
    rfl
  obtain ⟨μ, hμ⟩ := additive_h90 (twistS ζ c hζ0) he hSe ν (by simpa [twistS_pow_apply] using htr)
  exact ⟨μ, hμ⟩

theorem Ψ_smul_g (z : ℂ) (f : Kt) : Ψ (z • f) = z • Ψ f := by
  rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_eq,
    HalfInt.Ψ_poly, HalfInt.φinf, coe_eval₂RingHom, eval₂_C, HahnSeries.C_mul_eq_smul]

/-! ## One root -/

theorem one_root_form {σ : ℂ[X]} (hσ : σ ≠ 0) (hn : nRoots σ = 1) :
    ∃ c : ℂ, σ = C σ.leadingCoeff * (X - C c) ^ σ.natDegree := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hn
  refine ⟨c, ?_⟩
  have hrep : σ.roots = Multiset.replicate (Multiset.card σ.roots) c :=
    Multiset.eq_replicate.2 ⟨rfl, fun r hr => by
      have : r ∈ σ.roots.toFinset := Multiset.mem_toFinset.2 hr
      rw [hc] at this; exact Finset.mem_singleton.1 this⟩
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := σ)
    IsAlgClosed.card_roots_eq_natDegree]
  rw [hrep, Multiset.map_replicate, Multiset.prod_replicate, IsAlgClosed.card_roots_eq_natDegree]

/-- **D1** (`DC1.onerootdesc_gauge`), from the normal form and `GaugeAPI`. -/
theorem onerootdesc_gauge' (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (X : XSide y a b a' b') (hη : Heta X.phiHat e) (hn : nRoots X.σ = 1) :
    ∃ (c σ₀ ζ : ℂ) (μ : Kt), X.σ = C σ₀ * (Polynomial.X - C c) ^ b ∧ GaugeInv X e c ζ μ := by
  obtain ⟨-, Pt, Qt, -, -, -, -, ha0, hab, -, -, -, -, he2, -⟩ := id hy
  obtain ⟨ζ, hζ, hζ0, m, h, hm, hT, hV, hsym⟩ := H1NF.normal_form_symbol y a b a' b' e hy X hη
  have hσ0 : X.σ ≠ 0 := by
    intro h0; have := X.degσ; rw [h0, natDegree_zero] at this; omega
  obtain ⟨c, hc⟩ := one_root_form hσ0 hn
  rw [X.degσ] at hc
  set σ₀ := X.σ.leadingCoeff
  have hσ₀ : σ₀ ≠ 0 := leadingCoeff_ne_zero.2 hσ0
  have hζab : ζ ^ a = ζ ^ b := by
    obtain ⟨k, hk⟩ := xside_e_dvd_w hy X hab
    rw [show b = a + (b - a) by omega, pow_add, hk, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  rw [hc] at hsym
  have hh := symbol_one_root' ζ hζ0 a b (by omega) hζab σ₀ c hσ₀ h hsym
  subst hh
  obtain ⟨ν, hν⟩ := mu_rational' ζ hζ0 m hm ((ζ - 1) * c) X.T a ha0 X.ordT hT
  have htr := trace_mu_zero' ζ hζ hζ0 m hm c ν hν X.T a ha0 X.ordT hT
  obtain ⟨μ, hμ⟩ := exists_mu (by omega) ζ c hζ hζ0 ν htr
  have hμ' : Ψ μ - ζ⁻¹ • Ψ (rhoK ζ c hζ0 μ) = Dinf (psLS m) * (psLS m)⁻¹ := by
    rw [← Ψ_smul_g, ← map_sub, hμ, hν]
  exact ⟨c, σ₀, ζ, μ, hc, hζ, hζ0, rotInv_of_comm' ζ hζ0 m hm c μ hμ' X.T hT,
    rotInv_of_comm' ζ hζ0 m hm c μ hμ' X.V hV⟩

end DC1.H1Skew
