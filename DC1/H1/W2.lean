import DC1.H1.NFsteps

/-!
# (W2) in `𝒮_x` and the construction of the normal form
-/

noncomputable section

namespace DC1.H1Skew

open Polynomial

theorem cf_ofLS_mul_dX_pow (c : LaurentSeries ℂ) (j : ℕ) (k : ℤ) :
    cf (ofLS c * dX ^ j) k = algebraMap ℂ[X] Kt (C (c.coeff (k - j)) * pj j) := by
  rw [dX_pow, cf_mul_mono, cf_ofLS, τ_algebraMap, map_mul, IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt,
    Polynomial.algebraMap_eq]

theorem isPolyS_ofLS_mul_dX_pow (c : LaurentSeries ℂ) (j : ℕ) : IsPolyS (ofLS c * dX ^ j) :=
  fun k => ⟨_, cf_ofLS_mul_dX_pow c j k⟩

theorem isPolyS_subst (m h : PowerSeries ℂ) : IsPolyS (subst m h) := fun k => by
  rw [cf_subst]
  refine ⟨∑ n ∈ Finset.range (k.toNat + 1), C ((n.factorial : ℂ)⁻¹) *
    (C ((psLS m * psLS h ^ n).coeff (k - n)) * pj n), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [substTerm, cf_smul, ← map_pow, ← map_mul, cf_ofLS_mul_dX_pow, map_mul, Algebra.smul_def,
    IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_eq, map_mul, map_mul]

set_option maxHeartbeats 800000 in
/-- **Proposition `C:prop:W2`, inductive step** (in `𝒮_x`): with `Ω = (1 + Ξ) Π`, `Ξ` polynomial of
lowest shift `≥ k`, `T Ω = Ω G`, `T`, `G` of lowest part `x^w φ̂(θ)` (`deg φ̂ = a ≥ 1`) and
`T - Π G Π⁻¹` of `θ`-degree `≤ a` in every shift, the shift-`k` part of `Ξ` is `αθ + β`. -/
theorem W2_step_S {Ω P T G : SX} {a w : ℕ} {φ : ℂ[X]} (k : ℕ) (hk : 1 ≤ k) (hφ : φ.natDegree = a)
    (ha : 1 ≤ a) (hP : Low (P - 1) 1) (hΞl : Low (Ω * P⁻¹ - 1) k) (hΞp : IsPolyS (Ω * P⁻¹ - 1))
    (hTG : T * Ω = Ω * G) (hTl : Low T (-(w : ℤ))) (hT0 : cf T (-(w : ℤ)) = algebraMap ℂ[X] Kt φ)
    (hGl : Low G (-(w : ℤ))) (hG0 : cf G (-(w : ℤ)) = algebraMap ℂ[X] Kt φ)
    (hdeg : ∀ j, ∃ p : ℂ[X], p.natDegree ≤ a ∧ cf (T - P * G * P⁻¹) j = algebraMap ℂ[X] Kt p) :
    ∃ α β : ℂ, cf (Ω * P⁻¹ - 1) k = algebraMap ℂ[X] Kt (C α * X + C β) := by
  set Ξ := Ω * P⁻¹ - 1
  set T' := P * G * P⁻¹
  obtain ⟨hPl, hP0⟩ := low_of_one_add hP
  obtain ⟨hPil, hPi0⟩ := low_of_one_add (inv_low hP)
  have hPne : P ≠ 0 := by rintro rfl; rw [cf_zero] at hP0; exact zero_ne_one hP0
  obtain ⟨hT'l, hT'0⟩ := conj_low hPl hP0 hPil hPi0 hGl
  rw [hG0] at hT'0
  have hrel : T - T' = Ξ * T' - T * Ξ := by
    have h1 : T * (1 + Ξ) = (1 + Ξ) * T' := by
      simp only [Ξ, T', add_sub_cancel]
      calc T * (Ω * P⁻¹) = (T * Ω) * P⁻¹ := by noncomm_ring
        _ = Ω * G * P⁻¹ := by rw [hTG]
        _ = Ω * (P⁻¹ * P) * G * P⁻¹ := by rw [inv_mul_cancel₀ hPne, mul_one]
        _ = _ := by noncomm_ring
    have : T - T' = (1 + Ξ) * T' - T' - (T * (1 + Ξ) - T) := by rw [h1]; abel
    rw [this]; noncomm_ring
  obtain ⟨n, hn⟩ := hΞp k
  obtain ⟨p, hpdeg, hp⟩ := hdeg (k - w)
  have hk1 : cf (Ξ * T') (k - w) = τ (-(w : ℤ)) (cf Ξ k) * algebraMap ℂ[X] Kt φ := by
    rw [cf_mul_window hΞl hT'l {-(w : ℤ)} (fun j h1 h2 => by rw [Finset.mem_singleton]; omega),
      Finset.sum_singleton, term, show (k : ℤ) - w - -(w : ℤ) = k by ring, hT'0]
  have hk2 : cf (T * Ξ) (k - w) = τ k (algebraMap ℂ[X] Kt φ) * cf Ξ k := by
    rw [cf_mul_window hTl hΞl {(k : ℤ)} (fun j h1 h2 => by rw [Finset.mem_singleton]; omega),
      Finset.sum_singleton, term, show (k : ℤ) - w - k = -(w : ℤ) by ring, hT0]
  have heq : algebraMap ℂ[X] Kt p = algebraMap ℂ[X] Kt
      (-(φ.comp (X - C (k : ℂ)) * n - n.comp (X + C (w : ℂ)) * φ)) := by
    rw [← hp, hrel, cf_sub, hk1, hk2, hn, τ_alg_sub, τ_alg_sub]
    simp only [map_neg, map_sub, map_mul, Int.cast_neg, Int.cast_natCast, C_neg, sub_neg_eq_add]
    ring
  have hpe := IsFractionRing.injective ℂ[X] Kt heq
  by_cases hn0 : n = 0
  · exact ⟨0, 0, by rw [hn, hn0]; simp⟩
  have hd := H1W.W2_degree φ n k w hk (by omega) hn0 (by rw [← natDegree_neg, ← hpe, hφ]; exact hpdeg)
  exact ⟨n.coeff 1, n.coeff 0, by rw [hn, ← eq_X_add_C_of_natDegree_le_one hd]⟩

/-- The `W2` step in the form needed by `subst_limit`. -/
theorem W2_hstep {Ω T G : SX} {a w : ℕ} {φ : ℂ[X]} (hφ : φ.natDegree = a) (ha : 1 ≤ a)
    (hΩp : IsPolyS Ω) (hTG : T * Ω = Ω * G) (hTl : Low T (-(w : ℤ)))
    (hT0 : cf T (-(w : ℤ)) = algebraMap ℂ[X] Kt φ)
    (hGl : Low G (-(w : ℤ))) (hG0 : cf G (-(w : ℤ)) = algebraMap ℂ[X] Kt φ)
    (hdeg : ∀ m h : PowerSeries ℂ, PowerSeries.constantCoeff m = 1 → ∀ j, ∃ p : ℂ[X],
      p.natDegree ≤ a ∧ cf (T - subst m h * G * (subst m h)⁻¹) j = algebraMap ℂ[X] Kt p)
    (k : ℕ) (m h : PowerSeries ℂ) (hm : PowerSeries.constantCoeff m = 1)
    (hlow : Low (Ω - subst m h) (k + 1)) :
    ∃ αβ : ℂ × ℂ, Low (Ω - subst (pertM m (k + 1) αβ.2) (pertH h (k + 1) αβ.1)) (k + 2) := by
  set P := subst m h with hPdef
  have hP : Low (P - 1) 1 := low_subst_sub_one m h hm
  obtain ⟨hPl, hP0⟩ := low_of_one_add hP
  obtain ⟨hPil, hPi0⟩ := low_of_one_add (inv_low hP)
  have hPne : P ≠ 0 := by rintro hz; rw [hz, cf_zero] at hP0; exact zero_ne_one hP0
  have hΞ : Ω * P⁻¹ - 1 = (Ω - P) * P⁻¹ := by rw [sub_mul, mul_inv_cancel₀ hPne]
  have hΞl : Low (Ω * P⁻¹ - 1) (k + 1) := by rw [hΞ]; simpa using hlow.mul hPil
  have hPp : IsPolyS P := isPolyS_subst m h
  have hΞp : IsPolyS (Ω * P⁻¹ - 1) := by
    refine (hΩp.mul ?_).sub isPolyS_one
    have : P = 1 + (P - 1) := by abel
    rw [this]; exact IsPolyS.inv_one_add hP (hPp.sub isPolyS_one)
  obtain ⟨α, β, hαβ⟩ := W2_step_S (k + 1) (by omega) hφ ha hP (by exact_mod_cast hΞl) hΞp hTG hTl
    hT0 hGl hG0 (hdeg m h hm)
  refine ⟨(α, β), ?_⟩
  have hpert := subst_perturb m h hm (k := k + 1) (by omega) α β
  have hdiff : Low (Ω * P⁻¹ - 1 - firstOrd (k + 1) α β) (k + 2) := by
    intro j hj
    rw [cf_sub, firstOrd, cf_mono]
    by_cases hjk : j = k + 1
    · rw [if_pos (by rw [hjk]; push_cast; ring), hjk]
      exact_mod_cast (sub_eq_zero.2 hαβ)
    · rw [if_neg (by push_cast; omega), sub_zero]; exact hΞl j (by omega)
  have h3 : Ω - (1 + firstOrd (k + 1) α β) * P = (Ω * P⁻¹ - 1 - firstOrd (k + 1) α β) * P := by
    rw [sub_mul, sub_mul, mul_assoc, inv_mul_cancel₀ hPne, mul_one, add_mul, one_mul]; abel
  have h4 : Low (Ω - (1 + firstOrd (k + 1) α β) * P) (k + 2) := by
    rw [h3]; simpa using hdiff.mul hPl
  have h5 := h4.add hpert.neg
  push_cast at h5 ⊢
  convert h5 using 1; abel

end DC1.H1Skew
