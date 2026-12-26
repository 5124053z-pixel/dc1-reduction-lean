import DC1.H1B.Descent

/-!
# N6 `zfun_root_trivial'`: `z = G^ℓ/ρ` has no `d`-th root in `ℂ(x)` for `d ≥ 2`

Root multiplicities: from `s = p/q`, `p^d ρ = G^ℓ q^d`, so `d ∣ ℓ m_c(G) - m_c(ρ)` at every `c`.
At the simple root `g₀` of `G` off `σ` this gives `d ∣ ℓ`; at the roots of `σ = c₀ ρ^k` it gives
`d ∣ m_c(ρ)`, hence `dk ∣ gcd(a, M_c) = k`.
-/

noncomputable section

namespace DC1.H1F

open DC1 DC1.H1B DC1.H1Poly Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

theorem rootMultiplicity_pow' {p : ℂ[X]} (hp : p ≠ 0) (c : ℂ) (n : ℕ) :
    rootMultiplicity c (p ^ n) = n * rootMultiplicity c p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih]; ring

theorem zfun_root_trivial' {σ G : ℂ[X]} {a : ℕ} (ha : a ≠ 0) (hσ : σ ≠ 0) (hG : LemGEq σ G a)
    {g₀ : ℂ} (hg : G.IsRoot g₀) (hσg : ¬σ.IsRoot g₀) {d : ℕ} (hd : 0 < d) {s : Kt}
    (hs : s ^ d = zfun G σ a) : d = 1 := by
  have ha' : 0 < a := Nat.pos_of_ne_zero ha
  have hG0 : G ≠ 0 := G_ne_zero' ha' hσ hG
  have hρ0 : rho σ a ≠ 0 := rho_ne_zero
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) s
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hιq : ι q ≠ 0 := Found.algebraMap_ne_zero hq0
  have hιρ : ι (rho σ a) ≠ 0 := Found.algebraMap_ne_zero hρ0
  have heq : p ^ d * rho σ a = G ^ ell σ a * q ^ d := by
    apply IsFractionRing.injective ℂ[X] Kt
    rw [zfun, div_pow, div_eq_div_iff (pow_ne_zero _ hιq) hιρ] at hs
    simp only [map_mul, map_pow]
    rw [hs]
  have hR0 : G ^ ell σ a * q ^ d ≠ 0 := mul_ne_zero (pow_ne_zero _ hG0) (pow_ne_zero _ hq0)
  have hp0 : p ≠ 0 := by
    rintro rfl; rw [zero_pow hd.ne', zero_mul] at heq; exact hR0 heq.symm
  -- multiplicities
  have hmult : ∀ c : ℂ, (d : ℤ) ∣ (ell σ a : ℤ) * rootMultiplicity c G - rootMultiplicity c (rho σ a) := by
    intro c
    have h := congrArg (rootMultiplicity c) heq
    rw [rootMultiplicity_mul (heq ▸ hR0), rootMultiplicity_mul hR0, rootMultiplicity_pow' hp0,
      rootMultiplicity_pow' hG0, rootMultiplicity_pow' hq0] at h
    refine ⟨(rootMultiplicity c p : ℤ) - rootMultiplicity c q, ?_⟩
    have h' : ((d * rootMultiplicity c p + rootMultiplicity c (rho σ a) : ℕ) : ℤ) =
        ((ell σ a * rootMultiplicity c G + d * rootMultiplicity c q : ℕ) : ℤ) := by rw [h]
    push_cast at h'
    linarith
  -- at `g₀`
  have hdℓ : d ∣ ell σ a := by
    have h1 := hmult g₀
    have hmG : rootMultiplicity g₀ G = 1 := le_antisymm (G_simple_root ha hσ hG hG0 g₀)
      ((rootMultiplicity_pos hG0).mpr hg)
    have hmρ : rootMultiplicity g₀ (rho σ a) = 0 :=
      rootMultiplicity_eq_zero (fun h => rho_eval_ne_zero (a := a) hσg h)
    rw [hmG, hmρ] at h1
    exact Int.natCast_dvd_natCast.mp (by simpa using h1)
  -- at the roots of `σ`
  have hσe := sigma_eq (a := a) hσ
  have hlc : σ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hσ
  have hdk : d * kk σ a ∣ kk σ a := by
    apply Nat.dvd_gcd
    · have h := Nat.mul_dvd_mul_left (kk σ a) hdℓ
      rwa [kk_mul_ell, mul_comm] at h
    · apply Finset.dvd_gcd
      intro c _
      have hMc : rootMultiplicity c σ = kk σ a * rootMultiplicity c (rho σ a) := by
        conv_lhs => rw [hσe]
        rw [rootMultiplicity_mul (hσe ▸ hσ), rootMultiplicity_C, zero_add,
          rootMultiplicity_pow' hρ0]
      rw [hMc, mul_comm d]
      apply Nat.mul_dvd_mul_left
      have h1 := hmult c
      have h2 : (d : ℤ) ∣ (ell σ a : ℤ) * rootMultiplicity c G := by
        exact Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hdℓ) _
      have h3 := (Int.dvd_iff_dvd_of_dvd_sub h1).mp h2
      exact Int.natCast_dvd_natCast.mp h3
  have hk := kk_pos (σ := σ) ha'
  have := Nat.le_of_dvd hk hdk
  have : d ≤ 1 := by
    by_contra h; push Not at h
    have : 2 * kk σ a ≤ d * kk σ a := Nat.mul_le_mul_right _ h
    omega
  omega

end DC1.H1F
