import DC1.Poisson.Defs

/-!
# Tools for B-0 and B-3: the Euler operator, constants, homogeneity of factors

`E F = ρ t ∂_t F + σ ξ ∂_ξ F` acts on the monomial `t^i ξ^j` by `ρ i + σ j`; so homogeneity of
weight `c` (integer weights `wz`) is `E F = c F`.
-/

noncomputable section

namespace DC1.Poisson

open MvPolynomial

variable (ρ σ : ℕ)

/-- Integer weights (so that `∂_t` lowers weight by `ρ` without truncation). -/
def wz : Fin 2 → ℤ := ![(ρ : ℤ), (σ : ℤ)]

theorem weight_wz (m : Fin 2 →₀ ℕ) : Finsupp.weight (wz ρ σ) m = ρ * m 0 + σ * m 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [wz, Fin.sum_univ_two, mul_comm]

theorem weight_wt (m : Fin 2 →₀ ℕ) : Finsupp.weight (wt ρ σ) m = ρ * m 0 + σ * m 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [wt, Fin.sum_univ_two, mul_comm]

theorem hom_wt_iff {F : Pol} {n : ℕ} :
    IsWeightedHomogeneous (wt ρ σ) F n ↔ IsWeightedHomogeneous (wz ρ σ) F (n : ℤ) := by
  unfold IsWeightedHomogeneous
  refine forall_congr' fun m => imp_congr_right fun _ => ?_
  rw [weight_wt, weight_wz]
  constructor
  · intro h; rw [← h]; push_cast; ring
  · intro h; exact_mod_cast h

/-- The Euler operator. -/
def E (F : Pol) : Pol := C (ρ : ℂ) * (X 0 * pderiv 0 F) + C (σ : ℂ) * (X 1 * pderiv 1 F)

theorem coeff_X_mul_pderiv (i : Fin 2) (F : Pol) (m : Fin 2 →₀ ℕ) :
    (X i * pderiv i F).coeff m = (m i : ℂ) * F.coeff m := by
  induction F using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [X_mul_pderiv_monomial, coeff_smul, coeff_monomial]
    split_ifs with h
    · subst h; simp [nsmul_eq_mul]
    · simp
  | add p q hp hq => simp [mul_add, hp, hq]

theorem coeff_E (F : Pol) (m : Fin 2 →₀ ℕ) :
    (E ρ σ F).coeff m = (((ρ * m 0 + σ * m 1 : ℤ)) : ℂ) * F.coeff m := by
  simp only [E, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X_mul_pderiv]
  push_cast; ring

theorem hom_iff_E {F : Pol} {c : ℤ} :
    IsWeightedHomogeneous (wz ρ σ) F c ↔ E ρ σ F = C (c : ℂ) * F := by
  constructor
  · intro h
    ext m
    rw [coeff_E, coeff_C_mul]
    by_cases hm : F.coeff m = 0
    · rw [hm]; simp
    · have := h hm
      rw [weight_wz] at this
      rw [this]
  · intro h m hm
    have := congrArg (fun G : Pol => G.coeff m) h
    simp only [coeff_E, coeff_C_mul] at this
    rw [weight_wz]
    exact_mod_cast mul_right_cancel₀ hm this

theorem E_mul (F G : Pol) : E ρ σ (F * G) = E ρ σ F * G + F * E ρ σ G := by
  simp only [E, Derivation.leibniz, smul_eq_mul]; ring

theorem E_pow_succ (F : Pol) (k : ℕ) :
    E ρ σ (F ^ (k + 1)) = C ((k + 1 : ℕ) : ℂ) * F ^ k * E ρ σ F := by
  simp only [E, pderiv_pow, Nat.add_sub_cancel]; push_cast
  simp only [map_add, map_natCast, map_one]; ring

/-- Both partial derivatives vanish ⇒ constant. -/
theorem eq_C_of_pderiv {F : Pol} (h0 : pderiv 0 F = 0) (h1 : pderiv 1 F = 0) :
    F = C (F.coeff 0) := by
  have key : ∀ (i : Fin 2) (m : Fin 2 →₀ ℕ), pderiv i F = 0 → F.coeff (m + Finsupp.single i 1) = 0 := by
    intro i m hi
    have := congrArg (fun G : Pol => G.coeff m) hi
    simp only [coeff_pderiv] at this
    rw [show (0 : Pol).coeff m = 0 from rfl] at this
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exfalso
      have h' : ((m i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m i)
      exact h' h
  ext s
  rw [coeff_C]
  split_ifs with hs
  · rw [hs]
  · have : ∃ i, s i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hs (Finsupp.ext fun i => by simp [hc i])
    obtain ⟨i, hi⟩ := this
    have hsplit : s = (s - Finsupp.single i 1) + Finsupp.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Finsupp.single_apply, Ne.symm hj]
    rw [hsplit]
    fin_cases i
    · exact key 0 _ h0
    · exact key 1 _ h1

/-- `F ∣ ∂_i F` ⇒ `∂_i F = 0`. -/
theorem pderiv_eq_zero_of_dvd {F : Pol} (i : Fin 2) (h : F ∣ pderiv i F) : pderiv i F = 0 := by
  by_contra hne
  have h1 := totalDegree_le_of_dvd_of_isDomain h hne
  have hlt : ∀ m ∈ (pderiv i F).support, (m.sum fun _ e => e) + 1 ≤ totalDegree F := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have hm' : m + Finsupp.single i 1 ∈ F.support :=
      mem_support_iff.mpr (left_ne_zero_of_mul hm)
    have := le_totalDegree hm'
    rwa [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index rfl] at this
  obtain ⟨m, hm⟩ := (MvPolynomial.ne_zero_iff).mp hne
  rw [← mem_support_iff] at hm
  have h2 : totalDegree (pderiv i F) + 1 ≤ totalDegree F := by
    have : totalDegree (pderiv i F) ≤ totalDegree F - 1 := by
      apply Finset.sup_le
      intro m hm
      have := hlt m hm
      omega
    have := hlt m hm
    omega
  omega

/-- Shorthand: homogeneous of integer weight `c`. -/
abbrev HZ (F : Pol) (c : ℤ) : Prop := IsWeightedHomogeneous (wz ρ σ) F c

theorem dvd_of_dvd_C_mul {p Y : Pol} {c : ℂ} (hc : c ≠ 0) (h : p ∣ C c * Y) : p ∣ Y := by
  have := h.mul_left (C c⁻¹)
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at this

theorem not_prime_C (c : ℂ) : ¬ Prime (C c : Pol) := by
  intro hp
  by_cases hc : c = 0
  · exact hp.ne_zero (by rw [hc, map_zero])
  · exact hp.not_isUnit ((isUnit_iff_ne_zero.mpr hc).map C)

/-- A prime dividing both its partial derivatives does not exist. -/
theorem prime_not_dvd_pderiv {p : Pol} (hp : Prime p) (h0 : p ∣ pderiv 0 p) (h1 : p ∣ pderiv 1 p) :
    False := by
  have e := eq_C_of_pderiv (pderiv_eq_zero_of_dvd 0 h0) (pderiv_eq_zero_of_dvd 1 h1)
  rw [e] at hp
  exact not_prime_C _ hp

theorem hom_quot {a h : Pol} {ca cN : ℤ} (ha0 : a ≠ 0) (ha : HZ ρ σ a ca) (hah : HZ ρ σ (a * h) cN) :
    HZ ρ σ h (cN - ca) := by
  rw [HZ, hom_iff_E] at *
  rw [E_mul, ha] at hah
  have : a * (E ρ σ h - C ((cN - ca : ℤ) : ℂ) * h) = 0 := by
    push_cast; simp only [map_sub]
    linear_combination hah
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' ha0
  · exact sub_eq_zero.mp h'

theorem totalDegree_E_le (F : Pol) : totalDegree (E ρ σ F) ≤ totalDegree F := by
  apply totalDegree_le_of_support_subset
  intro m hm
  rw [mem_support_iff, coeff_E] at hm
  exact mem_support_iff.mpr (right_ne_zero_of_mul hm)

theorem hom_of_E_eq_mul {p l : Pol} (hp0 : p ≠ 0) (h : E ρ σ p = l * p) : ∃ c : ℤ, HZ ρ σ p c := by
  have hl : l = C (l.coeff 0) := by
    by_cases hl0 : l = 0
    · rw [hl0]; simp
    have h1 := totalDegree_E_le ρ σ p
    rw [h, totalDegree_mul_of_isDomain hl0 hp0] at h1
    exact totalDegree_eq_zero_iff_eq_C.mp (by omega)
  obtain ⟨m, hm⟩ := (MvPolynomial.ne_zero_iff).mp hp0
  refine ⟨ρ * m 0 + σ * m 1, ?_⟩
  rw [HZ, hom_iff_E, h, hl]
  have hm' := congrArg (fun G : Pol => G.coeff m) h
  simp only [coeff_E] at hm'
  rw [hl, coeff_C_mul] at hm'
  have := mul_right_cancel₀ hm hm'
  rw [← this]

/-- A prime factor of a nonzero homogeneous polynomial is homogeneous. -/
theorem hom_of_prime_dvd {p u : Pol} {cu : ℤ} (hp : Prime p) (hu0 : u ≠ 0) (hu : HZ ρ σ u cu)
    (hpu : p ∣ u) : ∃ c : ℤ, HZ ρ σ p c := by
  obtain ⟨k, S, hpS, hkS⟩ := WfDvdMonoid.max_power_factor hu0 hp.irreducible
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    rcases k with _ | j
    · exact absurd (by rwa [hkS, pow_zero, one_mul] at hpu) hpS
    · exact ⟨j, rfl⟩
  rw [HZ, hom_iff_E, hkS, E_mul, E_pow_succ] at hu
  have hpj : p ^ j ≠ 0 := pow_ne_zero _ hp.ne_zero
  have key : p ^ j * (C ((j + 1 : ℕ) : ℂ) * E ρ σ p * S) =
      p ^ j * (p * (C (cu : ℂ) * S - E ρ σ S)) := by
    linear_combination hu
  have key' := mul_left_cancel₀ hpj key
  have hdvd : p ∣ C ((j + 1 : ℕ) : ℂ) * (E ρ σ p * S) := by
    rw [← mul_assoc, key']; exact dvd_mul_right _ _
  have hdvd' := dvd_of_dvd_C_mul (by exact_mod_cast Nat.succ_ne_zero j) hdvd
  rcases hp.dvd_or_dvd hdvd' with h | h
  · obtain ⟨l, hl⟩ := h
    exact hom_of_E_eq_mul ρ σ hp.ne_zero (by rw [hl, mul_comm])
  · exact absurd h hpS

/-- The Poisson bracket of homogeneous polynomials is homogeneous. -/
theorem hom_pb {a b : Pol} {na nb : ℤ} (ha : HZ ρ σ a na) (hb : HZ ρ σ b nb) :
    HZ ρ σ (pb a b) (na + nb - ρ - σ) := by
  have h0 : ∀ {F : Pol} {n : ℤ}, HZ ρ σ F n → HZ ρ σ (pderiv 0 F) (n - ρ) := fun hF =>
    hF.pderiv (by simp [wz])
  have h1 : ∀ {F : Pol} {n : ℤ}, HZ ρ σ F n → HZ ρ σ (pderiv 1 F) (n - σ) := fun hF =>
    hF.pderiv (by simp [wz])
  unfold pb
  refine IsWeightedHomogeneous.sub ?_ ?_
  · have := (h1 ha).mul (h0 hb)
    convert this using 1; ring
  · have := (h0 ha).mul (h1 hb)
    convert this using 1; ring

theorem pb_mul_right (f a b : Pol) : pb f (a * b) = pb f a * b + a * pb f b := by
  simp only [pb, Derivation.leibniz, smul_eq_mul]; ring

theorem pb_self (f : Pol) : pb f f = 0 := by
  simp only [pb]; ring

theorem pb_anti (f g : Pol) : pb f g = - pb g f := by
  simp only [pb]; ring

/-- `p · ∂(p^m) = m p^m ∂p`. -/
theorem mul_pderiv_pow (i : Fin 2) (p : Pol) (m : ℕ) :
    p * pderiv i (p ^ m) = C (m : ℂ) * p ^ m * pderiv i p := by
  rcases m with _ | m
  · simp
  · rw [pderiv_pow, Nat.add_sub_cancel]; simp only [map_natCast]; ring

/-- `p² {p^m F, p^a G} = p^{m+a+1} (p {F,G} + a G {F,p} + m F {p,G})`. -/
theorem pb_pow_mul (p F G : Pol) (m a : ℕ) :
    p ^ 2 * pb (p ^ m * F) (p ^ a * G) =
      p ^ (m + a + 1) * (p * pb F G + C (a : ℂ) * G * pb F p + C (m : ℂ) * F * pb p G) := by
  have e : ∀ (i : Fin 2) (n : ℕ) (H : Pol),
      p * pderiv i (p ^ n * H) = p ^ n * (C (n : ℂ) * pderiv i p * H + p * pderiv i H) := by
    intro i n H
    have := mul_pderiv_pow i p n
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination H * this
  have : p ^ 2 * pb (p ^ m * F) (p ^ a * G) =
      (p * pderiv 1 (p ^ m * F)) * (p * pderiv 0 (p ^ a * G)) -
        (p * pderiv 0 (p ^ m * F)) * (p * pderiv 1 (p ^ a * G)) := by
    simp only [pb]; ring
  rw [this, e, e, e, e]
  simp only [pb]
  ring

/-- **The Euler trick** (replaces the geometry of the curve `p = 0` in the paper's proof of B-3):
`p` prime and homogeneous, `A, B` homogeneous and prime to `p`,
`p ∣ a A {p,B} - b B {p,A}` ⇒ `a v(B) = b v(A)`. -/
theorem euler_trick {p A B : Pol} (hp : Prime p) {P vA vB : ℤ} (hP : HZ ρ σ p P)
    (hA : HZ ρ σ A vA) (hB : HZ ρ σ B vB) (hpA : ¬ p ∣ A) (hpB : ¬ p ∣ B) (a b : ℤ)
    (h : p ∣ C (a : ℂ) * A * pb p B - C (b : ℂ) * B * pb p A) : a * vB = b * vA := by
  by_contra hne
  have hκ : ((a * vB - b * vA : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hne
  rw [HZ, hom_iff_E] at hP hA hB
  obtain ⟨z, hz⟩ := h
  simp only [E] at hP hA hB
  simp only [pb] at hz
  have hC : (C ((a * vB - b * vA : ℤ) : ℂ) : Pol) = C (a : ℂ) * C (vB : ℂ) - C (b : ℂ) * C (vA : ℂ) := by
    push_cast; simp only [map_sub, map_mul]
  have k1 : pderiv 1 p * (C ((a * vB - b * vA : ℤ) : ℂ) * A * B) =
      p * (C (ρ : ℂ) * X 0 * z + C (P : ℂ) *
        (C (a : ℂ) * A * pderiv 1 B - C (b : ℂ) * B * pderiv 1 A)) := by
    rw [hC]
    linear_combination (-(pderiv 1 p * C (a : ℂ) * A)) * hB + (pderiv 1 p * C (b : ℂ) * B) * hA +
      (C (ρ : ℂ) * X 0) * hz + (C (a : ℂ) * A * pderiv 1 B - C (b : ℂ) * B * pderiv 1 A) * hP
  have k0 : pderiv 0 p * (C ((a * vB - b * vA : ℤ) : ℂ) * A * B) =
      p * (-(C (σ : ℂ) * X 1 * z) + C (P : ℂ) *
        (C (a : ℂ) * A * pderiv 0 B - C (b : ℂ) * B * pderiv 0 A)) := by
    rw [hC]
    linear_combination (-(pderiv 0 p * C (a : ℂ) * A)) * hB + (pderiv 0 p * C (b : ℂ) * B) * hA -
      (C (σ : ℂ) * X 1) * hz + (C (a : ℂ) * A * pderiv 0 B - C (b : ℂ) * B * pderiv 0 A) * hP
  have red : ∀ D : Pol, p ∣ D * (C ((a * vB - b * vA : ℤ) : ℂ) * A * B) → p ∣ D := by
    intro D hD
    rw [mul_comm D, mul_assoc, mul_assoc] at hD
    have hD' := dvd_of_dvd_C_mul hκ hD
    rcases hp.dvd_or_dvd hD' with h1 | h1
    · exact absurd h1 hpA
    rcases hp.dvd_or_dvd h1 with h2 | h2
    · exact absurd h2 hpB
    · exact h2
  exact prime_not_dvd_pderiv hp (red _ ⟨_, k0⟩) (red _ ⟨_, k1⟩)

end DC1.Poisson
