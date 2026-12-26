import Mathlib

/-!
# GGVB: faces of a finite set (replacement of GGV Lemma 6.7 / Prop. 6.9 in direction `(−1,1)`)

Preparatory version of `face_step` (`DC1/GGV/PLAN.md` §F); to be matched to the statement
handed over in `DC1/GGV/PLAN.md` ("Handed to GGVB").
-/

set_option maxHeartbeats 400000

namespace DC1.GGVB

/-- `face_step`: `q = (a,b)` the unique maximiser of `i+j` on finite `T`, and a point of `T`
with `j > b`: some direction `(ρ,σ)`, `1 ≤ ρ < σ`, has a face through `q` and another point,
and all its maximisers have `j ≥ b`. -/
theorem face_step_aux (T : Finset (ℤ × ℤ)) {a b : ℤ} (hq : (a, b) ∈ T)
    (huniq : ∀ p ∈ T, p ≠ (a, b) → p.1 + p.2 < a + b) {p : ℤ × ℤ} (hp : p ∈ T) (hpb : b < p.2) :
    ∃ ρ σ : ℤ, 1 ≤ ρ ∧ ρ < σ ∧ (∀ m ∈ T, ρ * m.1 + σ * m.2 ≤ ρ * a + σ * b) ∧
      (∃ p' ∈ T, p' ≠ (a, b) ∧ ρ * p'.1 + σ * p'.2 = ρ * a + σ * b) ∧
      (∀ m ∈ T, ρ * m.1 + σ * m.2 = ρ * a + σ * b → b ≤ m.2) := by
  set S := T.filter (fun m => b < m.2) with hS
  have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp, hpb⟩
  obtain ⟨r, hrS, hrmin⟩ := S.exists_min_image (fun m => ((a - m.1 : ℤ) : ℚ) / ((m.2 - b : ℤ) : ℚ))
    ⟨p, hpS⟩
  obtain ⟨hrT, hrb⟩ := Finset.mem_filter.mp hrS
  have hrq : r ≠ (a, b) := fun h => by rw [h] at hrb; exact lt_irrefl _ hrb
  have hr1 := huniq r hrT hrq
  refine ⟨r.2 - b, a - r.1, by omega, by omega, ?_, ⟨r, hrT, hrq, by ring⟩, ?_⟩
  · intro m hm
    by_cases hmb : b < m.2
    · have := hrmin m (Finset.mem_filter.mpr ⟨hm, hmb⟩)
      have h1 : (0 : ℚ) < ((r.2 - b : ℤ) : ℚ) := by exact_mod_cast (by omega : (0 : ℤ) < r.2 - b)
      have h2 : (0 : ℚ) < ((m.2 - b : ℤ) : ℚ) := by exact_mod_cast (by omega : (0 : ℤ) < m.2 - b)
      rw [div_le_div_iff₀ h1 h2] at this
      have h3 : ((a - r.1) * (m.2 - b) : ℤ) ≤ (a - m.1) * (r.2 - b) := by exact_mod_cast this
      nlinarith
    · by_cases hmq : m = (a, b)
      · rw [hmq]
      · have := huniq m hm hmq
        nlinarith
  · intro m hm he
    by_contra hmb
    push Not at hmb
    have hmq : m ≠ (a, b) := fun h => by rw [h] at hmb; exact lt_irrefl _ hmb
    have := huniq m hm hmq
    nlinarith

/-- `DC1.GGV.face_step`. -/
theorem face_step' (T : Finset (ℤ × ℤ)) {a b : ℤ} (hq : (a, b) ∈ T)
    (hmax : ∀ p ∈ T, p.1 + p.2 ≤ a + b) (huniq : ∀ p ∈ T, p.1 + p.2 = a + b → p = (a, b))
    (hex : ∃ p ∈ T, b < p.2) :
    ∃ ρ σ : ℕ, 1 ≤ ρ ∧ ρ < σ ∧ (∀ p ∈ T, (ρ : ℤ) * p.1 + σ * p.2 ≤ ρ * a + σ * b) ∧
      (∃ p ∈ T, p ≠ (a, b) ∧ (ρ : ℤ) * p.1 + σ * p.2 = ρ * a + σ * b) ∧
      (∀ p ∈ T, (ρ : ℤ) * p.1 + σ * p.2 = ρ * a + σ * b → b ≤ p.2) := by
  obtain ⟨p, hp, hpb⟩ := hex
  have hu : ∀ p ∈ T, p ≠ (a, b) → p.1 + p.2 < a + b := fun p hp hne =>
    lt_of_le_of_ne (hmax p hp) (fun h => hne (huniq p hp h))
  obtain ⟨ρ, σ, h1, h2, h3, h4, h5⟩ := face_step_aux T hq hu hp hpb
  refine ⟨ρ.toNat, σ.toNat, by omega, by omega, ?_, ?_, ?_⟩ <;>
    simp only [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ ρ),
      Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ σ)]
  · exact h3
  · exact h4
  · exact h5

/-- `DC1.GGV.face_step'`. -/
theorem face_step'' (T : Finset (ℤ × ℤ)) {a b : ℤ} (hq : (a, b) ∈ T)
    (hmax : ∀ p ∈ T, p.1 + p.2 ≤ a + b) (huniq : ∀ p ∈ T, p.1 + p.2 = a + b → p = (a, b))
    (hex : ∃ p ∈ T, a < p.1) :
    ∃ ρ σ : ℕ, 1 ≤ σ ∧ σ < ρ ∧ (∀ p ∈ T, (ρ : ℤ) * p.1 + σ * p.2 ≤ ρ * a + σ * b) ∧
      (∃ p ∈ T, p ≠ (a, b) ∧ (ρ : ℤ) * p.1 + σ * p.2 = ρ * a + σ * b) ∧
      (∀ p ∈ T, (ρ : ℤ) * p.1 + σ * p.2 = ρ * a + σ * b → a ≤ p.1) := by
  obtain ⟨p, hp, hpa⟩ := hex
  have mem : ∀ x : ℤ × ℤ, x ∈ T.image Prod.swap ↔ x.swap ∈ T := fun x => by
    rw [Finset.mem_image]
    exact ⟨fun ⟨y, hy, e⟩ => by rw [← e, Prod.swap_swap]; exact hy,
      fun h => ⟨x.swap, h, Prod.swap_swap x⟩⟩
  obtain ⟨σ, ρ, h1, h2, h3, ⟨p', hp', hne, he⟩, h5⟩ := face_step' (T.image Prod.swap) (a := b) (b := a)
    ((mem _).mpr hq) (fun x hx => by have := hmax _ ((mem x).mp hx); simp at this; omega)
    (fun x hx hs => by
      have := huniq _ ((mem x).mp hx) (by simp; omega)
      rw [← Prod.swap_swap x, this]; rfl)
    ⟨p.swap, (mem _).mpr (by simpa using hp), by simpa using hpa⟩
  refine ⟨ρ, σ, h1, h2, fun x hx => ?_, ⟨p'.swap, (mem p').mp hp', ?_, ?_⟩, fun x hx hx' => ?_⟩
  · have := h3 x.swap ((mem _).mpr (by simpa using hx)); simp at this; linarith
  · intro h; apply hne; rw [← Prod.swap_swap p', h]; rfl
  · simp; linarith
  · have := h5 x.swap ((mem _).mpr (by simpa using hx)) (by simp; linarith); simpa using this

end DC1.GGVB
