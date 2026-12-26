import DC1.Sec5B.Surj
import DC1.Sec5B.U2
import DC1.Sec5B.Step5

/-!
# The `U_r → TV` bridge for Proposition `prop:star`

`W = eT(U)` for `U = U_1(β)`, `U_2(β)`: stable under `P`, `Q`, bounded below, and its positions
`PosT W` are exactly the positions of `U` (for every `n`).
-/

noncomputable section

namespace DC1.Sec5B

open DC1 DC1.HalfInt Polynomial

variable {x : CElt} {Pt Qt : Rt} {w e : ℕ}

theorem act_ofLS (β : ℂ) (L : Rt) (u : LS) :
    Indicial.act (Indicial.scalN β) L (Indicial.ofLS u) = Indicial.ofLS (actR β L u) := rfl

theorem posT_map_iff (U : Submodule ℂ LS) (n : ℤ) :
    PosT (U.map eT.toLinearMap) n ↔ n ∈ positions U := by
  constructor
  · rintro ⟨v, ⟨u, hu, rfl⟩, hge, hc⟩
    exact mem_positions_of (U := U) (u := Indicial.ofLS u) hu hge hc
  · rintro ⟨u, hu, hu0, hn⟩
    refine ⟨Indicial.ofLS u, ⟨u, hu, rfl⟩, fun m hm => ?_, ?_⟩
    · show u.coeff m = 0
      exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hn]; exact hm)
    · show u.coeff n ≠ 0
      rw [← hn]; exact fun h0 => hu0 (HahnSeries.coeff_order_eq_zero.1 h0)

theorem bridge_of (U : Submodule ℂ LS) (β : ℂ) (hP : ∀ u ∈ U, actR β Pt u ∈ U)
    (hQ : ∀ u ∈ U, actR β Qt u ∈ U) (hlo : ∃ N₀ : ℤ, ∀ u ∈ U, GeL N₀ u) :
    ∃ W : Submodule ℂ (Indicial.TV ℂ),
      (∀ u ∈ W, Indicial.act (Indicial.scalN β) Pt u ∈ W) ∧
      (∀ u ∈ W, Indicial.act (Indicial.scalN β) Qt u ∈ W) ∧
      (∃ i₀, ∀ u ∈ W, Indicial.Ge i₀ u) ∧
      ∃ N₁ : ℤ, ∀ n ≥ N₁, PosT W n ↔ n ∈ positions U := by
  refine ⟨U.map eT.toLinearMap, ?_, ?_, ?_, ⟨0, fun n _ => posT_map_iff U n⟩⟩
  · rintro _ ⟨u, hu, rfl⟩; exact ⟨_, hP u hu, (act_ofLS β Pt u).symm⟩
  · rintro _ ⟨u, hu, rfl⟩; exact ⟨_, hQ u hu, (act_ofLS β Qt u).symm⟩
  · obtain ⟨N₀, hN₀⟩ := hlo
    exact ⟨N₀, by rintro _ ⟨u, hu, rfl⟩; exact hN₀ u hu⟩

theorem bridge_U1 (h : At0 x Pt Qt w e) (β : ℂ) :
    ∃ W : Submodule ℂ (Indicial.TV ℂ),
      (∀ u ∈ W, Indicial.act (Indicial.scalN β) Pt u ∈ W) ∧
      (∀ u ∈ W, Indicial.act (Indicial.scalN β) Qt u ∈ W) ∧
      (∃ i₀, ∀ u ∈ W, Indicial.Ge i₀ u) ∧
      ∃ N₁ : ℤ, ∀ n ≥ N₁, PosT W n ↔ n ∈ positions (U1 β Pt) :=
  bridge_of _ β (fun _ hu => U1_P hu) (fun _ hu => U1_Q (comm_of_ιR x h.hP h.hQ) hu)
    (lowerBd_U1 h.wpos h.low)

theorem bridge_U2 (h : At0 x Pt Qt w e) (β : ℂ) :
    ∃ W : Submodule ℂ (Indicial.TV ℂ),
      (∀ u ∈ W, Indicial.act (Indicial.scalN β) Pt u ∈ W) ∧
      (∀ u ∈ W, Indicial.act (Indicial.scalN β) Qt u ∈ W) ∧
      (∃ i₀, ∀ u ∈ W, Indicial.Ge i₀ u) ∧
      ∃ N₁ : ℤ, ∀ n ≥ N₁, PosT W n ↔ n ∈ positions (U2 β Pt) := by
  obtain ⟨N₀, hN₀⟩ := lowerBd_U1 (β := β) h.wpos h.low
  exact bridge_of _ β (fun _ hu => P_mem_StabU2 _ hu)
    (fun _ hu => Q_mem_StabU2 (comm_of_ιR x h.hP h.hQ) _ hu)
    ⟨N₀, fun u hu => hN₀ u (U2_le_U1' β Pt hu)⟩

end DC1.Sec5B
