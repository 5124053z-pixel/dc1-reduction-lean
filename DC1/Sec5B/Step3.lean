import DC1.Sec5B.Step2

/-!
# Step 3 of `prop:log`: `y : W_{≥M} → W_{≥M+h₀}` is surjective

`W ⊂ TV 𝕜` a closed `B`-stable `𝕜`-submodule, `y ∈ B` with lowest shift `h₀`. Suppose
`J_{n+h₀} = J_n` and the lowest coefficient of `y` is a unit at `n`, for all `n ≥ M₃`. Then every
`z ∈ W ∩ T^{≥M+h₀}` (`M ≥ M₃`) is `y v` with `v ∈ W ∩ T^{≥M}`. Proof as in the paper: match the
lowest coefficient (it lies in `J_{M+k+h₀} = J_{M+k}`), iterate, and pass to the limit using
closedness.
-/

noncomputable section

namespace DC1.Sec5B

open DC1 Polynomial Indicial

set_option synthInstance.maxHeartbeats 400000

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℂ 𝕜]

theorem eq_zero_of_ge_all {V : Type*} [AddCommGroup V] [Module ℂ V] {x : TV V}
    (h : ∀ K : ℤ, Ge K x) : x = 0 :=
  TV.ext fun n => h (n + 1) n (by omega)

/-- A sequence with `s_{k+1} - s_k ∈ T^{≥M+k}` has a limit. -/
theorem exists_limit {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℤ} (s : ℕ → TV V)
    (h0 : ∀ k : ℕ, Ge M (s k)) (hs : ∀ k : ℕ, Ge (M + k) (s (k + 1) - s k)) :
    ∃ v : TV V, Ge M v ∧ ∀ k : ℕ, Ge (M + k) (v - s k) := by
  have hstab : ∀ i j : ℕ, i ≤ j → Ge (M + i) (s j - s i) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => simpa using ge_zero (M + i)
    | succ j hij ih =>
      have := ge_add (ge_mono (by push_cast; omega) (hs j)) ih
      rwa [show s (j + 1) - s j + (s j - s i) = s (j + 1) - s i by abel] at this
  let g : ℤ → V := fun n => cf (s ((n - M).toNat + 1)) n
  have hg : BddBelow (Function.support g) := ⟨M, fun n hn => by
    by_contra h
    exact hn (h0 _ n (by omega))⟩
  refine ⟨mkT g hg, fun n hn => h0 _ n hn, fun k n hn => ?_⟩
  rw [cf_sub, cf_mkT]
  by_cases hnM : n < M
  · simp [g, h0 _ n hnM]
  · set i := (n - M).toNat + 1
    have hik : i ≤ k := by omega
    have := hstab i k hik n (by omega)
    rw [cf_sub, sub_eq_zero] at this
    show cf (s i) n - cf (s k) n = 0
    rw [this, sub_self]

variable {W : Submodule 𝕜 (TV 𝕜)} (β' : 𝕜) {P Q : Rt}
  (hstab : ∀ z ∈ Bt P Q, ∀ x ∈ W, Indicial.act (scalN β') z x ∈ W)
  (hclosed : ∀ v, (∀ K : ℤ, ∃ s ∈ W, Ge K (v - s)) → v ∈ W)
  {y : Rt} (hy : y ∈ Bt P Q) {h₀ : ℤ} (hyh : HasLowestShift y h₀) {M₃ : ℤ}
  (hJ : ∀ n ≥ M₃, Jn W (n + h₀) = Jn W n)
  (hu : ∀ n ≥ M₃, IsUnit (aeval β' ((shiftPoly y h₀).comp (shX n))))

include hstab hy hyh hJ hu in
theorem step3_one {n : ℤ} (hn : M₃ ≤ n) {r : TV 𝕜} (hr : r ∈ W) (hrge : Ge (n + h₀) r) :
    ∃ v ∈ W, Ge n v ∧ Ge (n + 1 + h₀) (r - Indicial.act (scalN β') y v) := by
  have hL := HasLowestShift.lowerBd hyh
  have ha : cf r (n + h₀) ∈ Jn W n := by rw [← hJ n hn]; exact ⟨r, hr, hrge, rfl⟩
  have ha' : (↑((hu n hn).unit⁻¹) : 𝕜) * cf r (n + h₀) ∈ Jn W n := (Jn W n).mul_mem_left _ ha
  obtain ⟨v, hv, hvge, hvc⟩ := ha'
  refine ⟨v, hv, hvge, fun m hm => ?_⟩
  rw [cf_sub]
  rcases lt_or_eq_of_le (show m ≤ n + h₀ by omega) with h1 | h1
  · rw [hrge m h1, ge_act _ hL hvge m (by omega), sub_zero]
  · rw [h1, cf_act_low _ hL hvge, aeval_scalN, hvc, ← mul_assoc, IsUnit.mul_val_inv, one_mul,
      sub_self]

include hstab hclosed hy hyh hJ hu in
/-- **Step 3**: `y (W ∩ T^{≥M}) ⊃ W ∩ T^{≥M+h₀}` for `M ≥ M₃`. -/
theorem step3 {M : ℤ} (hM : M₃ ≤ M) {z : TV 𝕜} (hz : z ∈ W) (hzge : Ge (M + h₀) z) :
    ∃ v ∈ W, Ge M v ∧ Indicial.act (scalN β') y v = z := by
  have hL := HasLowestShift.lowerBd hyh
  have hone := fun (k : ℕ) (r : TV 𝕜) (hr : r ∈ W) (hrge : Ge (M + k + h₀) r) =>
    step3_one β' hstab hy hyh hJ hu (n := M + k) (by omega) hr hrge
  choose f hfW hfge hfr using hone
  let Pk : ℕ → TV 𝕜 → Prop := fun k s =>
    s ∈ W ∧ Ge M s ∧ Ge (M + k + h₀) (z - Indicial.act (scalN β') y s)
  let seq : (k : ℕ) → {s : TV 𝕜 // Pk k s} := fun k => Nat.rec
    ⟨0, W.zero_mem, ge_zero M, by simpa using hzge⟩
    (fun k ih => ⟨ih.1 + f k _ (W.sub_mem hz (hstab y hy _ ih.2.1)) ih.2.2.2,
      W.add_mem ih.2.1 (hfW _ _ _ _),
      ge_add ih.2.2.1 (ge_mono (by omega) (hfge _ _ _ _)),
      by
        have := hfr k _ (W.sub_mem hz (hstab y hy _ ih.2.1)) ih.2.2.2
        rw [map_add, show z - (Indicial.act (scalN β') y ih.1 +
            Indicial.act (scalN β') y (f k _ (W.sub_mem hz (hstab y hy _ ih.2.1)) ih.2.2.2)) =
          z - Indicial.act (scalN β') y ih.1 -
            Indicial.act (scalN β') y (f k _ (W.sub_mem hz (hstab y hy _ ih.2.1)) ih.2.2.2) by abel]
        convert this using 2; push_cast; ring⟩) k
  have hseq : ∀ k, (seq (k + 1)).1 - (seq k).1 = f k _ (W.sub_mem hz (hstab y hy _ (seq k).2.1))
      (seq k).2.2.2 := fun k => by
    show (seq k).1 + _ - (seq k).1 = _; abel
  obtain ⟨v, hvM, hv⟩ := exists_limit (fun k => (seq k).1) (fun k => (seq k).2.2.1)
    (fun k => by rw [hseq]; exact hfge _ _ _ _)
  refine ⟨v, hclosed v fun K => ⟨(seq (K - M).toNat).1, (seq _).2.1,
    ge_mono (by omega) (hv _)⟩, hvM, ?_⟩
  rw [← sub_eq_zero, ← neg_sub, neg_eq_zero]
  apply eq_zero_of_ge_all
  intro K
  set k := (K - M - h₀).toNat
  have h1 := (seq k).2.2.2
  have h2 := ge_act (scalN β') hL (hv k)
  have := ge_add h1 (ge_smul (-1 : ℂ) h2)
  rw [neg_one_smul, map_sub] at this
  refine ge_mono (show K ≤ M + (k : ℤ) + h₀ by omega) ?_
  rw [show z - Indicial.act (scalN β') y v = z - Indicial.act (scalN β') y (seq k).1 +
    -(Indicial.act (scalN β') y v - Indicial.act (scalN β') y (seq k).1) by abel]
  exact this

end DC1.Sec5B
