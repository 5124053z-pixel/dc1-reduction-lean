import DC1.HalfInt.Formal

/-!
# `∂_L` (derivative in `log t`) commutes with the action of `ℂ(t)[∂]`

Used in §`ssec:S` (`U_2 ⊂ U_1`) and in Lemma `lem:logU2` ("every element of `A` commutes with
`∂_L`").
-/

noncomputable section

namespace DC1.HalfInt

open DC1 AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity Polynomial

set_option synthInstance.maxHeartbeats 200000

/-- `∂_L` on log-series: `(∂_L g)_j = (j+1) g_{j+1}`. -/
def dL : Module.End ℂ LogSer where
  toFun g j := ((j : ℂ) + 1) • g (j + 1)
  map_add' g h := by funext j; simp [smul_add]
  map_smul' c g := by funext j; simp [smul_comm c]

theorem dL_apply (g : LogSer) (j : ℕ) : dL g j = ((j : ℂ) + 1) • g (j + 1) := rfl

theorem dL_comm_mulM (c : Kt) : dL * mulM c = mulM c * dL := by
  ext g j : 2
  show ((j : ℂ) + 1) • (lser c * g (j + 1)) = lser c * (((j : ℂ) + 1) • g (j + 1))
  rw [ls_smul_eq, ls_smul_eq]; ring

theorem dL_comm_dM (β : ℂ) : dL * dM β = dM β * dL := by
  ext g j : 2
  show ((j : ℂ) + 1) • (tinv * (thetaL β (g (j + 1)) + (((j + 1 : ℕ) : ℂ) + 1) • g (j + 1 + 1))) =
    tinv * (thetaL β (((j : ℂ) + 1) • g (j + 1)) +
      ((j : ℂ) + 1) • ((((j + 1 : ℕ) : ℂ) + 1) • g (j + 1 + 1)))
  rw [map_smul]
  simp only [ls_smul_eq]
  push_cast
  ring

/-- Every element of `ℂ(t)[∂]` commutes with `∂_L`. -/
theorem dL_comm_actM (β : ℂ) (P : Rt) : dL * actM β P = actM β P * dL := by
  have hmem : actM β P ∈ Subring.centralizer ({dL} : Set (Module.End ℂ LogSer)) := by
    show OreDivision.OreAmbient.eval oreD ⟨mulM, dM β, mulM_relation β⟩ (coeffs P) ∈ _
    unfold OreDivision.OreAmbient.eval Polynomial.sum
    refine Subring.sum_mem _ (fun i _ => Subring.mul_mem _ ?_ (Subring.pow_mem _ ?_ _))
    · rw [Subring.mem_centralizer_iff]
      rintro _ rfl
      exact dL_comm_mulM _
    · rw [Subring.mem_centralizer_iff]
      rintro _ rfl
      exact dL_comm_dM β
  rw [Subring.mem_centralizer_iff] at hmem
  exact hmem dL rfl

theorem dL_comm_pow (β : ℂ) (P : Rt) (k : ℕ) (g : LogSer) :
    (actM β P ^ k) (dL g) = dL ((actM β P ^ k) g) := by
  have h : dL * actM β P ^ k = actM β P ^ k * dL :=
    (Commute.pow_right (dL_comm_actM β P) k)
  exact (congrArg (fun F : Module.End ℂ LogSer => F g) h).symm

theorem bddOrbit_dL {β : ℂ} {P : Rt} {g : LogSer} (hg : BddOrbit β P g) :
    BddOrbit β P (dL g) := by
  obtain ⟨N, hN⟩ := hg
  refine ⟨N, fun k j m hm => ?_⟩
  rw [dL_comm_pow, dL_apply, HahnSeries.coeff_smul, hN k (j + 1) m hm, smul_zero]

theorem dL_lin1 (v v₀ : LS) : dL (lin1 v v₀) = Cl v := by
  funext j
  rcases j with _ | j
  · simp [dL_apply, lin1, Cl]
  · simp [dL_apply, lin1, Cl, Pi.single_apply]

/-- `U_2 ⊂ U_1`. -/
theorem U2_le_U1' (β : ℂ) (P : Rt) : U2 β P ≤ U1 β P := by
  rintro v ⟨v₀, hv⟩
  show BddOrbit β P (Cl v)
  rw [← dL_lin1 v v₀]
  exact bddOrbit_dL hv

theorem dL_pow_apply (g : LogSer) (i : ℕ) :
    ∀ n : ℕ, ∃ c : ℂ, c ≠ 0 ∧ (dL ^ i) g n = c • g (n + i) := by
  induction i with
  | zero => intro n; exact ⟨1, one_ne_zero, by simp⟩
  | succ i ih =>
    intro n
    obtain ⟨c, hc, h⟩ := ih (n + 1)
    refine ⟨((n : ℂ) + 1) * c, mul_ne_zero (by norm_cast) hc, ?_⟩
    rw [pow_succ', Module.End.mul_apply, dL_apply, h, smul_smul,
      show n + 1 + i = n + (i + 1) by omega]

/-- Lemma `lem:logU2` (`λ = 0`): a formal solution with a logarithm gives `U_2(β) ≠ 0`. -/
theorem logU2' (β : ℂ) (P : Rt) (g : LogSer) (hg : g ∈ kerM β P) (j : ℕ) (hj : j ≠ 0)
    (hgj : g j ≠ 0) : U2 β P ≠ ⊥ := by
  obtain ⟨hker, hfin⟩ := hg
  have hker' : actM β P g = 0 := hker
  -- the highest log power `K`
  set K := hfin.toFinset.max' ⟨j, (Set.Finite.mem_toFinset _).2 hgj⟩ with hK
  have hjK : j ≤ K := hfin.toFinset.le_max' j ((Set.Finite.mem_toFinset _).2 hgj)
  have hgK : g K ≠ 0 := by
    have := hfin.toFinset.max'_mem ⟨j, (Set.Finite.mem_toFinset _).2 hgj⟩
    exact (Set.Finite.mem_toFinset _).1 this
  have habove : ∀ n, K < n → g n = 0 := by
    intro n hn
    by_contra h
    have := hfin.toFinset.le_max' n ((Set.Finite.mem_toFinset _).2 h)
    omega
  set h := (dL ^ (K - 1)) g with hh
  have hP : actM β P h = 0 := by
    have hc : dL ^ (K - 1) * actM β P = actM β P * dL ^ (K - 1) :=
      Commute.pow_left (dL_comm_actM β P) _
    have := congrArg (fun F : Module.End ℂ LogSer => F g) hc
    simp only [Module.End.mul_apply, hker', map_zero] at this
    exact this.symm
  have h1 : h 1 ≠ 0 := by
    obtain ⟨c, hc, hc'⟩ := dL_pow_apply g (K - 1) 1
    rw [hh, hc', show 1 + (K - 1) = K by omega]
    exact smul_ne_zero hc hgK
  have h2 : ∀ n, 2 ≤ n → h n = 0 := by
    intro n hn
    obtain ⟨c, -, hc'⟩ := dL_pow_apply g (K - 1) n
    rw [hh, hc', habove _ (by omega), smul_zero]
  have hlin : h = lin1 (h 1) (h 0) := by
    funext n
    rcases n with _ | _ | n
    · simp [lin1]
    · simp [lin1]
    · rw [h2 _ (by omega)]
      simp [lin1, Pi.single_apply]
  have hmem : h 1 ∈ U2 β P := by
    refine ⟨h 0, ?_⟩
    rw [← hlin]
    refine ⟨min (h 0).order (h 1).order, fun k n m hm => ?_⟩
    rcases k with _ | k
    · simp only [pow_zero, Module.End.one_apply]
      rcases n with _ | _ | n
      · exact LS.coeff_eq_zero_of_lt _ (lt_of_lt_of_le hm (min_le_left _ _))
      · exact LS.coeff_eq_zero_of_lt _ (lt_of_lt_of_le hm (min_le_right _ _))
      · rw [h2 _ (by omega)]; rfl
    · rw [pow_succ, Module.End.mul_apply, hP, map_zero]; rfl
  intro hbot
  rw [hbot] at hmem
  exact h1 ((Submodule.mem_bot ℂ).1 hmem)

end DC1.HalfInt
