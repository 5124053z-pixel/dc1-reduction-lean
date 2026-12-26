import DC1.Sec5B.Act
import DC1.Aprime.K4

/-!
# Proposition `C:prop:calib` (class set part): `classSet_U1_zero'`

`W = {L(1) : L ∈ I}` (Lemma `C:lem:W`) is `P`-stable (`Aprime.act_mem_Wsp`), its orders at `0` are
bounded below (`Aprime.Wsp_bdd`) and contain every large integer (`Aprime.Wsp_large`). The Laurent
expansion at `0` intertwines the action on `ℂ(t)` with the action on `T_0` (`actM_Cl_lser`), so the
expansions of elements of `W` lie in `U_1(0)` (`L = W_0 ⊂ U_1(0)`), and every large position occurs:
the class set of `U_1(0)` is all of `ℤ/e`. (The equality `U_1(0) = L` of the paper is not needed for
the class set.)
-/

noncomputable section

namespace DC1.Sec5B

open DC1 DC1.HalfInt AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial

set_option synthInstance.maxHeartbeats 400000

theorem actM_coeff_apply (β : ℂ) (c : Kt) (g : LogSer) :
    actM β (normalCoefficient oreD c) g = mulM c g := by
  simp [actM]

theorem actM_dR_apply (β : ℂ) (g : LogSer) : actM β DC1.dR g = dM β g := by
  simp [actM, DC1.dR]

/-- The Laurent expansion at `0` intertwines the actions of `ℂ(t)[∂]` (on `T_0 ⊂ M_0`). -/
theorem actM_Cl_lser (L : Rt) (f : Kt) : actM 0 L (Cl (lser f)) = Cl (lser (act L f)) := by
  let S : Rt → Prop := fun L => ∀ f, actM 0 L (Cl (lser f)) = Cl (lser (act L f))
  have hmul : ∀ L M, S L → S M → S (L * M) := fun L M hL hM f => by
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hM f, hL]
  have hc : ∀ c, S (normalCoefficient oreD c) := fun c f => by
    rw [actM_coeff_apply, Aprime.act_coeff, map_mul]
    funext j
    rcases j with _ | j <;> simp [mulM, Cl]
  have hd : S DC1.dR := fun f => by
    rw [actM_dR_apply, Aprime.act_dR]
    funext j
    rcases j with _ | j
    · show tinv * (thetaL 0 (Cl (lser f) 0) + (((0 : ℕ) : ℂ) + 1) • Cl (lser f) (0 + 1)) =
        Cl (lser (dKt f)) 0
      simp only [Cl, LinearMap.coe_single, Pi.single_eq_same]
      rw [Pi.single_eq_of_ne (by omega), smul_zero, add_zero, thetaL_lser, ← mul_assoc,
        tinv_mul_tone, one_mul]
    · show tinv * (thetaL 0 (Cl (lser f) (j + 1)) + (((j + 1 : ℕ) : ℂ) + 1) • Cl (lser f) (j + 1 + 1)) =
        Cl (lser (dKt f)) (j + 1)
      simp only [Cl, LinearMap.coe_single]
      rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne (by omega),
        map_zero, smul_zero, add_zero, mul_zero]
  have hpow : ∀ n : ℕ, S (DC1.dR ^ n) := by
    intro n
    induction n with
    | zero => intro g; simp
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hd
  refine Found.Rt_induction (P := S) (fun L M hL hM g => ?_) (fun n c => hmul _ _ (hc c) (hpow n))
    L f
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hL g, hM g, map_add, map_add]

theorem lser_coeff_eq (f : Kt) (n : ℤ) : (lser f).coeff n = coeff0 f n := rfl

variable {x : CElt} {Pt Qt : Rt} {w e : ℕ}

/-- `L = W_0 ⊂ U_1(0)`. -/
theorem lser_mem_U1 (hx : x.Realised) (hP : ιR Pt = x.P) {g : Kt} (hg : g ∈ Wsp x.I) :
    lser g ∈ U1 0 Pt := by
  obtain ⟨B, hB⟩ := Aprime.Wsp_bdd x hx
  have hpow : ∀ k : ℕ, (act Pt ^ k) g ∈ Wsp x.I := by
    intro k
    induction k with
    | zero => exact hg
    | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact Aprime.act_mem_Wsp x hP ih
  have hk : ∀ k : ℕ, (actM 0 Pt ^ k) (Cl (lser g)) = Cl (lser ((act Pt ^ k) g)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih, actM_Cl_lser,
        Module.End.mul_apply]
  refine ⟨B, fun k j m hm => ?_⟩
  rw [hk]
  rcases j with _ | j
  · simp only [Cl, LinearMap.coe_single, Pi.single_eq_same]
    exact hB _ (hpow k) m hm
  · simp only [Cl, LinearMap.coe_single]
    rw [Pi.single_eq_of_ne (by omega)]
    rfl

/-- Proposition `C:prop:calib`: the class set of `U_1(0)` is all of `ℤ/e`.
(Statement of `DC1.HalfInt.classSet_U1_zero`.) -/
theorem classSet_U1_zero' (h : At0 x Pt Qt w e) : IsClassSet (U1 0 Pt) e (Finset.range e) := by
  have he : (0 : ℤ) < e := by exact_mod_cast h.epos
  refine ⟨subset_rfl, ?_⟩
  obtain ⟨K, hK⟩ := Aprime.Wsp_large x h.real
  refine ⟨K, fun n hn => ?_⟩
  have hmod : (n % e).toNat ∈ Finset.range e := by
    rw [Finset.mem_range]
    have h1 := Int.emod_nonneg n he.ne'
    have h2 := Int.emod_lt_of_pos n he
    omega
  simp only [hmod, iff_true]
  obtain ⟨g, hg, hg0, hord⟩ := hK n hn
  refine ⟨lser g, lser_mem_U1 h.real h.hP hg, ?_, hord⟩
  exact ord0_ne_zero hg0

end DC1.Sec5B
