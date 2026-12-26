import DC1.ThmX.Steps

/-!
# The action of `ℂ(t)[∂]` on `T_β = t^β ℂ((t))` as a ring homomorphism; `U_1(β)` and its stability

`actR β : Rt →+* Module.End ℂ LS` (the engine `DC1.Indicial.act (scalN β)` transported to `LS`),
`GeL a u` (`u ∈ T^{≥a}`), the bounded-orbit space `U1 β P` in terms of `actR`, and its stability
under `P`, `Q` (`[P, Q] = 1`, Lemma `lem:S`) and under the subalgebra they generate.
-/

noncomputable section

namespace DC1.Sec5B

open DC1 DC1.HalfInt DC1.ThmX Polynomial

/-- `u ∈ T^{≥a}`. -/
def GeL (a : ℤ) (u : LS) : Prop := ∀ n < a, u.coeff n = 0

theorem geL_iff (a : ℤ) (u : LS) : GeL a u ↔ Indicial.Ge a (Indicial.ofLS u) := Iff.rfl

theorem geL_mono {a b : ℤ} (h : a ≤ b) {u : LS} (hu : GeL b u) : GeL a u :=
  fun n hn => hu n (by omega)

theorem geL_zero (a : ℤ) : GeL a (0 : LS) := fun _ _ => rfl

theorem geL_add {a : ℤ} {u v : LS} (hu : GeL a u) (hv : GeL a v) : GeL a (u + v) :=
  fun n hn => by rw [HahnSeries.coeff_add, hu n hn, hv n hn, add_zero]

theorem geL_neg {a : ℤ} {u : LS} (hu : GeL a u) : GeL a (-u) :=
  fun n hn => by rw [HahnSeries.coeff_neg, hu n hn, neg_zero]

theorem geL_sub {a : ℤ} {u v : LS} (hu : GeL a u) (hv : GeL a v) : GeL a (u - v) := by
  rw [sub_eq_add_neg]; exact geL_add hu (geL_neg hv)

theorem geL_smul {a : ℤ} {u : LS} (c : ℂ) (hu : GeL a u) : GeL a (c • u) :=
  fun n hn => by rw [HahnSeries.coeff_smul, hu n hn, smul_zero]

theorem geL_order (u : LS) : GeL u.order u := fun _ hn => coeff_lt_order hn

theorem eq_zero_of_geL {u : LS} (h : ∀ a, GeL a u) : u = 0 := by
  ext n; exact h (n + 1) n (by omega)

/-- `T^{≥a}` as a subspace of `LS`. -/
def geSub (a : ℤ) : Submodule ℂ LS where
  carrier := {u | GeL a u}
  zero_mem' := geL_zero a
  add_mem' := geL_add
  smul_mem' c _ hu := geL_smul c hu

theorem mem_geSub {a : ℤ} {u : LS} : u ∈ geSub a ↔ GeL a u := Iff.rfl

theorem geSub_anti {a b : ℤ} (h : a ≤ b) : geSub b ≤ geSub a := fun _ hu => geL_mono h hu

/-! ## The action -/

theorem actT_add (β : ℂ) (L : Rt) (u v : LS) : actT β L (u + v) = actT β L u + actT β L v := by
  show Indicial.toLS (Indicial.act (Indicial.scalN β) L (Indicial.ofLS u + Indicial.ofLS v)) = _
  rw [map_add]; rfl

theorem actT_smul (β : ℂ) (L : Rt) (c : ℂ) (u : LS) : actT β L (c • u) = c • actT β L u := by
  show Indicial.toLS (Indicial.act (Indicial.scalN β) L (c • Indicial.ofLS u)) = _
  rw [map_smul]; rfl

/-- `actT β L` as a linear map. -/
def actL (β : ℂ) (L : Rt) : Module.End ℂ LS where
  toFun := actT β L
  map_add' := actT_add β L
  map_smul' := actT_smul β L

theorem actL_apply (β : ℂ) (L : Rt) (u : LS) : actL β L u = actT β L u := rfl

/-- The action of `ℂ(t)[∂]` on `T_β` as a ring homomorphism. -/
def actR (β : ℂ) : Rt →+* Module.End ℂ LS where
  toFun := actL β
  map_one' := by
    ext u : 1
    show Indicial.toLS (Indicial.act (Indicial.scalN β) 1 (Indicial.ofLS u)) = u
    rw [map_one]; rfl
  map_mul' L M := by
    ext u : 1
    show Indicial.toLS (Indicial.act (Indicial.scalN β) (L * M) (Indicial.ofLS u)) = _
    rw [map_mul]; rfl
  map_zero' := by
    ext u : 1
    show Indicial.toLS (Indicial.act (Indicial.scalN β) 0 (Indicial.ofLS u)) = 0
    rw [map_zero]; rfl
  map_add' L M := by
    ext u : 1
    show Indicial.toLS (Indicial.act (Indicial.scalN β) (L + M) (Indicial.ofLS u)) = _
    rw [map_add]; rfl

theorem actR_apply (β : ℂ) (L : Rt) (u : LS) : actR β L u = actT β L u := rfl

theorem actR_pow_apply (β : ℂ) (L : Rt) (k : ℕ) (u : LS) :
    (actR β L ^ k) u = (actR β (L ^ k)) u := by rw [map_pow]

theorem geL_act {β : ℂ} {L : Rt} {s₀ a : ℤ} (hL : Indicial.LowerBd L s₀) {u : LS} (hu : GeL a u) :
    GeL (a + s₀) (actR β L u) :=
  Indicial.ge_act (Indicial.scalN β) hL hu

/-- The constant `c ∈ ℂ ⊂ ℂ(t)[∂]`. -/
def cR (c : ℂ) : Rt := AlgebraicAnalysis.OreAssociativity.normalCoefficient oreD
  (algebraMap ℂ[X] Kt (Polynomial.C c))

theorem actR_cR (β : ℂ) (c : ℂ) (u : LS) : actR β (cR c) u = c • u := by
  rw [actR_apply, actT, cR, Indicial.act_coefficient, Indicial.mulT_apply, Indicial.lser_C,
    Indicial.toLS_smul, Indicial.toLS_ofLS, ls_smul_eq]

/-! ## `U_1(β)` -/

theorem Cl_actR (β : ℂ) (L : Rt) (u : LS) : actM β L (Cl u) = Cl (actR β L u) :=
  (Cl_actT β L u).symm

theorem actM_pow_Cl (β : ℂ) (L : Rt) (k : ℕ) (u : LS) :
    (actM β L ^ k) (Cl u) = Cl ((actR β L ^ k) u) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply, Cl_actR]

theorem mem_U1_iff {β : ℂ} {P : Rt} {u : LS} :
    u ∈ U1 β P ↔ ∃ N : ℤ, ∀ k : ℕ, GeL N ((actR β P ^ k) u) := by
  show BddOrbit β P (Cl u) ↔ _
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun k m hm => ?_⟩
    have := hN k 0 m hm
    rwa [actM_pow_Cl] at this
  · rintro ⟨N, hN⟩
    refine ⟨N, fun k j m hm => ?_⟩
    rw [actM_pow_Cl]
    rcases j with _ | j
    · exact hN k m hm
    · show (Pi.single (M := fun _ : ℕ => LS) 0 ((actR β P ^ k) u) (j + 1)).coeff m = 0
      rw [Pi.single_eq_of_ne (by omega)]; rfl

end DC1.Sec5B
