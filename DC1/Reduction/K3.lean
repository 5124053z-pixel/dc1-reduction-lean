import DC1.Reduction.Ore
import DC1.Found.Basic

/-!
# K3 (Lemma `C:lem:K3`) for the order filtration

The leading coefficient `ℓ_b` of `L ∈ End(I) ∩ ℂ(t)[∂]` is a polynomial, for a realised element.
(`DC1/Minimal/K3.lean` proves `v_{ρ,σ} ≥ 0` on `End(I)`.)

Proof: the coefficients of all elements of `I` lie in `q⁻¹ ℂ[t]` for one `q ≠ 0` (finite
generation); the `ℂ[t]`-span `N` of the leading coefficients of the elements of `I` is therefore a
finitely generated, nonzero `ℂ[t]`-submodule of `ℂ(t)` with `ℓ_b(L) N ⊂ N`
(since `ℓ(LZ) = ℓ(L) ℓ(Z)`). So `ℓ_b(L)` is integral over `ℂ[t]` (determinant trick), hence in
`ℂ[t]`. This is the paper's proof (l. 590) specialised to `(ρ, σ) = (0, 1)`.
-/

noncomputable section

namespace DC1

open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity OreLocalization Polynomial

/-- `q⁻¹ ℂ[t] ⊂ ℂ(t)`. -/
def Mq (q : ℂ[X]) : Submodule ℂ[X] Kt := Submodule.span ℂ[X] {(algebraMap ℂ[X] Kt q)⁻¹}

/-- All coefficients of `L` lie in `q⁻¹ ℂ[t]`. -/
def Bd (q : ℂ[X]) (L : Rt) : Prop := ∀ k, (coeffs L).coeff k ∈ Mq q

theorem mem_Mq_mul {q : ℂ[X]} {f : Kt} (hf : f ∈ Mq q) (p : ℂ[X]) :
    f * algebraMap ℂ[X] Kt p ∈ Mq q := by
  rw [mul_comm, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ hf

theorem Mq_mono (q r : ℂ[X]) (hq : q ≠ 0) (hr : r ≠ 0) : Mq q ≤ Mq (q * r) := by
  apply Submodule.span_le.2
  rintro _ rfl
  have inj := IsFractionRing.injective ℂ[X] Kt
  have hq' : algebraMap ℂ[X] Kt q ≠ 0 := (map_ne_zero_iff _ inj).2 hq
  have hr' : algebraMap ℂ[X] Kt r ≠ 0 := (map_ne_zero_iff _ inj).2 hr
  have : (algebraMap ℂ[X] Kt q)⁻¹ = (algebraMap ℂ[X] Kt (q * r))⁻¹ * algebraMap ℂ[X] Kt r := by
    rw [map_mul]; field_simp
  rw [SetLike.mem_coe, this]
  exact mem_Mq_mul (Submodule.subset_span rfl) r

theorem iter_poly (k : ℕ) (p : ℂ[X]) :
    ∃ p' : ℂ[X], ((⇑oreD)^[k]) (algebraMap ℂ[X] Kt p) = algebraMap ℂ[X] Kt p' := by
  induction k generalizing p with
  | zero => exact ⟨p, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply, Found.oreD_algebraMap_poly]
    exact ih _

theorem rmm_bd {q : ℂ[X]} {d : Kt[X]} (hd : ∀ k, d.coeff k ∈ Mq q) (p : ℂ[X]) (j n : ℕ) :
    (OreDivision.rightMulMonomial oreD d (algebraMap ℂ[X] Kt p) j).coeff n ∈ Mq q := by
  rw [rmm_coeff]
  apply Submodule.sum_mem
  intro i _
  split_ifs
  · obtain ⟨p', hp'⟩ := iter_poly (i + j - n) p
    rw [hp', nsmul_eq_mul, ← map_natCast (algebraMap ℂ[X] Kt), ← map_mul]
    exact mem_Mq_mul (hd i) _
  · exact zero_mem _

theorem coeffs_add (L M : Rt) : coeffs (L + M) = coeffs L + coeffs M :=
  map_add (normalFormAddEquiv oreD).symm L M

theorem coeffs_dR : coeffs dR = Polynomial.monomial 1 1 := by
  have : normalForm oreD (Polynomial.monomial 1 (1 : Kt)) = dR := by
    rw [normalForm_monomial, map_one, one_mul, pow_one]; rfl
  rw [← this, coeffs_normalForm]

theorem bd_mul_ncR {q : ℂ[X]} {L : Rt} (hL : Bd q L) (p : ℂ[X]) :
    Bd q (L * ncR (algebraMap ℂ[X] Kt p)) := fun n => by
  rw [coeffs_mul, coeffs_ncR, ← Polynomial.monomial_zero_left, OreDivision.rightMul_monomial]
  exact rmm_bd hL p 0 n

theorem bd_mul_dR {q : ℂ[X]} {L : Rt} (hL : Bd q L) : Bd q (L * dR) := fun n => by
  rw [coeffs_mul, coeffs_dR, OreDivision.rightMul_monomial, ← map_one (algebraMap ℂ[X] Kt)]
  exact rmm_bd hL 1 1 n

theorem bd_add {q : ℂ[X]} {L M : Rt} (hL : Bd q L) (hM : Bd q M) : Bd q (L + M) := fun n => by
  rw [coeffs_add, Polynomial.coeff_add]; exact add_mem (hL n) (hM n)

theorem bd_zero (q : ℂ[X]) : Bd q 0 := fun n => by
  rw [show coeffs 0 = 0 from map_zero (normalFormAddEquiv oreD).symm]; exact zero_mem _

theorem bd_mul_jA {q : ℂ[X]} (a : A) : ∀ L : Rt, Bd q L → Bd q (L * Found.jA a) := by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ _ a
  induction w using FreeAlgebra.induction with
  | grade0 c =>
    intro L hL
    rw [AlgHom.commutes, Found.jA_algebraMap, IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt]
    exact bd_mul_ncR hL _
  | grade1 i =>
    intro L hL
    rcases i with i | i <;> fin_cases i
    · have e : Found.jA tA = tR := Found.jA_tA
      change Bd q (L * Found.jA tA)
      rw [e]; exact bd_mul_ncR hL _
    · have e : Found.jA dA = dR := Found.jA_dA
      change Bd q (L * Found.jA dA)
      rw [e]; exact bd_mul_dR hL
  | mul x y hx hy =>
    intro L hL
    rw [map_mul, map_mul, ← mul_assoc]; exact hy _ (hx _ hL)
  | add x y hx hy =>
    intro L hL
    rw [map_add, map_add, mul_add]; exact bd_add (hx _ hL) (hy _ hL)

theorem coeffs_ncR_mul (h : Kt) (M : Rt) : coeffs (ncR h * M) = Polynomial.C h * coeffs M := by
  obtain ⟨p, rfl⟩ := (normalFormAddEquiv oreD).surjective M
  change coeffs (ncR h * normalForm oreD p) = Polynomial.C h * coeffs (normalForm oreD p)
  rw [coeffs_normalForm]
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [normalForm_add, mul_add, coeffs_add, hp, hr, mul_add]
  | monomial n b =>
    rw [normalForm_monomial, ← mul_assoc, show ncR h * normalCoefficient oreD b = ncR (h * b) from
      (map_mul ncR h b).symm, ← normalForm_monomial, coeffs_normalForm, Polynomial.C_mul_monomial]

theorem exists_bd (L : Rt) : ∃ q : ℂ[X], q ≠ 0 ∧ Bd q L := by
  obtain ⟨q, hq, a, ha⟩ := Found.exists_clear L
  have inj := IsFractionRing.injective ℂ[X] Kt
  have hq' : algebraMap ℂ[X] Kt q ≠ 0 := (map_ne_zero_iff _ inj).2 hq
  have h1 : Bd 1 (Found.jA a) := by
    have := bd_mul_jA (q := 1) a 1 (fun n => by
      rw [show coeffs 1 = Polynomial.C 1 by rw [← coeffs_ncR, map_one]]
      rw [Polynomial.coeff_C]
      split_ifs
      · exact Submodule.subset_span (by simp)
      · exact zero_mem _)
    rwa [one_mul] at this
  refine ⟨q, hq, fun n => ?_⟩
  have hL : L = ncR (algebraMap ℂ[X] Kt q)⁻¹ * Found.jA a := by
    rw [← ha, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq', map_one, one_mul]
  rw [hL, coeffs_ncR_mul, Polynomial.coeff_C_mul]
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (h1 n)
  rw [← hr, map_one, inv_one, Algebra.smul_def, mul_one]
  exact mem_Mq_mul (Submodule.subset_span rfl) r

theorem bd_mono {q r : ℂ[X]} (hq : q ≠ 0) (hr : r ≠ 0) {L : Rt} (h : Bd q L) : Bd (q * r) L :=
  fun n => Mq_mono q r hq hr (h n)

theorem smul_eq_mul_ιA (c : Aᵐᵒᵖ) (z : 𝒟) : c • z = z * ιA c.unop := by
  rw [← MulOpposite.op_unop c, op_smul_def]; rfl

/-- All elements of a realised `I` have coefficients in one `q⁻¹ ℂ[t]`. -/
theorem exists_bd_I {x : CElt} (hx : x.Realised) :
    ∃ q : ℂ[X], q ≠ 0 ∧ ∀ z ∈ x.I, ∃ Z : Rt, ιR Z = z ∧ Bd q Z := by
  classical
  obtain ⟨T, hT⟩ := x.frac.1
  have hTI : ∀ t ∈ T, t ∈ x.I := fun t ht => hT ▸ Submodule.subset_span ht
  have hgen : ∃ q : ℂ[X], q ≠ 0 ∧ ∀ t ∈ T, ∃ Z : Rt, ιR Z = t ∧ Bd q Z := by
    clear hT
    induction T using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, by simp⟩
    | insert t T _ ih =>
      obtain ⟨q, hq, hT'⟩ := ih (fun s hs => hTI s (Finset.mem_insert_of_mem hs))
      obtain ⟨Z, hZ⟩ := hx.1 t (hTI t (Finset.mem_insert_self _ _))
      obtain ⟨r, hr, hbr⟩ := exists_bd Z
      refine ⟨q * r, mul_ne_zero hq hr, fun s hs => ?_⟩
      rcases Finset.mem_insert.1 hs with rfl | hs
      · refine ⟨Z, hZ, fun n => ?_⟩
        rw [mul_comm]; exact bd_mono hr hq hbr n
      · obtain ⟨Z', hZ', hb⟩ := hT' s hs
        exact ⟨Z', hZ', bd_mono hq hr hb⟩
  obtain ⟨q, hq, hgen⟩ := hgen
  refine ⟨q, hq, fun z hz => ?_⟩
  rw [← hT] at hz
  induction hz using Submodule.span_induction with
  | mem z hz => exact hgen z hz
  | zero => exact ⟨0, map_zero _, bd_zero q⟩
  | add y z _ _ hy hz =>
    obtain ⟨Y, rfl, hY⟩ := hy
    obtain ⟨Z, rfl, hZ⟩ := hz
    exact ⟨Y + Z, map_add _ _ _, bd_add hY hZ⟩
  | smul c z _ hz =>
    obtain ⟨Z, rfl, hZ⟩ := hz
    refine ⟨Z * Found.jA c.unop, ?_, bd_mul_jA _ _ hZ⟩
    rw [smul_eq_mul_ιA, map_mul, Found.ιR_jA]

/-- K3, case `(ρ,σ) = (0,1)`: the leading coefficient of `L ∈ End(I) ∩ ℂ(t)[∂]` is in `ℂ[t]`,
for a realised element. -/
theorem K3_lead (x : CElt) (hx : x.Realised) (L : Rt) (hL : ιR L ∈ EndI x.I) (hL0 : L ≠ 0) :
    ∃ p : ℂ[X], lead L = algebraMap ℂ[X] Kt p := by
  obtain ⟨q, hq, hbd⟩ := exists_bd_I hx
  set S : Set Kt := {f | ∃ Z : Rt, ιR Z ∈ x.I ∧ Z ≠ 0 ∧ lead Z = f}
  set N := Submodule.span ℂ[X] S
  have hNle : N ≤ Mq q := by
    apply Submodule.span_le.2
    rintro _ ⟨Z, hZ, _, rfl⟩
    obtain ⟨Z', hZ', hb⟩ := hbd _ hZ
    rw [ιR_injective hZ'] at hb
    exact hb _
  have hNfg : N.FG := Submodule.FG.of_le (Submodule.fg_span_singleton _) hNle
  obtain ⟨_, s, hs, hsI⟩ := hx
  have hs' : algebraMap ℂ[X] Kt s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] Kt)).2 hs
  have hN0 : N ≠ ⊥ := by
    intro h
    have hmem : algebraMap ℂ[X] Kt s ∈ N := Submodule.subset_span
      ⟨ncR (algebraMap ℂ[X] Kt s), hsI, fun e => hs' (ncR_injective (by rw [e, map_zero])),
        lead_ncR hs'⟩
    rw [h, Submodule.mem_bot] at hmem
    exact hs' hmem
  have hstab : ∀ n ∈ N, lead L • n ∈ N := by
    intro n hn
    induction hn using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨Z, hZ, hZ0, rfl⟩ := hf
      refine Submodule.subset_span ⟨L * Z, ?_, mulR_ne_zero hL0 hZ0, ?_⟩
      · rw [map_mul]; exact hL _ hZ
      · rw [lead_mul hL0 hZ0, smul_eq_mul]
    | zero => rw [smul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
    | smul c y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ _ hy
  have hint : IsIntegral ℂ[X] (lead L) := isIntegral_of_smul_mem_submodule N hN0 hNfg _ hstab
  obtain ⟨p, hp⟩ := (IsIntegrallyClosed.isIntegral_iff (K := Kt)).1 hint
  exact ⟨p, hp.symm⟩

end DC1
