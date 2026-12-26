import DC1.H1B.Descent
import DC1.H1F.Root
import DC1.H1F.Unram
import DC1.H1F.Infty
import DC1.H1F.N5

/-!
# Assembly of `descent_steps123`

Consumes the nodes of `Descent.lean`; N5–N8 are taken from `DC1/H1F` (primed copies with identical
types).
-/

noncomputable section

namespace DC1.H1B

open DC1 DC1.HalfInt DC1.H1Band DC1.H1Poly Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

/-- Assembly of `descent_steps123` from the nodes N1–N8. -/
theorem descent_steps123_proof (hcov : H1Cover.CoverGm) (y : CElt) (a b a' b' e : ℕ)
    (hy : y.IsTypeF a b a' b' e) (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1)
    (X : XSide y a b a' b') (hη : Heta X.phiHat e) (h2 : 2 ≤ nRoots X.σ) (he : nRoots X.σ ≤ e)
    (G : ℂ[X]) (hG : LemGEq X.σ G a) (hz : dKt (zfun G X.σ a) ≠ 0) :
    ∃ T' V' : Rt, zPull (zfun G X.σ a) hz T' = gaugeR (omegaG X.T X.σ a) X.T ∧
      zPull (zfun G X.σ a) hz V' = gaugeR (omegaG X.T X.σ a) X.V := by
  have hy' := hy
  obtain ⟨-, -, -, -, -, -, -, ha0, hab, -, -, -, -, he2, -, -⟩ := hy'
  have hb : b = a * (e + 1) := H1Poly.b_eq_of_H1 hab hH
  have hσdeg : X.σ.natDegree = a * (e + 1) := X.degσ.trans hb
  replace ha0 : a ≠ 0 := ha0.ne'
  have hσ : X.σ ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hσdeg
    have : 0 < a * (e + 1) := Nat.mul_pos (Nat.pos_of_ne_zero ha0) (by omega)
    omega
  obtain ⟨g₀, hg, hσg⟩ := exists_g0 ha0 hσdeg hG h2 he
  obtain ⟨ζ, hζ, hζ0, m, h, hm, hT, hV, hsym⟩ := H1NF.normal_form_symbol y a b a' b' e hy X hη
  obtain ⟨pT, hpT⟩ := (zsum_bijective (zfun G X.σ a) hz).2 (gaugeR (omegaG X.T X.σ a) X.T)
  obtain ⟨pV, hpV⟩ := (zsum_bijective (zfun G X.σ a) hz).2 (gaugeR (omegaG X.T X.σ a) X.V)
  obtain ⟨F₀, hF₀def⟩ : ∃ F₀, F₀ = IntermediateField.adjoin ℂ (insert (zfun G X.σ a) (Set.range pT.coeff ∪ Set.range pV.coeff)) :=
    ⟨_, rfl⟩
  obtain ⟨hzU, hzo⟩ := H1F.z_infty' ha0 hσdeg hG h2
  obtain ⟨w, hwz⟩ : ∃ w, w = Ψ (zfun G X.σ a) - HahnSeries.C ((Ψ (zfun G X.σ a)).coeff 0) :=
    ⟨_, rfl⟩
  rw [← hwz] at hzo
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, HahnSeries.order_zero] at hzo; omega
  have hw : w ∈ ballLS 1 := by
    rw [mem_ballLS_iff hw0, hzo]; exact_mod_cast (show 1 ≤ e by omega)
  have hzχ := z_chi ha0 hσdeg hG hζ hζ0 hm hsym
  have hwχ : chiHom ζ hζ0 m h hm w = w := by
    rw [hwz, map_sub, hzχ, chiHom_C]
  have hF₀ : F₀ ≤ fixField ζ hζ0 m h hm := by
    rw [hF₀def, IntermediateField.adjoin_le_iff]
    rintro f (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hzχ
    · exact chi_coeff y a b a' b' e hy hH X G hG hz hζ hζ0 hm hT hV hsym _ (Or.inl rfl) pT hpT i
    · exact chi_coeff y a b a' b' e hy hH X G hG hz hζ hζ0 hm hT hV hsym _ (Or.inr rfl) pV hpV i
  have hinf : ∀ f ∈ F₀, ∃ φ : LS, Ψ f = psi w hw hw0 φ := fun f hf =>
    local_invariants (by omega) hζ hζ0 hm hw hw0 hzo hwχ (hF₀ hf)
  obtain ⟨d, s, hd, hsF, hsd, hFs⟩ := H1F.descent_field' hcov (zfun G X.σ a) hz F₀
    (hF₀def ▸ IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _))
    (fun x₀ hx₀ => H1F.zfun_finite_unramified' ha0 hσ hG x₀ hx₀) hzU w hwz hw hw0 hinf
  have hd1 : d = 1 := H1F.zfun_root_trivial' ha0 hσ hG hg hσg hd hsd
  subst hd1
  rw [pow_one] at hsd
  rw [hsd] at hFs
  have hF : F₀ ≤ (compK (zfun G X.σ a) hz).fieldRange := hFs.trans (adjoin_le_fieldRange (zfun G X.σ a) hz)
  have hmem : ∀ (p : Kt[X]) (hp : ∀ i, p.coeff i ∈ F₀), ∃ P : Rt, zPull (zfun G X.σ a) hz P = zsum (zfun G X.σ a) hz p :=
    fun p hp => zPull_of_range (zfun G X.σ a) hz p fun i => hF (hp i)
  obtain ⟨T', hT'⟩ := hmem pT fun i =>
    hF₀def ▸ IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
  obtain ⟨V', hV'⟩ := hmem pV fun i =>
    hF₀def ▸ IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩))
  exact ⟨T', V', hT'.trans hpT, hV'.trans hpV⟩

end DC1.H1B
