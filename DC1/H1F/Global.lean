import DC1.H1F.Infty

/-!
# N5, steps 1 and 4: Lüroth for `ℂ(z) ⊂ F₀ ⊂ ℂ(x)`, and the Kummer generator
-/

noncomputable section

namespace DC1.H1F

open DC1 Polynomial

/-- `toRat` as a `ℂ`-algebra equivalence. -/
def toRatC : Kt ≃ₐ[ℂ] RatFunc ℂ := toRat.restrictScalars ℂ

theorem const_of_dKt {z : Kt} (hz : dKt z ≠ 0) (c : ℂ) : z ≠ algebraMap ℂ Kt c := by
  rintro rfl; exact hz (dKt.map_algebraMap c)

theorem transcendental_of_equiv {s : Kt} {g : RatFunc ℂ} (hg : Transcendental ℂ g)
    (hs : toRatC s = g) : Transcendental ℂ s := by
  rintro ⟨p, hp, h⟩
  apply hg
  refine ⟨p, hp, ?_⟩
  rw [← hs, show toRatC s = (toRatC : Kt →ₐ[ℂ] RatFunc ℂ) s from rfl, aeval_algHom_apply, h,
    map_zero]

theorem luroth_gen {z : Kt} (hz : dKt z ≠ 0) {F₀ : IntermediateField ℂ Kt} (hzF : z ∈ F₀) :
    ∃ s : Kt, Transcendental ℂ s ∧ s ∈ F₀ ∧ F₀ = IntermediateField.adjoin ℂ {s} ∧
      ∃ A B : ℂ[X], IsCoprime A B ∧ B ≠ 0 ∧ z * aeval s B = aeval s A := by
  set f : Kt →ₐ[ℂ] RatFunc ℂ := (toRatC : Kt →ₐ[ℂ] RatFunc ℂ)
  have hfi : Function.Injective f := toRatC.injective
  set E := F₀.map f
  have hzE : f z ∈ E := ⟨z, hzF, rfl⟩
  have hE : E ≠ ⊥ := by
    intro h
    rw [h, IntermediateField.mem_bot] at hzE
    obtain ⟨c, hc⟩ := hzE
    apply const_of_dKt hz c
    apply hfi
    rw [← hc]; exact (f.commutes c).symm
  set g := RatFunc.Luroth.generator E
  have hg := RatFunc.Luroth.transcendental_generator hE
  set s := toRatC.symm g
  have hsg : toRatC s = g := toRatC.apply_symm_apply g
  have hs : Transcendental ℂ s := transcendental_of_equiv hg hsg
  have hmem : ∀ y : Kt, y ∈ F₀ ↔ f y ∈ E := fun y =>
    ⟨fun hy => ⟨y, hy, rfl⟩, fun ⟨y', hy', e⟩ => hfi e ▸ hy'⟩
  have hadj : (IntermediateField.adjoin ℂ {s}).map f = IntermediateField.adjoin ℂ {g} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    exact congrArg (fun u => IntermediateField.adjoin ℂ {u}) hsg
  have hmem' : ∀ y : Kt, y ∈ IntermediateField.adjoin ℂ {s} ↔ f y ∈ IntermediateField.adjoin ℂ {g} :=
    fun y => by
      rw [← hadj]
      exact ⟨fun hy => ⟨y, hy, rfl⟩, fun ⟨y', hy', e⟩ => hfi e ▸ hy'⟩
  have hEg : E = IntermediateField.adjoin ℂ {g} := RatFunc.Luroth.eq_adjoin_generator
  have hF : F₀ = IntermediateField.adjoin ℂ {s} := by
    ext y; rw [hmem, hmem', hEg]
  have hsF : s ∈ F₀ := by
    rw [hF]; exact IntermediateField.mem_adjoin_simple_self ℂ s
  refine ⟨s, hs, hsF, hF, ?_⟩
  set R := (RatFunc.Luroth.algEquiv hE).symm ⟨f z, hzE⟩
  have hR : ((RatFunc.Luroth.algEquiv hE R : E) : RatFunc ℂ) = f z := by
    simp [R]
  rw [RatFunc.Luroth.algEquiv_apply] at hR
  refine ⟨R.num, R.denom, RatFunc.isCoprime_num_denom R, RatFunc.denom_ne_zero R, ?_⟩
  have hB : aeval s R.denom ≠ 0 := fun h => hs ⟨_, RatFunc.denom_ne_zero R, h⟩
  have hgB : aeval g R.denom ≠ 0 := fun h => hg ⟨_, RatFunc.denom_ne_zero R, h⟩
  apply hfi
  rw [map_mul]
  change toRatC z * toRatC (aeval s R.denom) = toRatC (aeval s R.num)
  rw [← aeval_algHom_apply, ← aeval_algHom_apply]
  change f z * _ = _
  rw [← hR]
  change aeval g R.num / aeval g R.denom * aeval (toRatC s) R.denom = aeval (toRatC s) R.num
  rw [hsg, div_mul_cancel₀ _ hgB]

theorem nonconst {z s : Kt} (hz : dKt z ≠ 0) {A B : ℂ[X]} (hB : aeval s B ≠ 0)
    (hAB : z * aeval s B = aeval s A) : 1 ≤ max A.natDegree B.natDegree := by
  by_contra h
  push Not at h
  have hA0 : A.natDegree = 0 := by omega
  have hB0 : B.natDegree = 0 := by omega
  rw [eq_C_of_natDegree_eq_zero hA0, eq_C_of_natDegree_eq_zero hB0, aeval_C, aeval_C] at hAB
  rw [eq_C_of_natDegree_eq_zero hB0, aeval_C] at hB
  apply const_of_dKt hz (A.coeff 0 / B.coeff 0)
  rw [map_div₀, eq_div_iff hB, hAB]

theorem kummer_step {F₀ : IntermediateField ℂ Kt} {s z : Kt} (hsF : s ∈ F₀)
    (hs : Transcendental ℂ s) (hF : F₀ = IntermediateField.adjoin ℂ {s}) {A B : ℂ[X]}
    (hB0 : B ≠ 0) (hAB : z * aeval s B = aeval s A) {c : ℂ} {d : ℕ} {α β γ δ : ℂ} (hc : c ≠ 0)
    (hd : 0 < d) (hdet : α * δ - β * γ ≠ 0)
    (heq : A * (C γ * X + C δ) ^ d = C c * (C α * X + C β) ^ d * B) :
    ∃ (d : ℕ) (s' : Kt), 0 < d ∧ s' ∈ F₀ ∧ s' ^ d = z ∧ F₀ ≤ IntermediateField.adjoin ℂ {s'} := by
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq c hd
  have hκ0 : κ ≠ 0 := by rintro rfl; rw [zero_pow hd.ne'] at hκ; exact hc hκ.symm
  set a : ℂ → Kt := ⇑(algebraMap ℂ Kt)
  have hBs : aeval s B ≠ 0 := fun h => hs ⟨B, hB0, h⟩
  have hlin : ∀ u v : ℂ, (u ≠ 0 ∨ v ≠ 0) → a u * s + a v ≠ 0 := by
    intro u v huv h
    apply hs
    refine ⟨C u * X + C v, ?_, ?_⟩
    · intro h0
      have h1 := congrArg (coeff · 1) h0
      have h2 := congrArg (coeff · 0) h0
      simp at h1 h2
      rcases huv with h' | h' <;> simp_all
    · simp only [map_add, map_mul, aeval_C, aeval_X]; exact h
  have hγδ : a γ * s + a δ ≠ 0 := hlin γ δ (by
    by_contra h; push Not at h; apply hdet; rw [h.1, h.2]; ring)
  set m := (a α * s + a β) / (a γ * s + a δ) with hm
  have hz : z = a c * m ^ d := by
    have h := congrArg (aeval s) heq
    simp only [map_mul, map_pow, map_add, aeval_C, aeval_X] at h
    apply mul_right_cancel₀ hBs
    rw [hAB, hm, div_pow]
    have e : a c * ((a α * s + a β) ^ d / (a γ * s + a δ) ^ d) * aeval s B =
        a c * (a α * s + a β) ^ d * aeval s B / (a γ * s + a δ) ^ d := by ring
    rw [e, eq_div_iff (pow_ne_zero _ hγδ)]
    exact h
  have hmF : ∀ K : IntermediateField ℂ Kt, s ∈ K → m ∈ K := fun K hK =>
    K.div_mem (K.add_mem (K.mul_mem (K.algebraMap_mem α) hK) (K.algebraMap_mem β))
      (K.add_mem (K.mul_mem (K.algebraMap_mem γ) hK) (K.algebraMap_mem δ))
  refine ⟨d, a κ * m, hd, F₀.mul_mem (F₀.algebraMap_mem κ) (hmF F₀ hsF), ?_, ?_⟩
  · rw [hz, mul_pow, ← map_pow, hκ]
  · rw [hF, IntermediateField.adjoin_simple_le_iff]
    set K := IntermediateField.adjoin ℂ {a κ * m}
    have hm' : m ∈ K := by
      have h1 : a κ * m ∈ K := IntermediateField.mem_adjoin_simple_self ℂ _
      have h2 : m = a κ⁻¹ * (a κ * m) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ0, map_one, one_mul]
      rw [h2]; exact K.mul_mem (K.algebraMap_mem _) h1
    have hrel : m * (a γ * s + a δ) = a α * s + a β := div_mul_cancel₀ _ hγδ
    have hden : a α - a γ * m ≠ 0 := by
      intro h0
      have h1 : a δ * m - a β = 0 := by linear_combination hrel + s * h0
      apply hdet
      apply (algebraMap ℂ Kt).injective
      simp only [map_sub, map_mul, map_zero]
      change a α * a δ - a β * a γ = 0
      linear_combination a δ * h0 + a γ * h1
    have hs' : s = (a δ * m - a β) / (a α - a γ * m) := by
      rw [eq_div_iff hden]; linear_combination -hrel
    rw [hs']
    exact K.div_mem (K.sub_mem (K.mul_mem (K.algebraMap_mem δ) hm') (K.algebraMap_mem β))
      (K.sub_mem (K.algebraMap_mem α) (K.mul_mem (K.algebraMap_mem γ) hm'))

end DC1.H1F
