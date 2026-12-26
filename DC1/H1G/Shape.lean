import DC1.H1.Cyclic
import DC1.H1B.AtZero

/-!
# H1G: the node C4 `cyclic_shape` of `DC1/H1/Cyclic.lean`

`s = A/B` (reduced). From `s^d = z` and `z'/z = ℓ/G`: `d (A'B - AB') G = ℓ A B`. Hence the roots of
`G` (= the `e + 1` roots of `σ`, all simple) are exactly the roots of `A` and of `B`; at a (simple)
root of `A`, `d G' = ℓ`; at a root of `B` of multiplicity `n`, `-d n G' = ℓ`. At `∞`, `deg A = deg B`
and `deg (A - s(∞) B) = deg B - e`, so `deg A ≥ e`; counting gives one root `c₀` of `B`, with
`B = β (x - c₀)^e`, and `A - s(∞) B` constant. With `(a - M_c) G'(c) = a` this gives the
multiplicities `a - k` and `a + e k`.
-/

noncomputable section

namespace DC1.H1Cyc

open DC1 DC1.HalfInt DC1.H1B DC1.H1Poly Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

/-! ## Local analysis of `d (A'B - AB') G = ℓ A B` -/

section Local

variable {A B G : ℂ[X]} {d ℓ : ℂ}

theorem deriv_eval_of_root {G : ℂ[X]} {c : ℂ} (hG : G.IsRoot c) :
    ∃ G₁ : ℂ[X], G = (X - C c) * G₁ ∧ (derivative G).eval c = G₁.eval c := by
  refine ⟨G /ₘ (X - C c), (mul_divByMonic_eq_iff_isRoot.2 hG).symm, ?_⟩
  conv_lhs => rw [← mul_divByMonic_eq_iff_isRoot.2 hG]
  simp [derivative_mul]

/-- A root of `G` is a root of `A` or of `B`. -/
theorem root_AB_of_root_G (hℓ : ℓ ≠ 0)
    (h : C d * (derivative A * B - A * derivative B) * G = C ℓ * A * B) {c : ℂ}
    (hc : G.IsRoot c) : A.IsRoot c ∨ B.IsRoot c := by
  have := congrArg (eval c) h
  simp only [eval_mul, eval_C, hc.eq_zero, mul_zero] at this
  rcases mul_eq_zero.1 this.symm with h1 | h1
  · exact Or.inl ((mul_eq_zero.1 h1).resolve_left hℓ)
  · exact Or.inr h1

/-- At a simple root of `A` (not a root of `B`): `G(c) = 0` and `d G'(c) = ℓ`. -/
theorem star_zero (hd : d ≠ 0)
    (h : C d * (derivative A * B - A * derivative B) * G = C ℓ * A * B) {c : ℂ} {U : ℂ[X]}
    (hA : A = (X - C c) * U) (hU : U.eval c ≠ 0) (hB : B.eval c ≠ 0) :
    G.IsRoot c ∧ d * (derivative G).eval c = ℓ := by
  set W := derivative A * B - A * derivative B with hW
  have hWc : W.eval c = U.eval c * B.eval c := by
    simp [hW, hA, derivative_mul]
  have hGc : G.IsRoot c := by
    have := congrArg (eval c) h
    simp only [eval_mul, eval_C, hA, eval_sub, eval_X, sub_self, zero_mul, mul_zero] at this
    rw [hWc] at this
    have h2 : d * (U.eval c * B.eval c) ≠ 0 := mul_ne_zero hd (mul_ne_zero hU hB)
    exact (mul_eq_zero.1 this).resolve_left h2
  refine ⟨hGc, ?_⟩
  obtain ⟨G₁, hG₁, hG₁c⟩ := deriv_eval_of_root hGc
  have h3 : (X - C c) * (C d * W * G₁) = (X - C c) * (C ℓ * U * B) := by
    rw [hG₁, hA] at h; linear_combination h
  have h4 := mul_left_cancel₀ (X_sub_C_ne_zero c) h3
  have h5 := congrArg (eval c) h4
  simp only [eval_mul, eval_C] at h5
  rw [hWc] at h5
  rw [hG₁c]
  have h6 : U.eval c * B.eval c ≠ 0 := mul_ne_zero hU hB
  apply mul_right_cancel₀ h6
  linear_combination h5

/-- At a root of `B` of multiplicity `n + 1` (not a root of `A`): `G(c) = 0` and
`-d (n+1) G'(c) = ℓ`. -/
theorem star_pole (hd : d ≠ 0)
    (h : C d * (derivative A * B - A * derivative B) * G = C ℓ * A * B) {c : ℂ} {U : ℂ[X]} {n : ℕ}
    (hB : B = (X - C c) ^ (n + 1) * U) (hU : U.eval c ≠ 0) (hA : A.eval c ≠ 0) :
    G.IsRoot c ∧ -(d * (n + 1)) * (derivative G).eval c = ℓ := by
  set W₁ := (X - C c) * (derivative A * U - A * derivative U) - C ((n : ℂ) + 1) * A * U with hW₁
  have hW : derivative A * B - A * derivative B = (X - C c) ^ n * W₁ := by
    rw [hB, derivative_mul, derivative_X_sub_C_pow, hW₁]
    simp only [Nat.add_sub_cancel]
    push_cast
    rw [C_add, C_1]
    ring
  have hW₁c : W₁.eval c = -(((n : ℂ) + 1) * A.eval c * U.eval c) := by
    simp [hW₁]
  have hpow : (X - C c) ^ n ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero c)
  have h1 : (X - C c) ^ n * (C d * W₁ * G) = (X - C c) ^ n * (C ℓ * A * ((X - C c) * U)) := by
    rw [hW, hB] at h; linear_combination h
  have h2 := mul_left_cancel₀ hpow h1
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hGc : G.IsRoot c := by
    have := congrArg (eval c) h2
    simp only [eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, mul_zero] at this
    rw [hW₁c] at this
    have h3 : d * -(((n : ℂ) + 1) * A.eval c * U.eval c) ≠ 0 :=
      mul_ne_zero hd (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hn hA) hU))
    exact (mul_eq_zero.1 this).resolve_left h3
  refine ⟨hGc, ?_⟩
  obtain ⟨G₁, hG₁, hG₁c⟩ := deriv_eval_of_root hGc
  have h3 : (X - C c) * (C d * W₁ * G₁) = (X - C c) * (C ℓ * A * U) := by
    rw [hG₁] at h2; linear_combination h2
  have h4 := mul_left_cancel₀ (X_sub_C_ne_zero c) h3
  have h5 := congrArg (eval c) h4
  simp only [eval_mul, eval_C] at h5
  rw [hW₁c] at h5
  rw [hG₁c]
  have h6 : A.eval c * U.eval c ≠ 0 := mul_ne_zero hA hU
  apply mul_right_cancel₀ h6
  linear_combination h5

end Local

/-! ## `(a - M_c) G'(c) = a` -/

theorem G_deriv_sigma_root {σ G : ℂ[X]} {a : ℕ} (hσ : σ ≠ 0) (hG : LemGEq σ G a) {c : ℂ}
    (hc : σ.IsRoot c) (hGc : G.IsRoot c) :
    ((a : ℂ) - rootMultiplicity c σ) * (derivative G).eval c = a := by
  obtain ⟨σ₁, hσ₁, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd σ hσ c
  have hσ₁c : σ₁.eval c ≠ 0 := fun h => hndvd (dvd_iff_isRoot.2 h)
  have hM : 0 < rootMultiplicity c σ := (rootMultiplicity_pos hσ).2 hc
  obtain ⟨M', hM'⟩ : ∃ M', rootMultiplicity c σ = M' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hM).symm⟩
  rw [hM'] at hσ₁ ⊢
  obtain ⟨G₁, hG₁, hG₁c⟩ := deriv_eval_of_root hGc
  have edσ : derivative σ = C ((M' : ℂ) + 1) * (X - C c) ^ M' * σ₁ +
      (X - C c) ^ (M' + 1) * derivative σ₁ := by
    rw [hσ₁, derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel]
    push_cast; ring
  have key : (X - C c) ^ (M' + 1) * (C (a : ℂ) * σ₁ * derivative G -
      C ((M' : ℂ) + 1) * σ₁ * G₁ - (X - C c) * derivative σ₁ * G₁ - C (a : ℂ) * σ₁) = 0 := by
    unfold LemGEq at hG
    linear_combination hG - (C (a : ℂ) * derivative G - C (a : ℂ)) * hσ₁ +
      (X - C c) * G₁ * edσ + derivative σ * hG₁
  have k2 := (mul_eq_zero.1 key).resolve_left (pow_ne_zero _ (X_sub_C_ne_zero c))
  have k3 := congrArg (eval c) k2
  simp only [eval_sub, eval_mul, eval_C, eval_X, sub_self, zero_mul, eval_zero] at k3
  rw [← hG₁c] at k3
  push_cast
  apply mul_left_cancel₀ hσ₁c
  linear_combination k3

/-! ## `Ψ` of polynomials; the factorisation of `σ` -/

theorem order_Ψ_poly {p : ℂ[X]} (hp : p ≠ 0) : (Ψ (ι p)).order = -(p.natDegree : ℤ) := by
  rw [Ψ_poly]
  have hne : φinf p ≠ 0 := fun h => hp (φinf_injective (by rw [h, map_zero]))
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) ((mem_ballLS_iff hne).1 ?_)
  · rw [φinf_coeff]; exact leadingCoeff_ne_zero.2 hp
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
    rw [φinf_coeff]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem Ψ_constK (c : ℂ) : Ψ (algebraMap ℂ Kt c) = HahnSeries.C c := by
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Ψ_poly, Polynomial.algebraMap_eq]
  simp [φinf]

theorem ι_C (c : ℂ) : ι (C c) = algebraMap ℂ Kt c := by
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Kt, Polynomial.algebraMap_eq]

theorem sigma_prod {σ : ℂ[X]} :
    σ = C σ.leadingCoeff * ∏ c ∈ σ.roots.toFinset, (X - C c) ^ rootMultiplicity c σ := by
  classical
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := σ)
    IsAlgClosed.card_roots_eq_natDegree]
  congr 1
  rw [Finset.prod_multiset_map_count]
  exact Finset.prod_congr rfl fun c _ => by rw [count_roots]

/-! ## C4 -/

/-- **C4** (`DC1.H1Cyc.cyclic_shape`). -/
theorem cyclic_shape' {σ G : ℂ[X]} {a e d : ℕ} (ha : 1 ≤ a) (he : 2 ≤ e)
    (hσdeg : σ.natDegree = a * (e + 1)) (hn : nRoots σ = e + 1) (hG : H1Poly.LemGEq σ G a)
    (hd : 0 < d) {s : Kt} (hs : s ^ d = zfun G σ a)
    (hsq : Squarefree (IsFractionRing.num ℂ[X] s)) (hU : IsU0 (Ψ s))
    (ho : (Ψ s - HahnSeries.C ((Ψ s).coeff 0)).order = (e : ℤ)) :
    ∃ (c₀ s₁ κ κ' σ₀ : ℂ) (k : ℕ), 1 ≤ k ∧ k < a ∧ κ ≠ 0 ∧ κ' ≠ 0 ∧
      s = algebraMap ℂ Kt s₁ + algebraMap ℂ Kt κ / ι ((Polynomial.X - C c₀) ^ e) ∧
      σ = C σ₀ * (Polynomial.X - C c₀) ^ (a + e * k) *
        ((Polynomial.X - C c₀) ^ e - C κ') ^ (a - k) := by
  classical
  have ha0 : a ≠ 0 := by omega
  have ha' : 0 < a := by omega
  have hpos : 0 < σ.natDegree := by rw [hσdeg]; positivity
  have hσ : σ ≠ 0 := by rintro rfl; simp at hpos
  have hG0 := G_ne_zero ha0 hσ hG
  -- the roots of `G`
  have hdegG : G.natDegree = e + 1 := by
    rcases natDegree_of_lemG ha0 hpos hG with h | h
    · have := nRoots_le_of_lemG ha0 hpos hG
      unfold nRoots at hn; omega
    · rw [hσdeg] at h
      exact Nat.eq_of_mul_eq_mul_left ha' h
  have hndG : G.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro c; rw [count_roots]; exact G_simple_root ha0 hσ hG hG0 c
  have hcardG : G.roots.toFinset.card = e + 1 := by
    rw [Multiset.toFinset_card_of_nodup hndG, IsAlgClosed.card_roots_eq_natDegree, hdegG]
  have hsub : σ.roots.toFinset ⊆ G.roots.toFinset := by
    intro c hc
    rw [Multiset.mem_toFinset, mem_roots hσ] at hc
    rw [Multiset.mem_toFinset, mem_roots hG0]
    exact root_of_lemG ha0 hpos hG hc
  have hRG : σ.roots.toFinset = G.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by unfold nRoots at hn; omega)
  have memR : ∀ c, c ∈ σ.roots.toFinset ↔ G.IsRoot c := by
    intro c; rw [hRG, Multiset.mem_toFinset, mem_roots hG0]
  have memσ : ∀ c, c ∈ σ.roots.toFinset ↔ σ.IsRoot c := by
    intro c; rw [Multiset.mem_toFinset, mem_roots hσ]
  -- `s = A / B`
  set A := IsFractionRing.num ℂ[X] s with hAdef
  set B : ℂ[X] := ((IsFractionRing.den ℂ[X] s) : ℂ[X]) with hBdef
  have hB0 : B ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den ℂ[X] s).2
  have hsAB : s = ι A / ι B := (IsFractionRing.mk'_num_den' ℂ[X] s).symm
  have hz0 := zfun_ne_zero ha' hσ hG
  have hs0 : s ≠ 0 := by rintro rfl; rw [zero_pow hd.ne'] at hs; exact hz0 hs.symm
  have hA0 : A ≠ 0 := fun h => hs0 (IsFractionRing.eq_zero_of_num_eq_zero h)
  have hιB : ι B ≠ 0 := Found.algebraMap_ne_zero hB0
  have hcop : ∀ c, A.IsRoot c → ¬ B.IsRoot c := by
    intro c hA hB
    exact not_isUnit_X_sub_C c
      (IsFractionRing.num_den_reduced ℂ[X] s (dvd_iff_isRoot.2 hA) (dvd_iff_isRoot.2 hB))
  -- the identity `d (A'B - AB') G = ℓ A B`
  set ℓ := ell σ a with hℓdef
  have hℓ : 0 < ℓ := ell_pos ha'
  have hιG : ι G ≠ 0 := Found.algebraMap_ne_zero hG0
  have h1 : (d : Kt) * dKt s * ι G = s * ℓ := by
    have e1 := dKt_zfun ha' hσ hG
    rw [← hs, Derivation.leibniz_pow] at e1
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel] at e1
    rw [eq_div_iff hιG] at e1
    apply mul_left_cancel₀ (pow_ne_zero d' hs0)
    push_cast at e1 ⊢
    linear_combination e1
  have hstar : C (d : ℂ) * (derivative A * B - A * derivative B) * G = C (ℓ : ℂ) * A * B := by
    apply IsFractionRing.injective ℂ[X] Kt
    simp only [map_mul, map_sub, map_natCast, ← dKt_poly]
    rw [hsAB, Derivation.leibniz_div] at h1
    simp only [smul_eq_mul] at h1
    field_simp at h1
    linear_combination h1
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hsepA : A.roots.Nodup := nodup_roots (PerfectField.separable_iff_squarefree.2 hsq)
  have hmA : ∀ c, rootMultiplicity c A ≤ 1 := fun c => by
    rw [← count_roots]; exact Multiset.nodup_iff_count_le_one.1 hsepA c
  have atA : ∀ c, A.IsRoot c → G.IsRoot c ∧ (d : ℂ) * (derivative G).eval c = ℓ := by
    intro c hc
    obtain ⟨U, hU', hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A hA0 c
    have hm1 : rootMultiplicity c A = 1 :=
      le_antisymm (hmA c) ((rootMultiplicity_pos hA0).2 hc)
    rw [hm1, pow_one] at hU'
    exact star_zero hd0 hstar hU' (fun h => hndvd (dvd_iff_isRoot.2 h)) (hcop c hc)
  have atB : ∀ c, B.IsRoot c →
      G.IsRoot c ∧ -((d : ℂ) * (rootMultiplicity c B : ℂ)) * (derivative G).eval c = ℓ := by
    intro c hc
    obtain ⟨U, hU', hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd B hB0 c
    obtain ⟨n, hn'⟩ : ∃ n, rootMultiplicity c B = n + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos ((rootMultiplicity_pos hB0).2 hc)).symm⟩
    rw [hn'] at hU' ⊢
    have := star_pole hd0 hstar hU' (fun h => hndvd (dvd_iff_isRoot.2 h)) (fun h => hcop c h hc)
    push_cast
    exact this
  -- at `∞`
  have hΨB0 : Ψ (ι B) ≠ 0 := (map_ne_zero Ψ).2 hιB
  have hdegAB : A.natDegree = B.natDegree := by
    have hm : Ψ s * Ψ (ι B) = Ψ (ι A) := by rw [← map_mul, hsAB, div_mul_cancel₀ _ hιB]
    have := congrArg HahnSeries.order hm
    rw [HahnSeries.order_mul hU.ne_zero hΨB0, hU.order, order_Ψ_poly hB0, order_Ψ_poly hA0] at this
    omega
  set c₁ := (Ψ s).coeff 0 with hc₁def
  set R := A - C c₁ * B with hRdef
  have hsR : s - algebraMap ℂ Kt c₁ = ι R / ι B := by
    rw [hsAB, hRdef, map_sub, map_mul, ι_C]
    field_simp
  have hΨR : Ψ s - HahnSeries.C c₁ = Ψ (s - algebraMap ℂ Kt c₁) := by rw [map_sub, Ψ_constK]
  have hR0 : R ≠ 0 := by
    intro h
    rw [hΨR, hsR, h, map_zero, zero_div, map_zero, HahnSeries.order_zero] at ho
    omega
  have hdegR : R.natDegree + e = B.natDegree := by
    have hm : Ψ (s - algebraMap ℂ Kt c₁) * Ψ (ι B) = Ψ (ι R) := by
      rw [← map_mul, hsR, div_mul_cancel₀ _ hιB]
    have hne : Ψ (s - algebraMap ℂ Kt c₁) ≠ 0 := by
      rw [hsR]; exact (map_ne_zero Ψ).2 (div_ne_zero (Found.algebraMap_ne_zero hR0) hιB)
    have := congrArg HahnSeries.order hm
    rw [HahnSeries.order_mul hne hΨB0, ← hΨR, ho, order_Ψ_poly hB0, order_Ψ_poly hR0] at this
    omega
  -- counting
  set RA := A.roots.toFinset with hRAdef
  set RB := B.roots.toFinset with hRBdef
  have hcardA : RA.card = A.natDegree := by
    rw [hRAdef, Multiset.toFinset_card_of_nodup hsepA, IsAlgClosed.card_roots_eq_natDegree]
  have hdisj : Disjoint RA RB := by
    rw [Finset.disjoint_left]
    intro c hA hB
    rw [hRAdef, Multiset.mem_toFinset, mem_roots hA0] at hA
    rw [hRBdef, Multiset.mem_toFinset, mem_roots hB0] at hB
    exact hcop c hA hB
  have hunion : RA ∪ RB = σ.roots.toFinset := by
    ext c
    rw [Finset.mem_union, memR, hRAdef, hRBdef, Multiset.mem_toFinset, mem_roots hA0,
      Multiset.mem_toFinset, mem_roots hB0]
    constructor
    · rintro (h | h)
      · exact (atA c h).1
      · exact (atB c h).1
    · intro h; exact root_AB_of_root_G hℓ0 hstar h
  have hcard : RA.card + RB.card = e + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]; unfold nRoots at hn; exact hn
  have hRBpos : 1 ≤ RB.card := by
    have hBdeg : 0 < B.natDegree := by omega
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root B (by
      rw [degree_eq_natDegree hB0]; exact_mod_cast hBdeg.ne')
    exact Finset.card_pos.2 ⟨c, by rw [hRBdef, Multiset.mem_toFinset, mem_roots hB0]; exact hc⟩
  have hRB1 : RB.card = 1 := by omega
  have hRAe : RA.card = e := by omega
  have hBe : B.natDegree = e := by omega
  have hAe : A.natDegree = e := by omega
  have hR0deg : R.natDegree = 0 := by omega
  obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.1 hRB1
  have hc₀B : B.IsRoot c₀ := by
    have : c₀ ∈ RB := by rw [hc₀]; exact Finset.mem_singleton_self _
    rwa [hRBdef, Multiset.mem_toFinset, mem_roots hB0] at this
  have hc₀A : c₀ ∉ RA := fun h => Finset.disjoint_left.1 hdisj h (by rw [hc₀]; exact Finset.mem_singleton_self _)
  -- `B = lB (x - c₀)^e`
  have hBroots : B.roots = Multiset.replicate e c₀ := by
    apply Multiset.eq_replicate.2
    refine ⟨by rw [IsAlgClosed.card_roots_eq_natDegree, hBe], fun b hb => ?_⟩
    have : b ∈ RB := by rw [hRBdef]; exact Multiset.mem_toFinset.2 hb
    rw [hc₀, Finset.mem_singleton] at this; exact this
  set lB := B.leadingCoeff with hlBdef
  have hlB : lB ≠ 0 := leadingCoeff_ne_zero.2 hB0
  have hBf : B = C lB * (X - C c₀) ^ e := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := B)
      IsAlgClosed.card_roots_eq_natDegree]
    rw [hBroots, Multiset.map_replicate, Multiset.prod_replicate]
  -- `A - c₁ B = γ`
  set γ := R.coeff 0 with hγdef
  have hRf : R = C γ := eq_C_of_natDegree_eq_zero hR0deg
  have hγ : γ ≠ 0 := by intro h; apply hR0; rw [hRf, h, map_zero]
  have hAf : A = C γ + C (c₁ * lB) * (X - C c₀) ^ e := by
    have : A = R + C c₁ * B := by rw [hRdef]; ring
    rw [this, hRf, hBf, C_mul]; ring
  have hc₁ : c₁ ≠ 0 := hU.2
  -- multiplicities
  have hσroot : ∀ c, G.IsRoot c → σ.IsRoot c := fun c h => (memσ c).1 ((memR c).2 h)
  have Mzero : ∀ c ∈ RA, ((a : ℤ) - rootMultiplicity c σ) * ℓ = a * d := by
    intro c hc
    rw [hRAdef, Multiset.mem_toFinset, mem_roots hA0] at hc
    obtain ⟨hGc, hdG⟩ := atA c hc
    have h2 := G_deriv_sigma_root hσ hG (hσroot c hGc) hGc
    have h3 : ((a : ℂ) - rootMultiplicity c σ) * ℓ = a * d := by
      linear_combination (-((a : ℂ) - rootMultiplicity c σ)) * hdG + (d : ℂ) * h2
    exact_mod_cast h3
  have hmB : rootMultiplicity c₀ B = e := by
    rw [hBf, rootMultiplicity_mul (hBf ▸ hB0), rootMultiplicity_C, rootMultiplicity_X_sub_C_pow,
      zero_add]
  have Mpole : ((a : ℤ) - rootMultiplicity c₀ σ) * ℓ = -(d * e * a) := by
    obtain ⟨hGc, hdG⟩ := atB c₀ hc₀B
    rw [hmB] at hdG
    have h2 := G_deriv_sigma_root hσ hG (hσroot c₀ hGc) hGc
    have h3 : ((a : ℂ) - rootMultiplicity c₀ σ) * ℓ = -(d * e * a) := by
      linear_combination (-((a : ℂ) - rootMultiplicity c₀ σ)) * hdG - (d : ℂ) * e * h2
    exact_mod_cast h3
  obtain ⟨c', hc'⟩ : RA.Nonempty := Finset.card_pos.1 (by omega)
  set M' := rootMultiplicity c' σ with hM'def
  have hM'1 : 1 ≤ M' := by
    have hc'' := hc'
    rw [hRAdef, Multiset.mem_toFinset, mem_roots hA0] at hc''
    exact (rootMultiplicity_pos hσ).2 (hσroot c' (atA c' hc'').1)
  have hM'a : M' < a := by
    have h := Mzero c' hc'
    have hpos' : (0 : ℤ) < a * d := by positivity
    by_contra hcon
    push_neg at hcon
    have : ((a : ℤ) - M') ≤ 0 := by omega
    have : ((a : ℤ) - M') * ℓ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this (by positivity)
    linarith
  set k := a - M' with hkdef
  have hk1 : 1 ≤ k := by omega
  have hka : k < a := by omega
  have hkZ : (k : ℤ) = a - M' := by rw [hkdef]; push_cast [Nat.cast_sub hM'a.le]; ring
  have hℓZ : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hMall : ∀ c ∈ RA, rootMultiplicity c σ = a - k := by
    intro c hc
    have h := (Mzero c hc).trans (Mzero c' hc').symm
    have h2 := mul_right_cancel₀ hℓZ h
    have : (rootMultiplicity c σ : ℤ) = M' := by linarith
    rw [hkdef]; omega
  have hM0 : rootMultiplicity c₀ σ = a + e * k := by
    have h := Mpole
    have hk' : (k : ℤ) * ℓ = a * d := by rw [hkZ]; exact Mzero c' hc'
    have h2 : ((a : ℤ) - rootMultiplicity c₀ σ) * ℓ = (-(e * k : ℤ)) * ℓ := by
      rw [h]; linear_combination (e : ℤ) * hk'
    have h3 := mul_right_cancel₀ hℓZ h2
    have : (rootMultiplicity c₀ σ : ℤ) = a + e * k := by linarith
    exact_mod_cast this
  -- the product over the roots of `A`
  set lA := A.leadingCoeff with hlAdef
  have hlA : lA ≠ 0 := leadingCoeff_ne_zero.2 hA0
  have hAprod : A = C lA * ∏ c ∈ RA, (X - C c) := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := A)
      IsAlgClosed.card_roots_eq_natDegree]
    rw [hRAdef, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.2 hsepA]
  have hpe : ((X - C c₀) ^ e).coeff e = 1 := by
    have hm := (monic_X_sub_C c₀).pow e
    have hnd : ((X - C c₀) ^ e).natDegree = e := by
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    have := hm.coeff_natDegree; rwa [hnd] at this
  have hlAeq : lA = c₁ * lB := by
    have h := congrArg (fun p => p.coeff e) hAf
    simp only [coeff_add, coeff_C, coeff_C_mul, hpe, mul_one] at h
    rw [if_neg (by omega), zero_add] at h
    rw [hlAdef, leadingCoeff, hAe]; exact h
  have hP : ∏ c ∈ RA, (X - C c) = (X - C c₀) ^ e - C (-(γ / lA)) := by
    apply mul_left_cancel₀ (C_ne_zero.2 hlA)
    rw [← hAprod, hAf, ← hlAeq, C_neg]
    have e3 : C lA * C (γ / lA) = C γ := by rw [← C_mul, mul_div_cancel₀ _ hlA]
    linear_combination -e3
  refine ⟨c₀, c₁, γ / lB, -(γ / lA), σ.leadingCoeff, k, hk1, hka,
    div_ne_zero hγ hlB, neg_ne_zero.2 (div_ne_zero hγ hlA), ?_, ?_⟩
  · have hpow : ι ((X - C c₀) ^ e) ≠ 0 :=
      Found.algebraMap_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero c₀))
    rw [hsAB, hAf, hBf]
    simp only [map_add, map_mul, ι_C, map_div₀]
    have : algebraMap ℂ Kt lB ≠ 0 := (_root_.map_ne_zero _).2 hlB
    field_simp
    ring
  · have hσset : σ.roots.toFinset = insert c₀ RA := by
      rw [← hunion, hc₀, Finset.union_comm, Finset.insert_eq]
    conv_lhs => rw [sigma_prod (σ := σ)]
    rw [hσset, Finset.prod_insert hc₀A, hM0,
      Finset.prod_congr rfl fun c hc => by rw [hMall c hc], Finset.prod_pow, hP]
    ring

end DC1.H1Cyc
