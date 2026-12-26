import DC1.Indicial.NoLog
import DC1.Indicial.LogBridge

/-!
# Theorem `C:thm:e1` on `ℂ(t)[∂]` (`d ≤ w`)

`P, Q ∈ ℂ(t)[∂]`, `[P, Q] = 1`, `t = 0` regular singular of full degree for `P` with lowest
shift `-w < 0`, lowest shifts of `B ∖ 0` generating `ℤ`. Then `ord P ≤ w`:
all roots of `f` lie in one class `β₀ + ℤ` (`roots_one_class`); there are no logarithmic
solutions (`no_log` and lemma `logU2`: `d/dL` vanishes on the solutions); so the formal count
(`fuchs_class`) gives `d` log-free solutions, all in the lattice `S(β₀)`, on which
`dim ker P = w` (`lem_surj_lattice`).
-/

noncomputable section

namespace DC1.Indicial

open DC1 Polynomial DualNumber TrivSqZeroExt

local notation "R" => DualNumber ℂ

/-- `a + ε b ↦ a L + b`. -/
def phiL : R →ₗ[ℂ] ℂ[X] where
  toFun r := fst r • X + C (snd r)
  map_add' r s := by simp [add_smul]; ring
  map_smul' c r := by simp [smul_add, smul_smul, C_mul, smul_eq_C_mul]; ring

/-- `p ↦ p₁ + ε p₀`. -/
def xiL : ℂ[X] →ₗ[ℂ] R where
  toFun p := algebraMap ℂ R (p.coeff 1) + p.coeff 0 • ε
  map_add' p q := by simp [add_smul]; abel
  map_smul' c p := by
    simp only [coeff_smul, smul_eq_mul, map_mul, RingHom.id_apply, smul_add, mul_smul]
    rw [← Algebra.smul_def]

theorem phiL_intertwine (β : ℂ) (r : R) : phiL (scalN (bE β) r) = logN β (phiL r) := by
  simp only [phiL, scalN, bE, logN, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulLeft_apply,
    LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
  simp [algebraMap_eq_inl, derivative_smul, smul_eq_C_mul]
  ring

theorem phiL_injective : Function.Injective phiL := by
  intro r s h
  have h1 := congrArg (fun p => p.coeff 1) h
  have h0 := congrArg (fun p => p.coeff 0) h
  simp [phiL] at h1 h0
  ext
  · exact h1
  · exact h0

theorem phiL_xiL {p : ℂ[X]} (hp : p.natDegree ≤ 1) : phiL (xiL p) = p := by
  ext j
  simp only [phiL, xiL, LinearMap.coe_mk, AddHom.coe_mk, fst_add, snd_add, coeff_add,
    coeff_smul, coeff_X, coeff_C, smul_eq_mul]
  rcases j with _ | _ | j
  · simp [algebraMap_eq_inl]
  · simp [algebraMap_eq_inl]
  · have : p.coeff (j + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [this]

theorem mapT_inj {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {ψ : V →ₗ[ℂ] V'} (h : Function.Injective ψ) : Function.Injective (mapT ψ) := by
  intro u v huv
  apply TV.ext; intro n; apply h
  have := congrArg (fun z => cf z n) huv
  simpa using this

/-- Lemma `logU2` + `prop:log` (`e = 1`): `d/dL` vanishes on the formal solutions at `β`. -/
theorem D_eq_zero_of_KM {P Q : Rt} (hPQ : P * Q - Q * P = 1) (w : ℕ) (hw : 0 < w)
    (hlow : HasLowestShift P (-(w : ℤ))) (hvg : AddSubgroup.closure (shiftSet P Q) = ⊤) (β : ℂ)
    (hβ : (shiftPoly P (-(w : ℤ))).eval β = 0) (u : TV ℂ[X]) (hu : u ∈ KM β P) :
    mapT Dop u = 0 := by
  -- step: `D² y = 0 ⇒ D y = 0`
  have hQ : ∀ y ∈ KM β P, mapT Dop (mapT Dop y) = 0 → mapT Dop y = 0 := by
    intro y hy hDD
    have hdeg : ∀ n, (cf y n).natDegree ≤ 1 := by
      intro n
      have h1 : cf y n ∈ LinearMap.ker (Dop ^ 2) := by
        have := congrArg (fun z => cf z n) hDD
        simp only [cf_mapT, cf_zero] at this
        rw [LinearMap.mem_ker, pow_two, Module.End.mul_apply]; exact this
      rw [ker_Dop_pow, mem_degreeLT] at h1
      by_cases h0 : cf y n = 0
      · rw [h0]; simp
      · rw [degree_eq_natDegree h0] at h1; exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h1)
    let x := mapT xiL y
    have hφx : mapT phiL x = y := by
      apply TV.ext; intro n; rw [cf_mapT, cf_mapT, phiL_xiL (hdeg n)]
    have hx : act (scalN (bE β)) P x = 0 := by
      apply mapT_inj phiL_injective
      rw [← act_mapT (fun r => phiL_intertwine β r), hφx, map_zero]
      exact hy
    have hpr := no_log β hPQ w hw hlow hvg hβ x hx
    apply TV.ext; intro n
    have h1 : (cf y n).coeff 1 = 0 := by
      have := congrArg (fun z => cf z n) hpr
      simpa [x, prE, xiL, algebraMap_eq_inl] using this
    rw [cf_mapT, cf_zero]
    have hp : cf y n = C ((cf y n).coeff 0) := by
      ext j; rcases j with _ | _ | j
      · simp
      · simp [h1]
      · rw [coeff_eq_zero_of_natDegree_lt (by have := hdeg n; omega)]; simp
    rw [hp]; simp [Dop]
  -- induction on the nilpotency order
  have hP : ∀ k : ℕ, ∀ v ∈ KM β P, ((mapT Dop) ^ (k + 1)) v = 0 → mapT Dop v = 0 := by
    intro k
    induction k with
    | zero => intro v _ h; simpa using h
    | succ k ih =>
      intro v hv h
      apply hQ v hv
      apply ih _ (DT_mem_KM hv)
      rw [← Module.End.mul_apply, ← pow_succ]; exact h
  obtain ⟨k, hk⟩ := KM_bdd _ hlow u hu
  apply hP k u hu
  apply TV.ext; intro n
  rw [mapT_pow, cf_zero]
  have : cf u n ∈ LinearMap.ker (Dop ^ (k + 1)) := by
    rw [ker_Dop_pow, mem_degreeLT, degree_lt_iff_coeff_zero]
    intro m hm; exact hk n m (by omega)
  exact this

theorem monomial0_intertwine (β c : ℂ) :
    monomial 0 (scalN β c) = logN β (monomial 0 c) := by
  simp only [scalN, LinearMap.mulLeft_apply, logN, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, monomial_zero_left, derivative_C, add_zero, C_mul, smul_eq_C_mul]

/-- Theorem `C:thm:e1` (`d ≤ w`) on `ℂ(t)[∂]`. -/
theorem e1_core {P Q : Rt} (hPQ : P * Q - Q * P = 1) (w : ℕ) (hw : 0 < w)
    (hreg : RegSingFull P (w : ℤ)) (hvg : AddSubgroup.closure (shiftSet P Q) = ⊤) :
    ordR P ≤ w := by
  classical
  have hlow : HasLowestShift P (-(w : ℤ)) := hreg.1
  set f := shiftPoly P (-(w : ℤ)) with hf
  have hd : f.natDegree = ordR P := hreg.2
  rw [← hd]
  by_cases hd0 : f.natDegree = 0
  · rw [hd0]; exact Nat.zero_le _
  obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_root f (by
    rw [degree_eq_natDegree hlow.1]; exact_mod_cast hd0)
  obtain ⟨c, hc⟩ := roots_one_class hPQ w hw hlow hvg
  obtain ⟨n₀, hn₀⟩ := hc β₀ hβ₀
  -- every root is in `β₀ + ℤ`
  have hall : ∀ z ∈ f.roots, ∃ n : ℤ, z = β₀ + n := by
    intro z hz
    obtain ⟨nz, hnz⟩ := hc z ((mem_roots hlow.1).mp hz)
    exact ⟨nz - n₀, by push_cast; linear_combination hnz - hn₀⟩
  have hcount := (fuchs_class β₀ P _ hlow).2
  rw [Multiset.filter_eq_self.mpr hall, IsAlgClosed.card_roots_eq_natDegree] at hcount
  rw [← hcount]
  haveI := (fuchs_class β₀ P _ hlow).1
  -- the lattice `S(β₀)` and `lem:surj`
  obtain ⟨i, K, hlo, hK, hker, -⟩ := lattice_at_root hPQ w hw hlow hvg β₀ hβ₀
  obtain ⟨i₁, M₀, _, hwin₀⟩ := exists_window hlow.1 β₀
  have hbij : ∀ n ≥ M₀, Function.Bijective (lowC (scalN β₀) P (-(w : ℤ)) n) := by
    intro n hn
    have hne : f.eval (β₀ + n) ≠ 0 := fun h => by have := (hwin₀ n h).2; omega
    constructor
    · intro v v' h; rw [lowC_scalN, lowC_scalN] at h; exact mul_left_cancel₀ hne h
    · intro v; exact ⟨(f.eval (β₀ + n))⁻¹ * v, by rw [lowC_scalN, ← mul_assoc,
        mul_inv_cancel₀ hne, one_mul]⟩
  have hpU : ∀ u ∈ Sb β₀ P Q i, act (scalN β₀) P u ∈ Sb β₀ P Q i :=
    fun u hu => Sb_stable β₀ P Q i (P_mem_Bt P Q) hu
  have hqU : ∀ u ∈ Sb β₀ P Q i, act (scalN β₀) Q u ∈ Sb β₀ P Q i :=
    fun u hu => Sb_stable β₀ P Q i (Q_mem_Bt P Q) hu
  obtain ⟨-, hfin, hrank⟩ := lem_surj_lattice (scalN β₀) P Q hPQ w hlow M₀ hbij
    (Sb β₀ P Q i) hpU hqU i K hlo hK
  -- `KM β₀ ↪ ker(P|_S)`, `u ↦` its constant term (no logarithms)
  have hconst : ∀ u ∈ KM β₀ P, mapT (monomial 0) (mapT (lcoeff ℂ 0) u) = u := by
    intro u hu
    have hD := D_eq_zero_of_KM hPQ w hw hlow hvg β₀ hβ₀ u hu
    apply TV.ext; intro n
    have h1 : derivative (cf u n) = 0 := by
      have := congrArg (fun z => cf z n) hD; simpa [Dop] using this
    rw [cf_mapT, cf_mapT, lcoeff_apply, monomial_zero_left]
    exact (eq_C_of_derivative_eq_zero h1).symm
  have hsol : ∀ u ∈ KM β₀ P, act (scalN β₀) P (mapT (lcoeff ℂ 0) u) = 0 := by
    intro u hu
    apply mapT_inj (ψ := monomial 0) (fun a b h => by simpa using h)
    rw [← act_mapT (fun c => monomial0_intertwine β₀ c), hconst u hu, map_zero]
    exact hu
  let Ψ : KM β₀ P →ₗ[ℂ] LinearMap.ker ((act (scalN β₀) P).restrict hpU) :=
    { toFun := fun u => ⟨⟨mapT (lcoeff ℂ 0) u.1, hker _ (hsol u.1 u.2)⟩,
        Subtype.ext (hsol u.1 u.2)⟩
      map_add' := fun u v => by ext1; ext1; simp
      map_smul' := fun c u => by ext1; ext1; simp }
  have hΨ : Function.Injective Ψ := by
    intro u v huv
    have h1 : mapT (lcoeff ℂ 0) u.1 = mapT (lcoeff ℂ 0) v.1 :=
      congrArg (fun z => (z.1.1 : TV ℂ)) huv
    apply Subtype.ext
    rw [← hconst u.1 u.2, ← hconst v.1 v.2, h1]
  rw [← hrank]
  exact LinearMap.finrank_le_finrank_of_injective hΨ

end DC1.Indicial
