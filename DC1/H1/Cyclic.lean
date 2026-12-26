import DC1.H1B.Descent
import DC1.H1.CaseA
import DC1.H1.GaugeAPI
import DC1.H1.RamZero
import DC1.H1F.N5
import DC1.H1F.Unram
import DC1.H1F.Infty

/-!
# `cyclic_gauge` (Proposition `C:prop:ramzero`, Corollary `roots:cor:cyclic`)

x-side version of `roots:prop:z` in case (B) (`n = e + 1`), reusing the descent nodes of
`DC1/H1B/Descent.lean` (N1, N3c, N3d, N4, N5, N7, N8; `z = G^ℓ/ρ = zfun`):

```
cyclic_gauge'                                   (assembly, below)
├── lemG, dKt_zfun_ne_zero, normal_form_symbol  (proved)
├── C0 descent_root    F₀ ⊂ ℂ(s), s^d = z, D_z-coefficients of T⁰, V⁰ in ℂ(s)
│                      (H1B N1, N3c, N3d, N4, N5, N7, N8 — the d = 1 step N6 is case (A) only)
├── C1 pull_of_root    coefficients in ℂ(s), s^d = z ⇒ T⁰ = s^* T'
├── C2 root_infty      s(∞) ∈ ℂ*, ord_∞(s - s(∞)) = e      (from N8 for z = s^d)
├── C3 zero_lattice    a zero of s of order ν ≥ 2 gives a `TwLat` with a primitive ν-th root
│                      (ramzero: lem `roots:lem:zero`(i), A'(3) at a Fuchsian root, K2)
│   └── twlat_root_of_unity  (C:cor:prime, proved) ⇒ zeros of s are simple
├── C4 cyclic_shape    counting: s = s₁ + κ (x - c₀)^{-e}, σ = σ₀ X^{a+ek} (X^e - κ')^{a-k}
└── C5 rotInv_of_pull  s = s₁ + κ (x - c₀)^{-e} ⇒ s^* P is invariant under x - c₀ ↦ ζ (x - c₀)
```
-/

noncomputable section

namespace DC1.H1Cyc

open DC1 DC1.HalfInt DC1.H1B Polynomial

local notation "ι" => algebraMap ℂ[X] Kt

/-- **C0** (Steps 1–3 without the case-(A) step `d = 1`): the `D_z`-coefficients of
`T⁰ = gaugeR ω T` and `V⁰` lie in `ℂ(s)` for some `s` with `s^d = z`. -/
theorem descent_root (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) (X : XSide y a b a' b') (hη : Heta X.phiHat e)
    (h2 : 2 ≤ nRoots X.σ) (G : ℂ[X]) (hG : H1Poly.LemGEq X.σ G a)
    (hz : dKt (zfun G X.σ a) ≠ 0) :
    ∃ (d : ℕ) (s : Kt), 0 < d ∧ s ^ d = zfun G X.σ a ∧
      ∀ P, (P = X.T ∨ P = X.V) → ∃ p : Kt[X],
        zsum (zfun G X.σ a) hz p = gaugeR (omegaG X.T X.σ a) P ∧
        ∀ i, p.coeff i ∈ IntermediateField.adjoin ℂ {s} := by
  obtain ⟨-, Pt, Qt, -, -, -, -, ha0, hab, -, -, -, -, he2, -⟩ := id hy
  have hb : b = a * (e + 1) := H1Poly.b_eq_of_H1 hab hH
  have hσdeg : X.σ.natDegree = a * (e + 1) := X.degσ.trans hb
  replace ha0 : a ≠ 0 := ha0.ne'
  obtain ⟨ζ, hζ, hζ0, m, h, hm, hT, hV, hsym⟩ := H1NF.normal_form_symbol y a b a' b' e hy X hη
  obtain ⟨pT, hpT⟩ := (zsum_bijective (zfun G X.σ a) hz).2 (gaugeR (omegaG X.T X.σ a) X.T)
  obtain ⟨pV, hpV⟩ := (zsum_bijective (zfun G X.σ a) hz).2 (gaugeR (omegaG X.T X.σ a) X.V)
  obtain ⟨F₀, hF₀def⟩ : ∃ F₀, F₀ = IntermediateField.adjoin ℂ
      (insert (zfun G X.σ a) (Set.range pT.coeff ∪ Set.range pV.coeff)) := ⟨_, rfl⟩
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
  have hσ : X.σ ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hσdeg
    have : 0 < a * (e + 1) := Nat.mul_pos (Nat.pos_of_ne_zero ha0) (by omega)
    omega
  obtain ⟨d, s, hd, hsF, hsd, hFs⟩ := H1F.descent_field' H1Cover.cover_Gm (zfun G X.σ a) hz F₀
    (hF₀def ▸ IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _))
    (fun x₀ hx₀ => H1F.zfun_finite_unramified' ha0 hσ hG x₀ hx₀) hzU w hwz hw hw0 hinf
  refine ⟨d, s, hd, hsd, ?_⟩
  rintro P (rfl | rfl)
  · exact ⟨pT, hpT, fun i => hFs (hF₀def ▸ IntermediateField.subset_adjoin _ _
      (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩)))⟩
  · exact ⟨pV, hpV, fun i => hFs (hF₀def ▸ IntermediateField.subset_adjoin _ _
      (Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩)))⟩

/-- **C3** (ramzero): a zero of `s` of order `ν ≥ 2` gives a twisted lattice for a primitive
`ν`-th root of unity. -/
theorem zero_lattice (y : CElt) (a b a' b' e : ℕ) (hy : y.IsTypeF a b a' b' e)
    (hH : (e : ℚ) * a / ((b : ℚ) - a) = 1) (X : XSide y a b a' b') (hη : Heta X.phiHat e)
    (hn : nRoots X.σ = e + 1) (G : ℂ[X]) (hG : H1Poly.LemGEq X.σ G a)
    {d : ℕ} (hd : 0 < d) (s : Kt) (hs : s ^ d = zfun G X.σ a) (hs' : dKt s ≠ 0) (T' V' : Rt)
    (hT' : zPull s hs' T' = gaugeR (omegaG X.T X.σ a) X.T)
    (hV' : zPull s hs' V' = gaugeR (omegaG X.T X.σ a) X.V)
    (c : ℂ) (ν : ℕ) (hν : 2 ≤ ν) (hc : rootMultiplicity c (IsFractionRing.num ℂ[X] s) = ν) :
    ∃ l : ℂ, IsPrimitiveRoot l ν ∧ Nonempty (TwLat l) := by
  obtain ⟨-, Pt, Qt, -, -, -, -, ha0, hab, -, -, -, -, he2, -⟩ := id hy
  have hb : b = a * (e + 1) := H1Poly.b_eq_of_H1 hab hH
  have hσdeg : X.σ.natDegree = a * (e + 1) := X.degσ.trans hb
  have hσ : X.σ ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hσdeg
    have : 0 < a * (e + 1) := Nat.mul_pos ha0 (by omega)
    omega
  exact H1RZ.zero_lattice' X ha0 hσ G hG hd s hs hs' T' V' hT' hV' c ν hν hc

/-- Over `ℂ`, a nonzero non-squarefree polynomial has a root of multiplicity `≥ 2`. -/
theorem exists_multiple_root {p : ℂ[X]} (hp : p ≠ 0) (hsq : ¬ Squarefree p) :
    ∃ c : ℂ, 2 ≤ rootMultiplicity c p := by
  classical
  have hnd : ¬ p.roots.Nodup := fun h =>
    hsq (((nodup_roots_iff_of_splits hp (IsAlgClosed.splits p)).1 h).squarefree)
  rw [Multiset.nodup_iff_count_le_one] at hnd
  push_neg at hnd
  obtain ⟨c, hc⟩ := hnd
  exact ⟨c, by rw [← count_roots]; omega⟩

end DC1.H1Cyc
