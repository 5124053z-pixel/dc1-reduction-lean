import DC1.Indicial.Skew0
import DC1.Indicial.Scalar
import DC1.H1.Cchoice
import DC1.H1.Lfield

/-!
# The `C`-basis over a commutative `ℂ`-algebra `𝕜` (Lemma `lem:adm`, Lemma `lem:Fs`)

Generic in `𝕜` (`ℂ`, or `ℂ[ε]/ε²` with `β' = β + ε`), exponent `β' ∈ 𝕜`, model `TV 𝕜` with the
action `actK β'` of `ℂ(t)[∂]`.

* **Evaluation** of `c ∈ ℂ(θ)` at `z ∈ 𝕜`: `RegK z c` (`c = p/q`, `q(z)` a unit), `evK z c`.
  `EvReg β'`: every nonzero polynomial is a unit at `-(β'+n)` for all large `n` (true for `𝕜 = ℂ`
  and `𝕜 = ℂ[ε]/ε²`).
* **Action** of `f ∈ 𝒮` (read at `t = 0`, `Skew0`) on `T_{≥M}`: `t^{β'+n} ↦ Σ_k c_k(-(β'+n)) t^{β'+n+k}`
  (`rhoK`), for `f` with `RegS β' M f` (all coefficients regular at `-(β'+n)`, `n ≥ M`);
  multiplicative (`rhoK_mul`), extending `actK` (`rhoK_ι0`).
* **Pole control** (`exists_regS_conj`): for `ϑ = ι0(b)⁻¹ ι0(a)` and `C` with `ϑ C = C θ`,
  `ϑ, C, C⁻¹, C⁻¹ ι0(L) C` are regular above some `M₀`.
* **Basis** `cvec β' C n = C t^{β'+n}`: lowest term `t^{β'+n}`, eigenvector
  `a · Ct^{β'+n} = -(β'+n) b · Ct^{β'+n}` (`cvec_eigen`), matrix entries `P'_{un} = p'_{u-n}(β'+n)`
  (`act_cvec`), triangular (`exists_coords_cvec`, `coords_cvec_unique`).
* **Trace** (`abs_traceK`): the abstract boundary trace for free `𝕜`-modules.
* **Lemma `lem:Fs`** (`bdryF_step`, `bdryF_eq`): `𝔉(s+e) = 𝔉(s) + 1`, `𝔉(s) = s/e + c`.

Signs: the `θ` of `𝒮` is `-θ_t`, so a coefficient `c(θ)` is evaluated at `-(β'+n)` on `t^{β'+n}`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace DC1.Indicial

open DC1 Polynomial

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℂ 𝕜] [Nontrivial 𝕜]

/-! ## Evaluation in `𝕜` -/

/-- `c` is regular at `z ∈ 𝕜`: `c = p/q` with `q(z)` a unit. -/
def RegK (z : 𝕜) (c : Kt) : Prop :=
  ∃ p q : ℂ[X], IsUnit (aeval z q) ∧ c * algebraMap ℂ[X] Kt q = algebraMap ℂ[X] Kt p

open Classical in
/-- The value at `z` (`0` if not regular). -/
def evK (z : 𝕜) (c : Kt) : 𝕜 :=
  if h : RegK z c then aeval z h.choose * ↑(h.choose_spec.choose_spec.1.unit⁻¹) else 0

theorem evK_eq {z : 𝕜} {c : Kt} {p q : ℂ[X]} (hq : IsUnit (aeval z q))
    (h : c * algebraMap ℂ[X] Kt q = algebraMap ℂ[X] Kt p) :
    evK z c * aeval z q = aeval z p := by
  have hr : RegK z c := ⟨p, q, hq, h⟩
  rw [evK, dif_pos hr]
  obtain ⟨hq', h'⟩ := hr.choose_spec.choose_spec
  set p' := hr.choose
  set q' := hr.choose_spec.choose
  have e : p' * q = p * q' := algebraMap_inj_K (by rw [map_mul, map_mul, ← h', ← h]; ring)
  have e2 := congrArg (aeval z) e
  simp only [map_mul] at e2
  calc aeval z p' * ↑(hq'.unit⁻¹) * aeval z q = ↑(hq'.unit⁻¹) * (aeval z p' * aeval z q) := by
        ring
    _ = ↑(hq'.unit⁻¹) * (aeval z q' * aeval z p) := by rw [e2, mul_comm (aeval z p)]
    _ = aeval z p := by rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]

theorem evK_char {z : 𝕜} {c : Kt} {p q : ℂ[X]} (hq : IsUnit (aeval z q))
    (h : c * algebraMap ℂ[X] Kt q = algebraMap ℂ[X] Kt p) :
    evK z c = aeval z p * ↑(hq.unit⁻¹) := by
  rw [← evK_eq hq h, mul_assoc, IsUnit.mul_val_inv, mul_one]

theorem cancel_unit {x y u : 𝕜} (hu : IsUnit u) (h : x * u = y * u) : x = y :=
  hu.mul_left_inj.1 h

theorem regK_poly (z : 𝕜) (p : ℂ[X]) : RegK z (algebraMap ℂ[X] Kt p) :=
  ⟨p, 1, by simp, by simp⟩
theorem evK_poly (z : 𝕜) (p : ℂ[X]) : evK z (algebraMap ℂ[X] Kt p) = aeval z p := by
  have := evK_eq (z := z) (c := algebraMap ℂ[X] Kt p) (p := p) (q := 1) (by simp) (by simp)
  simpa using this
theorem regK_zero (z : 𝕜) : RegK z 0 := by simpa using regK_poly z 0
theorem regK_one (z : 𝕜) : RegK z 1 := by simpa using regK_poly z 1
theorem evK_zero (z : 𝕜) : evK z 0 = 0 := by simpa using evK_poly z 0
theorem evK_one (z : 𝕜) : evK z 1 = 1 := by simpa using evK_poly z 1
theorem RegK.add {z : 𝕜} {c d : Kt} (hc : RegK z c) (hd : RegK z d) : RegK z (c + d) := by
  obtain ⟨p, q, hq, h⟩ := hc
  obtain ⟨p', q', hq', h'⟩ := hd
  refine ⟨p * q' + p' * q, q * q', by rw [map_mul]; exact hq.mul hq', ?_⟩
  rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']; ring
theorem RegK.mul {z : 𝕜} {c d : Kt} (hc : RegK z c) (hd : RegK z d) : RegK z (c * d) := by
  obtain ⟨p, q, hq, h⟩ := hc
  obtain ⟨p', q', hq', h'⟩ := hd
  refine ⟨p * p', q * q', by rw [map_mul]; exact hq.mul hq', ?_⟩
  rw [map_mul, map_mul, ← h, ← h']; ring
theorem RegK.neg {z : 𝕜} {c : Kt} (hc : RegK z c) : RegK z (-c) := by
  obtain ⟨p, q, hq, h⟩ := hc
  exact ⟨-p, q, hq, by rw [map_neg, ← h]; ring⟩
theorem RegK.sub {z : 𝕜} {c d : Kt} (hc : RegK z c) (hd : RegK z d) : RegK z (c - d) := by
  rw [sub_eq_add_neg]; exact hc.add hd.neg
theorem RegK.inv {z : 𝕜} {c : Kt} (hc : RegK z c) (hu : IsUnit (evK z c)) : RegK z c⁻¹ := by
  obtain ⟨p, q, hq, h⟩ := hc
  have hp : IsUnit (aeval z p) := by
    rw [← evK_eq hq h]; exact hu.mul hq
  have hp0 : algebraMap ℂ[X] Kt p ≠ 0 := by
    intro h'
    rw [show p = 0 from algebraMap_inj_K (by rw [h', map_zero]), map_zero] at hp
    exact not_isUnit_zero hp
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_mul] at h; exact hp0 h.symm
  exact ⟨q, p, hp, by rw [← h, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]⟩
theorem RegK.sum {ι : Type*} (s : Finset ι) {z : 𝕜} {F : ι → Kt} (h : ∀ i ∈ s, RegK z (F i)) :
    RegK z (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regK_zero z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem evK_add {z : 𝕜} {c d : Kt} (hc : RegK z c) (hd : RegK z d) :
    evK z (c + d) = evK z c + evK z d := by
  obtain ⟨p, q, hq, h⟩ := hc
  obtain ⟨p', q', hq', h'⟩ := hd
  have hu : IsUnit (aeval z (q * q')) := by rw [map_mul]; exact hq.mul hq'
  have e := evK_eq (c := c + d) (p := p * q' + p' * q) hu
    (by rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']; ring)
  have e1 := evK_eq hq h
  have e2 := evK_eq hq' h'
  apply cancel_unit hu
  rw [e]; simp only [map_mul, map_add]; rw [← e1, ← e2]; ring
theorem evK_mul {z : 𝕜} {c d : Kt} (hc : RegK z c) (hd : RegK z d) :
    evK z (c * d) = evK z c * evK z d := by
  obtain ⟨p, q, hq, h⟩ := hc
  obtain ⟨p', q', hq', h'⟩ := hd
  have hu : IsUnit (aeval z (q * q')) := by rw [map_mul]; exact hq.mul hq'
  have e := evK_eq (c := c * d) (p := p * p') hu (by rw [map_mul, map_mul, ← h, ← h']; ring)
  have e1 := evK_eq hq h
  have e2 := evK_eq hq' h'
  apply cancel_unit hu
  rw [e]; simp only [map_mul]; rw [← e1, ← e2]; ring
theorem evK_neg {z : 𝕜} {c : Kt} (hc : RegK z c) : evK z (-c) = -evK z c := by
  obtain ⟨p, q, hq, h⟩ := hc
  have e := evK_eq (c := -c) (p := -p) hq (by rw [map_neg, ← h]; ring)
  have e1 := evK_eq hq h
  apply cancel_unit hq
  rw [e, map_neg, ← e1]; ring
theorem evK_sub {z : 𝕜} {c d : Kt} (hc : RegK z c) (hd : RegK z d) :
    evK z (c - d) = evK z c - evK z d := by
  rw [sub_eq_add_neg, evK_add hc hd.neg, evK_neg hd]; ring
theorem evK_sum {ι : Type*} (s : Finset ι) {z : 𝕜} {F : ι → Kt} (h : ∀ i ∈ s, RegK z (F i)) :
    evK z (∑ i ∈ s, F i) = ∑ i ∈ s, evK z (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evK_zero z
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, RegK z (F j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, evK_add (h i (Finset.mem_insert_self _ _))
      (RegK.sum s h'), ih h']
theorem evK_inv {z : 𝕜} {c : Kt} (hc : RegK z c) (hu : IsUnit (evK z c)) :
    evK z c⁻¹ * evK z c = 1 := by
  have hc0 : c ≠ 0 := by rintro rfl; rw [evK_zero] at hu; exact not_isUnit_zero hu
  rw [← evK_mul (hc.inv hu) hc, inv_mul_cancel₀ hc0, evK_one]

/-- The point `-(β'+n)` (the `θ` of `𝒮` is `-θ_t`). -/
def ptK (β' : 𝕜) (n : ℤ) : 𝕜 := -(β' + (n : 𝕜))

theorem aeval_comp_sub (z : 𝕜) (q : ℂ[X]) (j : ℤ) :
    aeval z (q.comp (X - C (j : ℂ))) = aeval (z - (j : 𝕜)) q := by
  rw [aeval_comp]; simp

theorem ptK_sub (β' : 𝕜) (n j : ℤ) : ptK β' n - (j : 𝕜) = ptK β' (n + j) := by
  simp only [ptK]; push_cast; ring

theorem regK_τ {β' : 𝕜} {n j : ℤ} {c : Kt} (hc : RegK (ptK β' (n + j)) c) :
    RegK (ptK β' n) (H1Skew.τ j c) := by
  obtain ⟨p, q, hq, h⟩ := hc
  refine ⟨p.comp (X - C (j : ℂ)), q.comp (X - C (j : ℂ)), ?_, ?_⟩
  · rw [aeval_comp_sub, ptK_sub]; exact hq
  · rw [← τ_poly, ← τ_poly, ← h, map_mul]
theorem evK_τ {β' : 𝕜} {n j : ℤ} {c : Kt} (hc : RegK (ptK β' (n + j)) c) :
    evK (ptK β' n) (H1Skew.τ j c) = evK (ptK β' (n + j)) c := by
  obtain ⟨p, q, hq, h⟩ := hc
  have hq' : IsUnit (aeval (ptK β' n) (q.comp (X - C (j : ℂ)))) := by
    rw [aeval_comp_sub, ptK_sub]; exact hq
  have e := evK_eq (c := H1Skew.τ j c) (p := p.comp (X - C (j : ℂ))) hq'
    (by rw [← τ_poly, ← τ_poly, ← h, map_mul])
  have e1 := evK_eq hq h
  apply cancel_unit hq'
  rw [e, aeval_comp_sub, aeval_comp_sub, ptK_sub, ← e1]

/-- Every nonzero polynomial is a unit at `-(β'+n)` for all large `n`. -/
def EvReg (β' : 𝕜) : Prop :=
  ∀ q : ℂ[X], q ≠ 0 → ∃ M : ℤ, ∀ n ≥ M, IsUnit (aeval (ptK β' n) q)

theorem evReg_complex (β : ℂ) : EvReg β := by
  intro q hq
  obtain ⟨M, hM⟩ := eventually_regAt.exists_nonroot' (comp_negX_ne_zero hq) β
  refine ⟨M, fun n hn => ?_⟩
  rw [isUnit_iff_ne_zero]
  have := hM n hn
  rw [eval_comp] at this
  simpa [ptK, coe_aeval_eq_eval] using this

theorem evReg_dual (β' : DualNumber ℂ) : EvReg β' := by
  intro q hq
  obtain ⟨M, hM⟩ := evReg_complex β'.fst q hq
  refine ⟨M, fun n hn => ?_⟩
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  have : (aeval (ptK β' n) q).fst = aeval (ptK β'.fst n) q := by
    have := Polynomial.aeval_algHom_apply (TrivSqZeroExt.fstHom ℂ ℂ ℂ) (ptK β' n) q
    simp only [TrivSqZeroExt.fstHom_apply] at this
    rw [← this]; congr 1
  rw [this]; exact hM n hn

theorem EvReg.regK {β' : 𝕜} (h : EvReg β') (c : Kt) : ∃ M : ℤ, ∀ n ≥ M, RegK (ptK β' n) c := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) c
  have hq0 : (q : ℂ[X]) ≠ 0 := nonZeroDivisors.ne_zero hq
  obtain ⟨M, hM⟩ := h q hq0
  refine ⟨M, fun n hn => ⟨p, q, hM n hn, ?_⟩⟩
  have : algebraMap ℂ[X] Kt q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] Kt)).2 hq0
  field_simp

/-! ## Shift series acting on `T_{≥M}` -/

/-- All coefficients regular at `-(β'+n)`, `n ≥ M`. -/
def RegS (β' : 𝕜) (M : ℤ) (f : H1Skew.SX) : Prop :=
  ∀ k, ∀ n ≥ M, RegK (ptK β' n) (H1Skew.cf f k)

theorem RegS.mono {β' : 𝕜} {M M' : ℤ} {f : H1Skew.SX} (h : RegS β' M f) (hM : M ≤ M') :
    RegS β' M' f := fun k n hn => h k n (by omega)
theorem RegS.add {β' : 𝕜} {M : ℤ} {f g : H1Skew.SX} (hf : RegS β' M f) (hg : RegS β' M g) :
    RegS β' M (f + g) := fun k n hn => by rw [H1Skew.cf_add]; exact (hf k n hn).add (hg k n hn)
theorem RegS.sub {β' : 𝕜} {M : ℤ} {f g : H1Skew.SX} (hf : RegS β' M f) (hg : RegS β' M g) :
    RegS β' M (f - g) := fun k n hn => by rw [H1Skew.cf_sub]; exact (hf k n hn).sub (hg k n hn)
theorem regS_ι0 (β' : 𝕜) (M : ℤ) (L : Rt) : RegS β' M (ι0 L) := fun k n _ => by
  rw [cf_ι0]; exact regK_poly _ _
theorem regS_mono_poly (β' : 𝕜) (M : ℤ) (k : ℤ) (p : ℂ[X]) :
    RegS β' M (H1Skew.mono k (algebraMap ℂ[X] Kt p)) := fun i n _ => by
  rw [H1Skew.cf_mono]; split_ifs
  · exact regK_poly _ _
  · exact regK_zero _
theorem regS_one (β' : 𝕜) (M : ℤ) : RegS β' M 1 := by
  have := regS_mono_poly β' M 0 1
  rwa [map_one, H1Skew.mono_zero_one] at this
theorem regS_θX (β' : 𝕜) (M : ℤ) : RegS β' M H1Skew.θX := regS_mono_poly β' M 0 X
/-- Products: `g` regular above `M` with shifts `≥ s`, `f` regular above `M + s`. -/
theorem RegS.mul {β' : 𝕜} {M s : ℤ} {f g : H1Skew.SX} (hg : RegS β' M g) (hs : H1Skew.Low g s)
    (hf : RegS β' (M + s) f) : RegS β' M (f * g) := by
  intro k n hn
  rw [H1Skew.cf_mul_window (H1Skew.low_ord f) hs (Finset.Icc s (k - H1Skew.ord f))
    (fun j h1 h2 => Finset.mem_Icc.2 ⟨h1, by omega⟩)]
  refine RegK.sum _ fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  exact (regK_τ (hf _ _ (by omega))).mul (hg j n hn)
/-- Inverse of a series with shifts `≥ 0` and leading coefficient a unit above `M`. -/
theorem RegS.inv {β' : 𝕜} {M : ℤ} {f : H1Skew.SX} (hf : RegS β' M f) (hl : H1Skew.Low f 0)
    (hu : ∀ n ≥ M, IsUnit (evK (ptK β' n) (H1Skew.cf f 0))) :
    RegS β' M f⁻¹ ∧ H1Skew.Low f⁻¹ 0 := by
  have hc : H1Skew.cf f 0 ≠ 0 := fun h => by
    have := hu M le_rfl; rw [h, evK_zero] at this; exact not_isUnit_zero this
  have hord : H1Skew.ord f = 0 := H1Skew.ord_of_low hl hc
  have hf0 : f ≠ 0 := fun h => hc (by rw [h, H1Skew.cf_zero])
  set h := f⁻¹
  have hh0 : h ≠ 0 := inv_ne_zero hf0
  have hordh : H1Skew.ord h = 0 := by
    have := H1Skew.ord_mul hh0 hf0
    rw [inv_mul_cancel₀ hf0, H1Skew.ord_one, hord] at this; omega
  have hlh : H1Skew.Low h 0 := fun i hi => H1Skew.cf_lt_ord (by omega)
  refine ⟨?_, hlh⟩
  have key : ∀ m : ℕ, ∀ n ≥ M, RegK (ptK β' n) (H1Skew.cf h m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro n hn
      have heq := congrArg (fun z => H1Skew.cf z m) (inv_mul_cancel₀ hf0)
      rw [H1Skew.cf_mul_window hlh hl (Finset.Icc 0 (m : ℤ))
        (fun j h1 h2 => Finset.mem_Icc.2 ⟨h1, by omega⟩),
        ← Finset.add_sum_Ioc_eq_sum_Icc (by omega), H1Skew.term, H1Skew.τ_zero, sub_zero] at heq
      have hsol : H1Skew.cf h m = (H1Skew.cf f 0)⁻¹ * (H1Skew.cf (1 : H1Skew.SX) m -
          ∑ j ∈ Finset.Ioc 0 (m : ℤ), H1Skew.term h f m j) := by
        rw [← heq]; field_simp; ring
      rw [hsol]
      refine ((hf 0 n hn).inv (hu n hn)).mul ((?_ : RegK _ _).sub (RegK.sum _ fun j hj => ?_))
      · rw [H1Skew.cf_one]; split_ifs
        · exact regK_one _
        · exact regK_zero _
      · rw [Finset.mem_Ioc] at hj
        refine (regK_τ ?_).mul (hf j n hn)
        have := ih (m - j).toNat (by omega) (n + j) (by omega)
        rwa [show (((m - j).toNat : ℕ) : ℤ) = m - j by omega] at this
  intro k n hn
  by_cases hk : k < 0
  · rw [hlh k hk]; exact regK_zero _
  · have := key k.toNat n hn
    rwa [show ((k.toNat : ℕ) : ℤ) = k by omega] at this
/-- The conjugator of `ϑ C = C θ` (`C` solved by dividing by positive integers). -/
theorem RegS.of_eigen {β' : 𝕜} {M : ℤ} {ϑ C : H1Skew.SX} (hϑ : RegS β' M ϑ)
    (hlϑ : H1Skew.Low ϑ 0) (hϑ0 : H1Skew.cf ϑ 0 = H1Skew.θK) (hC : H1Skew.Low (C - 1) 1)
    (heq : ϑ * C = C * H1Skew.θX) : RegS β' M C := by
  have hlC : H1Skew.Low C 0 := fun i hi => by
    have := hC i (by omega)
    rwa [H1Skew.cf_sub, H1Skew.cf_one_ne (by omega), sub_zero] at this
  have hC0 : H1Skew.cf C 0 = 1 := by
    have := hC 0 (by omega)
    rw [H1Skew.cf_sub, H1Skew.cf_one_zero, sub_eq_zero] at this; exact this
  have key : ∀ m : ℕ, ∀ n ≥ M, RegK (ptK β' n) (H1Skew.cf C m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro n hn
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [Nat.cast_zero, hC0]; exact regK_one _
      have h1 := congrArg (fun z => H1Skew.cf z m) heq
      rw [H1Skew.cf_mul_window hlϑ hlC (Finset.Icc 0 (m : ℤ))
        (fun j h1 h2 => Finset.mem_Icc.2 ⟨h1, by omega⟩), H1Skew.θX, H1Skew.cf_mul_mono,
        H1Skew.τ_zero, sub_zero, ← Finset.sum_Ico_add_eq_sum_Icc (by omega : (0 : ℤ) ≤ m),
        H1Skew.term, sub_self, hϑ0, H1Skew.τ_X] at h1
      have hm' : ((m : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      have hK : algebraMap ℂ Kt ((m : ℤ) : ℂ) ≠ 0 := by
        rw [Ne, map_eq_zero_iff _ (algebraMap ℂ Kt).injective]; exact hm'
      have hsol : H1Skew.cf C m = algebraMap ℂ Kt ((m : ℤ) : ℂ)⁻¹ *
          ∑ j ∈ Finset.Ico 0 (m : ℤ), H1Skew.term ϑ C m j := by
        rw [map_inv₀, eq_inv_mul_iff_mul_eq₀ hK]
        linear_combination -h1
      rw [hsol]
      refine (?_ : RegK _ _).mul (RegK.sum _ fun j hj => ?_)
      · rw [algebraMap_C_K]; exact regK_poly _ _
      rw [Finset.mem_Ico] at hj
      refine (regK_τ (hϑ _ _ (by omega))).mul ?_
      have := ih j.toNat (by omega) n hn
      rwa [show ((j.toNat : ℕ) : ℤ) = j by omega] at this
  intro k n hn
  by_cases hk : k < 0
  · rw [hlC k hk]; exact regK_zero _
  · have := key k.toNat n hn
    rwa [show ((k.toNat : ℕ) : ℤ) = k by omega] at this

/-- The coefficients of `f · u` (`u ∈ T_{≥M}`). -/
def rhoKF (β' : 𝕜) (M : ℤ) (f : H1Skew.SX) (u : TV 𝕜) (p : ℤ) : 𝕜 :=
  ∑ n ∈ Finset.Icc M (p - H1Skew.ord f), evK (ptK β' n) (H1Skew.cf f (p - n)) * cf u n

/-- `f` acting on `T_{≥M}` (coefficients of `u` below `M` are ignored). -/
def rhoK (β' : 𝕜) (M : ℤ) (f : H1Skew.SX) : TV 𝕜 →ₗ[𝕜] TV 𝕜 where
  toFun u := mkT (rhoKF β' M f u) ⟨M + H1Skew.ord f, fun p hp => by
    by_contra h
    apply hp
    rw [rhoKF, Finset.Icc_eq_empty (by simp at h; omega), Finset.sum_empty]⟩
  map_add' u v := by
    apply TV.ext; intro p
    show rhoKF β' M f (u + v) p = rhoKF β' M f u p + rhoKF β' M f v p
    simp only [cf_add, rhoKF, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    apply TV.ext; intro p
    show rhoKF β' M f (c • u) p = c * rhoKF β' M f u p
    simp only [cf_smulK, rhoKF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring

theorem cf_rhoK (β' : 𝕜) (M : ℤ) (f : H1Skew.SX) (u : TV 𝕜) (p : ℤ) :
    cf (rhoK β' M f u) p = rhoKF β' M f u p := rfl
theorem cf_rhoK_window (β' : 𝕜) (M : ℤ) {f : H1Skew.SX} {s : ℤ} (hs : H1Skew.Low f s)
    (u : TV 𝕜) (p : ℤ) : cf (rhoK β' M f u) p =
      ∑ n ∈ Finset.Icc M (p - s), evK (ptK β' n) (H1Skew.cf f (p - n)) * cf u n := by
  rw [cf_rhoK, rhoKF]
  have hz : ∀ n, (p - n < H1Skew.ord f ∨ p - n < s) →
      evK (ptK β' n) (H1Skew.cf f (p - n)) * cf u n = 0 := by
    intro n hn
    rcases hn with hn | hn
    · rw [H1Skew.cf_lt_ord hn, evK_zero, zero_mul]
    · rw [hs _ hn, evK_zero, zero_mul]
  rw [← Finset.sum_subset (s₁ := Finset.Icc M (p - max s (H1Skew.ord f)))
      (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)
      (fun n hn hn' => hz n (by simp only [Finset.mem_Icc] at hn hn'; omega)),
    ← Finset.sum_subset (s₁ := Finset.Icc M (p - max s (H1Skew.ord f))) (s₂ := Finset.Icc M (p - s))
      (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)
      (fun n hn hn' => hz n (by simp only [Finset.mem_Icc] at hn hn'; omega))]
theorem ge_rhoK (β' : 𝕜) (M : ℤ) {f : H1Skew.SX} {s : ℤ} (hs : H1Skew.Low f s) (u : TV 𝕜) :
    Ge (M + s) (rhoK β' M f u) := fun p hp => by
  rw [cf_rhoK_window β' M hs, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
/-- Shifts `≥ 0` preserve `T_{≥K}`. -/
theorem rhoK_ge_of_ge (β' : 𝕜) (M : ℤ) {f : H1Skew.SX} (hs : H1Skew.Low f 0) {K : ℤ}
    {u : TV 𝕜} (hu : Ge K u) : Ge K (rhoK β' M f u) := fun p hp => by
  rw [cf_rhoK_window β' M hs]
  exact Finset.sum_eq_zero fun n hn => by
    rw [hu n (by simp only [Finset.mem_Icc] at hn; omega), mul_zero]
theorem rhoK_sgl (β' : 𝕜) {M n : ℤ} (hn : M ≤ n) (f : H1Skew.SX) (c : 𝕜) (p : ℤ) :
    cf (rhoK β' M f (sgl n c)) p = evK (ptK β' n) (H1Skew.cf f (p - n)) * c := by
  rw [cf_rhoK_window β' M (H1Skew.low_ord f)]
  by_cases hp : n ≤ p - H1Skew.ord f
  · rw [Finset.sum_eq_single n]
    · rw [cf_sgl, if_pos rfl]
    · intro b _ hb; rw [cf_sgl, if_neg hb, mul_zero]
    · intro h; exact absurd (Finset.mem_Icc.2 ⟨hn, hp⟩) h
  · rw [H1Skew.cf_lt_ord (by omega), evK_zero, zero_mul]
    exact Finset.sum_eq_zero fun b hb => by
      rw [cf_sgl, if_neg (by simp only [Finset.mem_Icc] at hb; omega), mul_zero]
theorem rhoK_congr (β' : 𝕜) (M : ℤ) (f : H1Skew.SX) {u v : TV 𝕜}
    (h : ∀ n ≥ M, cf u n = cf v n) : rhoK β' M f u = rhoK β' M f v := by
  apply TV.ext; intro p
  simp only [cf_rhoK, rhoKF]
  refine Finset.sum_congr rfl fun n hn => by rw [h n (Finset.mem_Icc.1 hn).1]
/-- **Multiplicativity.** -/
theorem rhoK_mul (β' : 𝕜) {M s : ℤ} {f g : H1Skew.SX} (hg : RegS β' M g) (hs : H1Skew.Low g s)
    (hf : RegS β' (M + s) f) (u : TV 𝕜) :
    rhoK β' M (f * g) u = rhoK β' (M + s) f (rhoK β' M g u) := by
  apply TV.ext; intro p
  set sf := H1Skew.ord f
  have hfg : H1Skew.Low (f * g) (sf + s) := (H1Skew.low_ord f).mul hs
  rw [cf_rhoK_window β' M hfg, cf_rhoK_window β' (M + s) (H1Skew.low_ord f)]
  simp only [cf_rhoK_window β' M hs, Finset.mul_sum]
  have hL : ∀ n ∈ Finset.Icc M (p - (sf + s)),
      evK (ptK β' n) (H1Skew.cf (f * g) (p - n)) * cf u n =
        ∑ i ∈ Finset.Icc (n + s) (p - sf),
          evK (ptK β' i) (H1Skew.cf f (p - i)) *
            (evK (ptK β' n) (H1Skew.cf g (i - n)) * cf u n) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [H1Skew.cf_mul_window (H1Skew.low_ord f) hs (Finset.Icc s (p - n - sf))
      (fun j h1 h2 => Finset.mem_Icc.2 ⟨h1, by omega⟩)]
    have hreg : ∀ j ∈ Finset.Icc s (p - n - sf),
        RegK (ptK β' n) (H1Skew.term f g (p - n) j) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact (regK_τ (hf _ _ (by omega))).mul (hg j n hn.1)
    rw [evK_sum _ hreg, Finset.sum_mul]
    refine Finset.sum_nbij' (fun j => n + j) (fun i => i - n) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro j _; ring
    · intro i _; ring
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [H1Skew.term, evK_mul (regK_τ (hf _ _ (by omega))) (hg j n hn.1),
        evK_τ (hf _ _ (by omega)), show p - n - j = p - (n + j) by ring,
        show n + j - n = j by ring]
      ring
  rw [Finset.sum_congr rfl hL]
  rw [Finset.sum_comm' (t' := Finset.Icc (M + s) (p - sf)) (s' := fun i => Finset.Icc M (i - s))]
  intro n i
  simp only [Finset.mem_Icc]
  omega
/-- **`rhoK` extends the action of `ℂ(t)[∂]`.** -/
theorem rhoK_ι0 (β' : 𝕜) {M : ℤ} (L : Rt) {u : TV 𝕜} (hu : Ge M u) :
    rhoK β' M (ι0 L) u = actK β' L u := by
  by_cases hL : L = 0
  · subst hL
    apply TV.ext; intro p
    rw [cf_rhoK, rhoKF]
    simp [evK_zero, actK_apply]
  have hlow := HasLowestShift.lowerBd (Found.lowShift_spec hL)
  apply TV.ext; intro p
  have hs : H1Skew.Low (ι0 L) (lowShift L) := fun k hk => by
    rw [cf_ι0, shiftPoly_eq_zero_of_lt hlow hk, zero_comp, map_zero]
  rw [cf_rhoK_window β' M hs, actK_apply, cf_act (scalN β') L u M (lowShift L) hu hlow]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [cf_ι0, evK_poly, aeval_scalN, aeval_comp, aeval_comp]
  congr 2
  simp [ptK, shX]
theorem rhoK_θX_sgl (β' : 𝕜) {M n : ℤ} (hn : M ≤ n) (c : 𝕜) :
    rhoK β' M H1Skew.θX (sgl n c) = (-(β' + n)) • sgl n c := by
  apply TV.ext; intro p
  rw [rhoK_sgl β' hn, cf_smulK, cf_sgl, H1Skew.θX, H1Skew.cf_mono]
  by_cases h : p = n
  · subst h; rw [if_pos (by ring), if_pos rfl, evK_poly, aeval_X]; simp [ptK]
  · rw [if_neg (by omega), if_neg h, evK_zero]; simp

/-! ## Pole control for `ϑ = ι0(b)⁻¹ ι0(a)`, `C`, `C⁻¹`, `C⁻¹ ι0(L) C` -/

theorem low_mono (k : ℤ) (c : Kt) : H1Skew.Low (H1Skew.mono k c) k := fun i hi => by
  rw [H1Skew.cf_mono, if_neg (by omega)]

theorem regS_mono_one (β' : 𝕜) (M k : ℤ) : RegS β' M (H1Skew.mono k 1) := by
  have := regS_mono_poly β' M k 1
  rwa [map_one] at this

/-- `(ι0 b)⁻¹` is regular above some bound. -/
theorem exists_regS_inv_ι0 {β' : 𝕜} (hβ : EvReg β') {b : Rt} (hb : b ≠ 0) :
    ∃ M₁ : ℤ, ∀ M ≥ M₁, RegS β' M (ι0 b)⁻¹ := by
  set s := H1Skew.ord (ι0 b)
  have hb0 : ι0 b ≠ 0 := ι0_ne_zero hb
  set g := H1Skew.mono (-s) 1 * ι0 b
  have hcg : ∀ m, H1Skew.cf g m = H1Skew.cf (ι0 b) (m + s) := fun m => by
    rw [H1Skew.cf_mono_mul, map_one, one_mul, sub_neg_eq_add]
  have hlg : H1Skew.Low g 0 := fun i hi => by rw [hcg]; exact H1Skew.cf_lt_ord (by omega)
  set q : ℂ[X] := (shiftPoly b s).comp (-X)
  have hq : H1Skew.cf g 0 = algebraMap ℂ[X] Kt q := by rw [hcg, zero_add, cf_ι0]
  have hq0 : q ≠ 0 := by
    intro h
    apply H1Skew.cf_ord_ne hb0
    have := hcg 0
    rw [zero_add, hq, h, map_zero] at this
    exact this.symm
  obtain ⟨M₁, hM₁⟩ := hβ q hq0
  have hrg : RegS β' M₁ g := fun k n _ => by rw [hcg, cf_ι0]; exact regK_poly _ _
  obtain ⟨hgi, hlgi⟩ := hrg.inv hlg (fun n hn => by rw [hq, evK_poly]; exact hM₁ n hn)
  have heq : (ι0 b)⁻¹ = g⁻¹ * H1Skew.mono (-s) 1 := by
    have hm0 : H1Skew.mono (-s) 1 ≠ 0 := fun h => by
      have := congrArg (fun z => H1Skew.cf z (-s)) h
      simp only [H1Skew.cf_mono, if_pos rfl, H1Skew.cf_zero] at this
      exact one_ne_zero this
    rw [mul_inv_rev, inv_mul_cancel_right₀ hm0]
  refine ⟨M₁ + s, fun M hM => ?_⟩
  rw [heq]
  exact RegS.mul (regS_mono_one β' M (-s)) (low_mono _ _) (hgi.mono (by omega))

theorem exists_regS_conj {β' : 𝕜} (hβ : EvReg β') {a b : Rt} (hb : b ≠ 0) {C : H1Skew.SX}
    (hϑ : H1Skew.Low ((ι0 b)⁻¹ * ι0 a - H1Skew.θX) 1)
    (heig : (ι0 b)⁻¹ * ι0 a * C = C * H1Skew.θX) (hC : H1Skew.Low (C - 1) 1) :
    ∃ M₀ : ℤ, RegS β' M₀ ((ι0 b)⁻¹ * ι0 a) ∧ RegS β' M₀ C ∧ RegS β' M₀ C⁻¹ ∧
      ∀ (L : Rt) (s : ℤ), s ≤ 0 → H1Skew.Low (ι0 L) s → ∀ M ≥ M₀ - s,
        RegS β' M (C⁻¹ * ι0 L * C) := by
  obtain ⟨M₁, hM₁⟩ := exists_regS_inv_ι0 hβ hb
  set oa := H1Skew.ord (ι0 a)
  have hϑreg : ∀ M ≥ M₁ + |oa|, RegS β' M ((ι0 b)⁻¹ * ι0 a) := fun M hM =>
    RegS.mul (regS_ι0 β' M a) (H1Skew.low_ord _) (hM₁ _ (by have := le_abs_self oa; have := neg_abs_le oa; omega))
  have hθ0 : ∀ i, H1Skew.cf H1Skew.θX i = if i = 0 then H1Skew.θK else 0 := fun i => by
    rw [H1Skew.θX, H1Skew.cf_mono]
  have hlϑ : H1Skew.Low ((ι0 b)⁻¹ * ι0 a) 0 := fun i hi => by
    have := hϑ i (by omega)
    rwa [H1Skew.cf_sub, hθ0, if_neg (by omega), sub_zero] at this
  have hϑ0 : H1Skew.cf ((ι0 b)⁻¹ * ι0 a) 0 = H1Skew.θK := by
    have := hϑ 0 (by omega)
    rwa [H1Skew.cf_sub, hθ0, if_pos rfl, sub_eq_zero] at this
  have hlC : H1Skew.Low C 0 := fun i hi => by
    have := hC i (by omega)
    rwa [H1Skew.cf_sub, H1Skew.cf_one_ne (by omega), sub_zero] at this
  have hC0 : H1Skew.cf C 0 = 1 := by
    have := hC 0 (by omega)
    rwa [H1Skew.cf_sub, H1Skew.cf_one_zero, sub_eq_zero] at this
  set M₀ := M₁ + |oa|
  have hCreg : ∀ M ≥ M₀, RegS β' M C := fun M hM =>
    RegS.of_eigen (hϑreg M hM) hlϑ hϑ0 hC heig
  have hCireg : ∀ M ≥ M₀, RegS β' M C⁻¹ := fun M hM =>
    ((hCreg M hM).inv hlC (fun n _ => by rw [hC0, evK_one]; exact isUnit_one)).1
  have hlCi : H1Skew.Low C⁻¹ 0 :=
    ((hCreg M₀ le_rfl).inv hlC (fun n _ => by rw [hC0, evK_one]; exact isUnit_one)).2
  refine ⟨M₀, hϑreg M₀ le_rfl, hCreg M₀ le_rfl, hCireg M₀ le_rfl, fun L s hs hlL M hM => ?_⟩
  have h1 : RegS β' M (C⁻¹ * ι0 L) := RegS.mul (regS_ι0 β' M L) hlL (hCireg _ (by omega))
  have h2 := RegS.mul (f := C⁻¹ * ι0 L) (hCreg M (by omega)) hlC (by rwa [add_zero])
  exact h2

/-! ## The basis `C t^{β'+n}` -/

/-- `C t^{β'+n} = Σ_k c_k(-(β'+n)) t^{β'+n+k}`. -/
def cvec (β' : 𝕜) (C : H1Skew.SX) (n : ℤ) : TV 𝕜 := rhoK β' n C (sgl n 1)

theorem cf_cvec (β' : 𝕜) {C : H1Skew.SX} (_hC : H1Skew.Low C 0) (n p : ℤ) :
    cf (cvec β' C n) p = evK (ptK β' n) (H1Skew.cf C (p - n)) := by
  rw [cvec, rhoK_sgl β' le_rfl, mul_one]

theorem low_of_low_sub_one {C : H1Skew.SX} (hC : H1Skew.Low (C - 1) 1) : H1Skew.Low C 0 :=
  fun i hi => by
    have := hC i (by omega)
    rwa [H1Skew.cf_sub, H1Skew.cf_one_ne (by omega), sub_zero] at this

theorem cf_zero_of_low_sub_one {C : H1Skew.SX} (hC : H1Skew.Low (C - 1) 1) :
    H1Skew.cf C 0 = 1 := by
  have := hC 0 (by omega)
  rwa [H1Skew.cf_sub, H1Skew.cf_one_zero, sub_eq_zero] at this

theorem cvec_ge (β' : 𝕜) {C : H1Skew.SX} (hC : H1Skew.Low (C - 1) 1) (n : ℤ) :
    Ge n (cvec β' C n) := by
  have := ge_rhoK β' n (low_of_low_sub_one hC) (sgl n 1)
  rwa [add_zero] at this
theorem cf_cvec_self (β' : 𝕜) {C : H1Skew.SX} (hC : H1Skew.Low (C - 1) 1) (n : ℤ) :
    cf (cvec β' C n) n = 1 := by
  rw [cf_cvec β' (low_of_low_sub_one hC), sub_self, cf_zero_of_low_sub_one hC, evK_one]
theorem cvec_eq_rhoK (β' : 𝕜) {C : H1Skew.SX} (_hC : H1Skew.Low (C - 1) 1) {M n : ℤ}
    (hn : M ≤ n) : cvec β' C n = rhoK β' M C (sgl n 1) := by
  apply TV.ext; intro p
  rw [cvec, rhoK_sgl β' le_rfl, rhoK_sgl β' hn]

/-- **Eigenvectors**: `a · C t^{β'+n} = -(β'+n) · b · C t^{β'+n}`. -/
theorem cvec_eigen (β' : 𝕜) {a b : Rt} (hb : b ≠ 0) {C : H1Skew.SX} {M : ℤ}
    (hC : H1Skew.Low (C - 1) 1) (hreg : RegS β' M C)
    (heig : (ι0 b)⁻¹ * ι0 a * C = C * H1Skew.θX) {n : ℤ} (hn : M ≤ n) :
    actK β' a (cvec β' C n) = (-(β' + n)) • actK β' b (cvec β' C n) := by
  have hlC := low_of_low_sub_one hC
  have hge : Ge M (cvec β' C n) := fun p hp => cvec_ge β' hC n p (by omega)
  have hab : ι0 a * C = ι0 b * C * H1Skew.θX := by
    rw [mul_assoc, ← heig, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (ι0_ne_zero hb), one_mul]
  have hθl : H1Skew.Low H1Skew.θX 0 := fun i hi => by
    rw [H1Skew.θX, H1Skew.cf_mono, if_neg (by omega)]
  have e1 : actK β' a (cvec β' C n) = rhoK β' M (ι0 a * C) (sgl n 1) := by
    rw [rhoK_mul β' hreg hlC (by rw [add_zero]; exact regS_ι0 β' M a), add_zero,
      ← cvec_eq_rhoK β' hC hn, rhoK_ι0 β' a hge]
  have e2 : actK β' b (cvec β' C n) = rhoK β' M (ι0 b * C) (sgl n 1) := by
    rw [rhoK_mul β' hreg hlC (by rw [add_zero]; exact regS_ι0 β' M b), add_zero,
      ← cvec_eq_rhoK β' hC hn, rhoK_ι0 β' b hge]
  have hbC : RegS β' M (ι0 b * C) := RegS.mul hreg hlC (by rw [add_zero]; exact regS_ι0 β' M b)
  rw [e1, e2, hab, rhoK_mul β' (regS_θX β' M) hθl (by rw [add_zero]; exact hbC), add_zero,
    rhoK_θX_sgl β' hn, map_smul]

theorem ge_sub_sum_sgl (β' : 𝕜) {P : H1Skew.SX} {s M n : ℤ} (hs : H1Skew.Low P s)
    (hn : M ≤ n) (K : ℤ) :
    Ge K (rhoK β' M P (sgl n 1) - ∑ j ∈ Finset.Ico s (K - n),
      evK (ptK β' n) (H1Skew.cf P j) • sgl (n + j) (1 : 𝕜)) := by
  intro p hp
  have hsum : ∀ (S : Finset ℤ) (F : ℤ → TV 𝕜), cf (∑ j ∈ S, F j) p = ∑ j ∈ S, cf (F j) p := by
    intro S F
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, cf_add, ih]
  rw [cf_sub, hsum, rhoK_sgl β' hn, mul_one]
  simp only [cf_smulK, cf_sgl]
  by_cases hj : p - n ∈ Finset.Ico s (K - n)
  · rw [Finset.sum_eq_single (p - n)]
    · rw [if_pos (by ring), mul_one, sub_self]
    · intro j _ hj'; rw [if_neg (by omega), mul_zero]
    · intro h; exact absurd hj h
  · rw [Finset.mem_Ico] at hj
    rw [hs _ (by omega), evK_zero, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun j hj' => by
      rw [Finset.mem_Ico] at hj'; rw [if_neg (by omega), mul_zero]

/-- **Matrix entries** `P'_{n+j, n} = p'_j(β'+n)`, `P' = C⁻¹ L C`, modulo `T_{≥K}`. -/
theorem act_cvec (β' : 𝕜) {C : H1Skew.SX} (hC : H1Skew.Low (C - 1) 1) (L : Rt) {s M : ℤ}
    (hs : s ≤ 0) (hlow : H1Skew.Low (ι0 L) s) (hregC : RegS β' (M + s) C)
    (hregP : RegS β' M (C⁻¹ * ι0 L * C)) {n : ℤ} (hn : M ≤ n) (K : ℤ) :
    Ge K (actK β' L (cvec β' C n) - ∑ j ∈ Finset.Ico s (K - n),
      evK (ptK β' n) (H1Skew.cf (C⁻¹ * ι0 L * C) j) • cvec β' C (n + j)) := by
  have hlC := low_of_low_sub_one hC
  have hC0 : C ≠ 0 := fun h => by
    have := cf_zero_of_low_sub_one hC; rw [h, H1Skew.cf_zero] at this; exact zero_ne_one this
  set P := C⁻¹ * ι0 L * C
  have hCP : C * P = ι0 L * C := by
    simp only [P]; rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hC0, one_mul]
  have hlCi : H1Skew.Low C⁻¹ 0 := by
    have hu : ∀ n ≥ M + s, IsUnit (evK (ptK β' n) (H1Skew.cf C 0)) := fun n _ => by
      rw [cf_zero_of_low_sub_one hC, evK_one]; exact isUnit_one
    exact (hregC.inv hlC hu).2
  have hlP : H1Skew.Low P s := by
    have := (hlCi.mul hlow).mul hlC
    simpa using this
  have hregCM : RegS β' M C := hregC.mono (by omega)
  have hge : Ge M (cvec β' C n) := fun p hp => cvec_ge β' hC n p (by omega)
  have e1 : actK β' L (cvec β' C n) = rhoK β' (M + s) C (rhoK β' M P (sgl n 1)) := by
    rw [← rhoK_mul β' hregP hlP hregC, hCP,
      rhoK_mul β' hregCM hlC (by rw [add_zero]; exact regS_ι0 β' M L), add_zero,
      ← cvec_eq_rhoK β' hC hn, rhoK_ι0 β' L hge]
  have e2 : ∑ j ∈ Finset.Ico s (K - n), evK (ptK β' n) (H1Skew.cf P j) • cvec β' C (n + j) =
      rhoK β' (M + s) C (∑ j ∈ Finset.Ico s (K - n),
        evK (ptK β' n) (H1Skew.cf P j) • sgl (n + j) (1 : 𝕜)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [map_smul, ← cvec_eq_rhoK β' hC (by omega)]
  rw [e1, e2, ← map_sub]
  exact rhoK_ge_of_ge β' (M + s) hlC (ge_sub_sum_sgl β' hlP hn K)

theorem cf_finsumK (S : Finset ℤ) (F : ℤ → TV 𝕜) (p : ℤ) :
    cf (∑ j ∈ S, F j) p = ∑ j ∈ S, cf (F j) p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, cf_add, ih]

/-- **Triangularity**: coordinates in the `C`-basis modulo `T_{≥K}`. -/
theorem exists_coords_cvec (β' : 𝕜) {C : H1Skew.SX} (hC : H1Skew.Low (C - 1) 1) {M : ℤ}
    (_hreg : RegS β' M C) {u : TV 𝕜} (hu : Ge M u) (K : ℤ) :
    ∃ c : ℤ → 𝕜, Ge K (u - ∑ m ∈ Finset.Ico M K, c m • cvec β' C m) := by
  rcases le_or_gt K M with hKM | hMK
  · refine ⟨0, fun p hp => ?_⟩
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, sub_zero]; exact hu p (by omega)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, K = M + k := ⟨(K - M).toNat, by omega⟩
  clear hMK
  induction k with
  | zero =>
    refine ⟨0, fun p hp => ?_⟩
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, sub_zero]; exact hu p (by omega)
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    set r := cf (u - ∑ m ∈ Finset.Ico M (M + k), c m • cvec β' C m) (M + k)
    refine ⟨Function.update c (M + k) r, fun p hp => ?_⟩
    have hsplit : ∑ m ∈ Finset.Ico M (M + ↑(k + 1)), Function.update c (M + k) r m • cvec β' C m =
        ∑ m ∈ Finset.Ico M (M + k), c m • cvec β' C m + r • cvec β' C (M + k) := by
      rw [show M + ((k + 1 : ℕ) : ℤ) = M + k + 1 by push_cast; ring,
        show Finset.Ico M (M + k + 1) = insert (M + k) (Finset.Ico M (M + k)) by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), Function.update_self, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Ico] at hm
      rw [Function.update_of_ne (by omega)]
    rw [hsplit, ← sub_sub, cf_sub, cf_smulK]
    by_cases hp' : p < M + k
    · rw [hc p hp', cvec_ge β' hC _ p hp', mul_zero, sub_zero]
    · have : p = M + k := by push_cast at hp; omega
      subst this
      rw [cf_cvec_self β' hC, mul_one, sub_self]

theorem coords_cvec_unique (β' : 𝕜) {C : H1Skew.SX} (hC : H1Skew.Low (C - 1) 1) {M K : ℤ}
    (c : ℤ → 𝕜) (h : Ge K (∑ m ∈ Finset.Ico M K, c m • cvec β' C m)) :
    ∀ m ∈ Finset.Ico M K, c m = 0 := by
  have key : ∀ k : ℕ, ∀ m ∈ Finset.Ico M K, (m - M).toNat = k → c m = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro m hm hk
      rw [Finset.mem_Ico] at hm
      have h0 := h m hm.2
      rw [cf_finsumK, Finset.sum_eq_single m] at h0
      · rwa [cf_smulK, cf_cvec_self β' hC, mul_one] at h0
      · intro m' hm' hne
        rw [Finset.mem_Ico] at hm'
        rw [cf_smulK]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [ih (m' - M).toNat (by omega) m' (Finset.mem_Ico.2 hm') rfl, zero_mul]
        · rw [cvec_ge β' hC m' m hgt, mul_zero]
      · intro hn; exact absurd (Finset.mem_Ico.2 hm) hn
  exact fun m hm => key _ m hm rfl

/-! ## The abstract boundary trace over `𝕜` -/

/-- `μ ↦ Σ μ_i v_i`. -/
def lcombK {U : Type*} [AddCommGroup U] [Module 𝕜 U] {ι : Type*} [Fintype ι] (v : ι → U) :
    (ι → 𝕜) →ₗ[𝕜] U where
  toFun μ := ∑ i, μ i • v i
  map_add' μ ν := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c μ := by simp [Finset.smul_sum, smul_smul]

@[simp] theorem lcombK_apply {U : Type*} [AddCommGroup U] [Module 𝕜 U] {ι : Type*} [Fintype ι]
    (v : ι → U) (μ : ι → 𝕜) : lcombK v μ = ∑ i, μ i • v i := rfl

theorem lcombK_single {U : Type*} [AddCommGroup U] [Module 𝕜 U] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (v : ι → U) (i : ι) : lcombK (𝕜 := 𝕜) v (Pi.single i 1) = v i := by
  simp [Pi.single_apply, ite_smul]

theorem trace_pi_auxK {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → 𝕜) →ₗ[𝕜] (ι → 𝕜)) :
    LinearMap.trace 𝕜 _ f = ∑ j, f (Pi.single j 1) j := by
  rw [LinearMap.trace_eq_matrix_trace 𝕜 (Pi.basisFun 𝕜 ι), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]

/-- **The boundary trace** for a free `𝕜`-module `U/F`, with a section `s` fixing `g_T` and the
coordinates `κ` of `F/F₂` in the basis `g_B`. -/
theorem abs_traceK {U : Type*} [AddCommGroup U] [Module 𝕜 U]
    (P Q : U →ₗ[𝕜] U) (hPQ : ∀ x, P (Q x) - Q (P x) = x)
    (F F₂ : Submodule 𝕜 U) (hF₂ : F₂ ≤ F) (hPF₂ : ∀ x ∈ F₂, P x ∈ F) (hQF₂ : ∀ x ∈ F₂, Q x ∈ F)
    [Module.Free 𝕜 (U ⧸ F)] [Module.Finite 𝕜 (U ⧸ F)]
    (T B A : Finset ℤ) (hTB : Disjoint T B) (hAT : A ⊆ T) (g : ℤ → U)
    (hgB : ∀ b ∈ B, g b ∈ F)
    (hspan : ∀ x ∈ F, ∃ μ : ℤ → 𝕜, x - ∑ b ∈ B, μ b • g b ∈ F₂)
    (s : (U ⧸ F) →ₗ[𝕜] U) (hs : ∀ y, F.mkQ (s y) = y) (hsg' : ∀ u ∈ T, s (F.mkQ (g u)) = g u)
    (κ : U →ₗ[𝕜] (B → 𝕜)) (hκ : ∀ μ : B → 𝕜, ∀ x ∈ F₂, κ (∑ i, μ i • g i + x) = μ)
    (p q : ℤ → ℤ → 𝕜)
    (hp0 : ∀ u ∈ T, u ∉ A → ∀ b ∈ B, p u b = 0) (hq0 : ∀ u ∈ T, u ∉ A → ∀ b ∈ B, q u b = 0)
    (hP : ∀ v ∈ A ∪ B, P (g v) - ∑ u ∈ T ∪ B, p u v • g u ∈ F₂)
    (hQ : ∀ v ∈ A ∪ B, Q (g v) - ∑ u ∈ T ∪ B, q u v • g u ∈ F₂) :
    (Module.finrank 𝕜 (U ⧸ F) : 𝕜) =
      ∑ u ∈ A, ∑ b ∈ B, (p u b * q b u - q u b * p b u) := by
  classical
  have hsg : ∀ i : T, s (F.mkQ (g i)) = g i := fun i => hsg' i i.2
  set mk := F.mkQ
  -- `κ` on `F`
  have hκF : ∀ z ∈ F, ∀ ν : ℤ → 𝕜, z - ∑ b ∈ B, ν b • g b ∈ F₂ → κ z = fun i : B => ν i := by
    intro z _ ν hν
    have := hκ (fun i : B => ν i) _ hν
    rw [← Finset.sum_coe_sort B] at this
    simpa using this
  set r : U →ₗ[𝕜] U := LinearMap.id - s ∘ₗ mk
  have hr : ∀ z, r z ∈ F := by
    intro z
    have : mk (r z) = 0 := by
      simp only [r, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, hs,
        sub_self]
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  set LB := lcombK (𝕜 := 𝕜) (fun i : B => g i)
  -- `mk ∘ P` on `F` factors through the coordinates
  have hfac : ∀ (X : U →ₗ[𝕜] U), (∀ x ∈ F₂, X x ∈ F) → ∀ z ∈ F, mk (X z) = mk (X (LB (κ z))) := by
    intro X hX z hz
    obtain ⟨ν, hν⟩ := hspan z hz
    rw [hκF z hz ν hν]
    have hLB : LB (fun i : B => ν i) = ∑ b ∈ B, ν b • g b := by
      simp only [LB, lcombK_apply]; rw [← Finset.sum_coe_sort B]
    rw [hLB]
    show mk (X z) = mk (X _)
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← map_sub]
    exact hX _ hν
  -- the identity on `U/F`
  have hid : (LinearMap.id : (U ⧸ F) →ₗ[𝕜] (U ⧸ F)) =
      (mk ∘ₗ P ∘ₗ s) ∘ₗ (mk ∘ₗ Q ∘ₗ s) - (mk ∘ₗ Q ∘ₗ s) ∘ₗ (mk ∘ₗ P ∘ₗ s) +
      ((mk ∘ₗ P ∘ₗ LB) ∘ₗ (κ ∘ₗ r ∘ₗ Q ∘ₗ s) - (mk ∘ₗ Q ∘ₗ LB) ∘ₗ (κ ∘ₗ r ∘ₗ P ∘ₗ s)) := by
    refine LinearMap.ext fun y => ?_
    have e1 := hfac P hPF₂ (r (Q (s y))) (hr _)
    have e2 := hfac Q hQF₂ (r (P (s y))) (hr _)
    simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
    rw [← e1, ← e2]
    conv_lhs => rw [← hs y, ← hPQ (s y)]
    simp only [r, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
    abel
  have htr := congrArg (LinearMap.trace 𝕜 _) hid
  rw [LinearMap.trace_id, map_add, map_sub, map_sub,
    LinearMap.trace_comp_comm' (mk ∘ₗ Q ∘ₗ s) (mk ∘ₗ P ∘ₗ s), sub_self, zero_add,
    LinearMap.trace_comp_comm' (κ ∘ₗ r ∘ₗ Q ∘ₗ s) (mk ∘ₗ P ∘ₗ LB),
    LinearMap.trace_comp_comm' (κ ∘ₗ r ∘ₗ P ∘ₗ s) (mk ∘ₗ Q ∘ₗ LB)] at htr
  rw [htr]
  -- the entries
  have hsP : ∀ (X : U →ₗ[𝕜] U) (x : ℤ → ℤ → 𝕜), (∀ u ∈ T, u ∉ A → ∀ b ∈ B, x u b = 0) →
      (∀ v ∈ A ∪ B, X (g v) - ∑ u ∈ T ∪ B, x u v • g u ∈ F₂) →
      ∀ b ∈ B, s (mk (X (g b))) = ∑ u ∈ A, x u b • g u := by
    intro X x hx0 hX b hb
    have h1 : mk (X (g b)) = ∑ u ∈ T, x u b • mk (g u) := by
      have hm := hX b (Finset.mem_union_right _ hb)
      have hBF : ∑ u ∈ B, x u b • g u ∈ F := F.sum_mem fun u hu => F.smul_mem _ (hgB u hu)
      rw [Finset.sum_union hTB] at hm
      have : X (g b) - ∑ u ∈ T, x u b • g u ∈ F := by
        have := F.add_mem (hF₂ hm) hBF
        rwa [sub_add_eq_sub_sub, sub_add_cancel] at this
      rw [← sub_eq_zero]
      have h0 : mk (X (g b) - ∑ u ∈ T, x u b • g u) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact this
      simpa [map_sub, map_sum, map_smul] using h0
    rw [h1, map_sum]
    rw [← Finset.sum_subset hAT (fun u hu huA => by rw [hx0 u hu huA b hb, zero_smul, map_zero])]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [map_smul]
    congr 1
    exact hsg ⟨u, hAT hu⟩
  have hrQ : ∀ (X : U →ₗ[𝕜] U) (x : ℤ → ℤ → 𝕜),
      (∀ v ∈ A ∪ B, X (g v) - ∑ u ∈ T ∪ B, x u v • g u ∈ F₂) →
      ∀ u ∈ A, κ (r (X (g u))) = fun i : B => x i u := by
    intro X x hX u hu
    have hm := hX u (Finset.mem_union_left _ hu)
    have hsx : s (mk (X (g u))) = ∑ y ∈ T, x y u • g y := by
      have hBF : ∑ y ∈ B, x y u • g y ∈ F := F.sum_mem fun y hy => F.smul_mem _ (hgB y hy)
      have h1 : mk (X (g u)) = ∑ y ∈ T, x y u • mk (g y) := by
        rw [Finset.sum_union hTB] at hm
        have : X (g u) - ∑ y ∈ T, x y u • g y ∈ F := by
          have := F.add_mem (hF₂ hm) hBF
          rwa [sub_add_eq_sub_sub, sub_add_cancel] at this
        rw [← sub_eq_zero]
        have h0 : mk (X (g u) - ∑ y ∈ T, x y u • g y) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact this
        simpa [map_sub, map_sum, map_smul] using h0
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [map_smul]
      congr 1
      exact hsg ⟨y, hy⟩
    refine hκF _ (hr _) (fun y => x y u) ?_
    simp only [r, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hsx]
    rw [Finset.sum_union hTB] at hm
    convert hm using 1
    abel
  rw [trace_pi_auxK, trace_pi_auxK, ← Finset.sum_sub_distrib]
  conv_rhs => rw [Finset.sum_comm, ← Finset.sum_coe_sort B]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.comp_apply]
  rw [show LB (Pi.single i 1) = g i from lcombK_single _ i, hsP P p hp0 hP i i.2,
    hsP Q q hq0 hQ i i.2, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, hrQ Q q hQ u hu, hrQ P p hP u hu]

/-! ## Lemma `lem:Fs` -/

/-- `𝔉(s) = Σ_{u < s ≤ v, u,v ∈ s+eℤ} (P'_{uv} Q'_{vu} - Q'_{uv} P'_{vu})`, as an element of `ℂ(θ)`
(read at `-s`): `u = s - ae` (`1 ≤ a ≤ A`), `v = s + be` (`0 ≤ b ≤ A`). -/
def bdryF (e A : ℕ) (P' Q' : H1Skew.SX) : Kt :=
  ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.range (A + 1),
    (H1Skew.τ ((b * e : ℕ) : ℤ) (H1Skew.cf P' (-(((a + b) * e : ℕ) : ℤ))) *
        H1Skew.τ (-((a * e : ℕ) : ℤ)) (H1Skew.cf Q' (((a + b) * e : ℕ) : ℤ)) -
      H1Skew.τ ((b * e : ℕ) : ℤ) (H1Skew.cf Q' (-(((a + b) * e : ℕ) : ℤ))) *
        H1Skew.τ (-((a * e : ℕ) : ℤ)) (H1Skew.cf P' (((a + b) * e : ℕ) : ℤ)))

/-- The diagonal terms of `[P', Q']_0` at shift `j e`. -/
def diagD (e : ℕ) (P' Q' : H1Skew.SX) (j : ℤ) : Kt :=
  H1Skew.τ (j * e) (H1Skew.cf P' (-(j * e))) * H1Skew.cf Q' (j * e) -
    H1Skew.τ (j * e) (H1Skew.cf Q' (-(j * e))) * H1Skew.cf P' (j * e)

theorem diagD_neg (e : ℕ) (P' Q' : H1Skew.SX) (j : ℤ) :
    diagD e P' Q' (-j) = -H1Skew.τ (-(j * e)) (diagD e P' Q' j) := by
  simp only [diagD, map_sub, map_mul, ← H1Skew.τ_add, neg_mul, neg_neg, neg_add_cancel,
    H1Skew.τ_zero]
  ring

theorem diagD_zero (e : ℕ) (P' Q' : H1Skew.SX) : diagD e P' Q' 0 = 0 := by
  simp only [diagD, zero_mul, neg_zero, H1Skew.τ_zero]; ring

theorem tele (E : ℤ) (x : Kt) (k : ℕ) :
    ∑ a ∈ Finset.Icc 1 k, (H1Skew.τ E (H1Skew.τ (-((a : ℤ) * E)) x) - H1Skew.τ (-((a : ℤ) * E)) x) =
      x - H1Skew.τ (-((k : ℤ) * E)) x := by
  induction k with
  | zero => simp [H1Skew.τ_zero]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, ← H1Skew.τ_add]
    have : E + -(((k + 1 : ℕ) : ℤ) * E) = -((k : ℤ) * E) := by push_cast; ring
    rw [this]; ring

/-- `𝔉(s + e) = 𝔉(s) + 1`. -/
theorem bdryF_step {e A : ℕ} (he : 0 < e) {P' Q' : H1Skew.SX}
    (hP : H1Skew.ShiftsIn (e : ℤ) P') (hQ : H1Skew.ShiftsIn (e : ℤ) Q')
    (hlP : H1Skew.Low P' (-((A * e : ℕ) : ℤ))) (hlQ : H1Skew.Low Q' (-((A * e : ℕ) : ℤ)))
    (hcomm : P' * Q' - Q' * P' = 1) :
    H1Skew.τ (e : ℤ) (bdryF e A P' Q') - bdryF e A P' Q' = 1 := by
  classical
  set E : ℤ := ((e : ℕ) : ℤ) with hEdef
  have hE : 0 < E := by rw [hEdef]; exact_mod_cast he
  set D := diagD e P' Q'
  set N : ℤ := ((A * e : ℕ) : ℤ)
  have hN : N = A * E := by simp [N, E]
  have hD0 : D 0 = 0 := diagD_zero e P' Q'
  have hDneg : ∀ j, D (-j) = -H1Skew.τ (-(j * E)) (D j) := fun j => diagD_neg e P' Q' j
  -- (1) the commutator at shift 0
  have hc : ∑ j ∈ Finset.Icc (-(A : ℤ)) A, D j = 1 := by
    have h0 := congrArg (fun z => H1Skew.cf z 0) hcomm
    simp only [H1Skew.cf_sub, H1Skew.cf_one_zero] at h0
    rw [H1Skew.cf_mul_window hlP hlQ (Finset.Icc (-N) N)
        (fun j h1 h2 => Finset.mem_Icc.2 ⟨h1, by omega⟩),
      H1Skew.cf_mul_window hlQ hlP (Finset.Icc (-N) N)
        (fun j h1 h2 => Finset.mem_Icc.2 ⟨h1, by omega⟩), ← Finset.sum_sub_distrib] at h0
    have hsub : (Finset.Icc (-(A : ℤ)) A).image (fun k => k * E) ⊆ Finset.Icc (-N) N := by
      intro j hj
      simp only [Finset.mem_image, Finset.mem_Icc] at hj
      obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hj
      rw [Finset.mem_Icc, hN]
      constructor <;> nlinarith
    have hzero : ∀ j ∈ Finset.Icc (-N) N, j ∉ (Finset.Icc (-(A : ℤ)) A).image (fun k => k * E) →
        H1Skew.term P' Q' 0 j - H1Skew.term Q' P' 0 j = 0 := by
      intro j hjW hj
      have hnd : ¬ E ∣ j := by
        rintro ⟨k, rfl⟩
        apply hj
        rw [Finset.mem_Icc, hN] at hjW
        refine Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨?_, ?_⟩, mul_comm _ _⟩
        · by_contra h'; push_neg at h'; nlinarith
        · by_contra h'; push_neg at h'; nlinarith
      simp only [H1Skew.term, hQ j hnd, hP j hnd, mul_zero, sub_zero]
    rw [← h0, ← Finset.sum_subset hsub hzero,
      Finset.sum_image (fun x _ y _ h => mul_right_cancel₀ hE.ne' h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [D, diagD, H1Skew.term, zero_sub, E]
  -- (2) vanishing above `A`
  have hvan : ∀ k : ℤ, (A : ℤ) < k → D k = 0 := by
    intro k hk
    have h1 : -(k * E) < -N := by rw [hN]; nlinarith
    simp only [D, diagD, ← hEdef, hlP _ h1, hlQ _ h1, map_zero, zero_mul, sub_zero]
  -- (3) the summands
  have hab : ∀ a b : ℕ,
      H1Skew.τ ((b * e : ℕ) : ℤ) (H1Skew.cf P' (-(((a + b) * e : ℕ) : ℤ))) *
          H1Skew.τ (-((a * e : ℕ) : ℤ)) (H1Skew.cf Q' (((a + b) * e : ℕ) : ℤ)) -
        H1Skew.τ ((b * e : ℕ) : ℤ) (H1Skew.cf Q' (-(((a + b) * e : ℕ) : ℤ))) *
          H1Skew.τ (-((a * e : ℕ) : ℤ)) (H1Skew.cf P' (((a + b) * e : ℕ) : ℤ)) =
        H1Skew.τ (-((a : ℤ) * E)) (D ((a + b : ℕ) : ℤ)) := by
    intro a b
    simp only [D, diagD, map_sub, map_mul, ← H1Skew.τ_add, E]
    have e1 : -((a : ℤ) * e) + ((a + b : ℕ) : ℤ) * e = ((b * e : ℕ) : ℤ) := by push_cast; ring
    have e2 : (((a + b) * e : ℕ) : ℤ) = ((a + b : ℕ) : ℤ) * e := by push_cast; ring
    have e3 : ((a * e : ℕ) : ℤ) = (a : ℤ) * e := by push_cast; ring
    rw [e1, e2, e3]
  -- (4) regroup by `k = a + b`
  have hF : bdryF e A P' Q' =
      ∑ k ∈ Finset.Icc 1 A, ∑ a ∈ Finset.Icc 1 k, H1Skew.τ (-((a : ℤ) * E)) (D k) := by
    simp only [bdryF, hab]
    have h1 : ∀ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.range (A + 1),
        H1Skew.τ (-((a : ℤ) * E)) (D ((a + b : ℕ) : ℤ)) =
        ∑ k ∈ Finset.Icc a A, H1Skew.τ (-((a : ℤ) * E)) (D (k : ℤ)) := by
      intro a ha
      have hr : ∑ k ∈ Finset.Ico a (a + (A + 1)), H1Skew.τ (-((a : ℤ) * E)) (D (k : ℤ)) =
          ∑ b ∈ Finset.range (A + 1), H1Skew.τ (-((a : ℤ) * E)) (D ((a + b : ℕ) : ℤ)) := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      rw [← hr]
      symm
      refine Finset.sum_subset (fun k hk => by simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢; omega)
        (fun k hk hk' => ?_)
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hk hk'
      rw [hvan k (by omega), map_zero]
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_comm' (fun a k => by simp only [Finset.mem_Icc]; omega)
  rw [hF, map_sum, ← Finset.sum_sub_distrib]
  simp only [map_sum, ← Finset.sum_sub_distrib, tele]
  -- (5) compare with the commutator
  rw [← hc]
  have hsplit : ∑ j ∈ Finset.Icc (-(A : ℤ)) A, D j =
      ∑ j ∈ Finset.Ioc (0 : ℤ) A, D j + ∑ j ∈ Finset.Ioc (0 : ℤ) A, D (-j) := by
    have hu : Finset.Icc (-(A : ℤ)) A = Finset.Ioc (0 : ℤ) A ∪ Finset.Icc (-(A : ℤ)) 0 := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
    have hu2 : Finset.Icc (-(A : ℤ)) 0 = insert 0 (Finset.Ico (-(A : ℤ)) 0) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hu, Finset.sum_union (Finset.disjoint_left.2 fun x h1 h2 => by
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega),
      hu2, Finset.sum_insert (by simp), hD0, zero_add]
    congr 1
    refine Finset.sum_nbij' (fun j => -j) (fun j => -j) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico, Finset.mem_Ioc, Finset.mem_coe] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_Ico, Finset.mem_Ioc, Finset.mem_coe] at hj ⊢; omega
    · intro j _; ring
    · intro j _; ring
    · intro j _; rw [neg_neg]
  rw [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_nbij' (fun k : ℕ => (k : ℤ)) (fun j => j.toNat) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_coe] at hk ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_coe] at hj ⊢; omega
  · intro k _; simp
  · intro j hj; simp only [Finset.mem_Ioc, Finset.mem_coe] at hj; omega
  · intro k _
    rw [hDneg]; ring

/-- **Lemma `lem:Fs`**: `𝔉(s) = s/e + c` (read at `-s`: `-θ/e + c`). -/
theorem bdryF_eq {e A : ℕ} (he : 0 < e) {P' Q' : H1Skew.SX}
    (hP : H1Skew.ShiftsIn (e : ℤ) P') (hQ : H1Skew.ShiftsIn (e : ℤ) Q')
    (hlP : H1Skew.Low P' (-((A * e : ℕ) : ℤ))) (hlQ : H1Skew.Low Q' (-((A * e : ℕ) : ℤ)))
    (hcomm : P' * Q' - Q' * P' = 1) :
    ∃ c : ℂ, bdryF e A P' Q' = algebraMap ℂ[X] Kt (C c - C ((e : ℂ)⁻¹) * X) := by
  have hstep := bdryF_step he hP hQ hlP hlQ hcomm
  set F := bdryF e A P' Q'
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  set G := F + algebraMap ℂ Kt ((e : ℂ)⁻¹) * H1Skew.θK
  have hG : H1Skew.τ (e : ℤ) G = G := by
    simp only [G, map_add, map_mul, AlgEquiv.commutes, H1Skew.θK, H1Skew.τ_X]
    rw [show H1Skew.τ (e : ℤ) F = F + 1 by rw [← hstep]; ring, mul_sub, ← map_mul,
      show (e : ℂ)⁻¹ * ((e : ℤ) : ℂ) = 1 by push_cast; field_simp, map_one]
    ring
  obtain ⟨c, hc⟩ := H1Skew.periodic_const (by exact_mod_cast he.ne') hG
  refine ⟨c, ?_⟩
  have : F = algebraMap ℂ Kt c - algebraMap ℂ Kt ((e : ℂ)⁻¹) * H1Skew.θK := by
    rw [← hc]; ring
  rw [this, map_sub, map_mul, algebraMap_C_K, algebraMap_C_K]

end DC1.Indicial
