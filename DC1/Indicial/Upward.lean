import DC1.Indicial.Shift

/-!
# Upward solving (node S3 of `PLAN.md`)

If `L` has lowest shift `s` and the lowest coefficient `c_n = f_s(N + n)` is surjective on `V` for
every position `n ≥ M`, then `L : T^{≥M} → T^{≥M+s}` is surjective.
-/

noncomputable section

namespace DC1.Indicial

open DC1 Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The lowest coefficient `c_n = f_s(N + n)` of `L` at the input position `n`. -/
def lowC (N : Module.End ℂ V) (L : Rt) (s n : ℤ) : Module.End ℂ V :=
  aeval N ((shiftPoly L s).comp (shX n))

/-- The matrix entry: input position `k` to output position `p`. -/
def ent (N : Module.End ℂ V) (L : Rt) (p k : ℤ) : Module.End ℂ V :=
  aeval N ((shiftPoly L (p - k)).comp (shX k))

section construction

variable (N : Module.End ℂ V) (L : Rt) (s M : ℤ) (g : TV V)
  (inv : ℤ → V → V)

/-- Prefixes of the recursively defined coefficients (positions `M, M+1, …`). -/
def upPre : ℕ → ℕ → V
  | 0 => fun _ => 0
  | m + 1 => Function.update (upPre m) m
      (inv (M + m) (cf g (M + m + s) -
        ∑ i ∈ Finset.range m, ent N L (M + m + s) (M + i) (upPre m i)))

theorem upPre_stable (m i : ℕ) (hi : i < m) (k : ℕ) : upPre N L s M g inv (m + k) i =
    upPre N L s M g inv m i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, upPre, Function.update_of_ne (by omega), ih]

/-- The coefficient at position `M + m`. -/
def upF (m : ℕ) : V := upPre N L s M g inv (m + 1) m

theorem upPre_eq (m i : ℕ) (hi : i < m) : upPre N L s M g inv m i = upF N L s M g inv i := by
  have := upPre_stable N L s M g inv (i + 1) i (by omega) (m - (i + 1))
  rw [show i + 1 + (m - (i + 1)) = m by omega] at this
  exact this

theorem upF_spec (m : ℕ) : upF N L s M g inv m = inv (M + m) (cf g (M + m + s) -
    ∑ i ∈ Finset.range m, ent N L (M + m + s) (M + i) (upF N L s M g inv i)) := by
  rw [upF, upPre, Function.update_self]
  congr 2
  exact Finset.sum_congr rfl (fun i hi => by
    rw [upPre_eq N L s M g inv m i (Finset.mem_range.mp hi)])

/-- The solution. -/
def upSol : TV V :=
  mkT (fun n => if M ≤ n then upF N L s M g inv (n - M).toNat else 0)
    ⟨M, fun n hn => by
      by_contra h
      exact hn (if_neg (by omega))⟩

end construction

theorem upward (N : Module.End ℂ V) {L : Rt} {s : ℤ} (hL : HasLowestShift L s) (M : ℤ)
    (hsurj : ∀ n ≥ M, Function.Surjective (lowC N L s n)) (g : TV V) (hg : Ge (M + s) g) :
    ∃ u, Ge M u ∧ act N L u = g := by
  classical
  let inv : ℤ → V → V := fun n v =>
    if h : M ≤ n then Function.surjInv (hsurj n h) v else 0
  have hinv : ∀ m : ℕ, ∀ v, lowC N L s (M + m) (inv (M + m) v) = v := by
    intro m v
    simp only [inv, dif_pos (show M ≤ M + m by omega)]
    exact Function.surjInv_eq _ v
  let u := upSol N L s M g inv
  have hu : Ge M u := fun n hn => by
    show (if M ≤ n then _ else 0) = 0
    rw [if_neg (by omega)]
  have hcu : ∀ i : ℕ, cf u (M + i) = upF N L s M g inv i := by
    intro i
    show (if M ≤ M + i then _ else 0) = _
    rw [if_pos (by omega), show (M + i - M).toNat = i by omega]
  refine ⟨u, hu, ?_⟩
  ext p
  by_cases hp : p < M + s
  · rw [ge_act N (HasLowestShift.lowerBd hL) hu p hp, hg p hp]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = M + m + s := ⟨(p - M - s).toNat, by omega⟩
    rw [cf_act N L u M s hu (HasLowestShift.lowerBd hL)]
    rw [show M + m + s - s = M + m by ring]
    let e : ℕ ↪ ℤ := ⟨fun i : ℕ => M + i, fun a b h => by
      have : (a : ℤ) = b := by simpa using h
      exact_mod_cast this⟩
    have he : ∀ i, e i = M + i := fun _ => rfl
    have hI : Finset.Icc M (M + m) = (Finset.range (m + 1)).map e := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, he]
      constructor
      · intro hk; exact ⟨(k - M).toNat, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    rw [hI, Finset.sum_map, Finset.sum_range_succ]
    simp only [he, hcu]
    have h1 : ((shiftPoly L (M + m + s - (M + m))).comp (shX (M + m))) =
        (shiftPoly L s).comp (shX (M + m)) := by congr 2; ring
    rw [h1]
    change ∑ x ∈ Finset.range m, ent N L (M + m + s) (M + x) (upF N L s M g inv x) +
      lowC N L s (M + m) (upF N L s M g inv m) = cf g (M + m + s)
    rw [upF_spec, hinv]
    abel

end DC1.Indicial
