import DC1.H1C.Index

/-!
# Left dimensions in a tower `Φ(E') ⊂ Φ(𝒟) ⊂ 𝒟`

For an (injective) ring map `Φ : 𝒟 → 𝒟` and a sub-skew-field `E' ⊂ 𝒟`:
`[𝒟 : Φ(E')] = [𝒟 : Φ(𝒟)] · [𝒟 : E']` (left dimensions). Step (f) of `C:thm:cyclic`.
-/

noncomputable section

namespace DC1.H1C

open DC1

attribute [local instance 10000] Found.ringD

theorem finrank_tower (Φ : 𝒟 →+* 𝒟) (E' : Subfield 𝒟) :
    Module.finrank (Subfield.map (K := 𝒟) (L := 𝒟) Φ E') 𝒟 =
      Module.finrank (Subfield.map (K := 𝒟) (L := 𝒟) Φ (⊤ : Subfield 𝒟)) 𝒟 * Module.finrank E' 𝒟 := by
  set K := Subfield.map (K := 𝒟) (L := 𝒟) Φ (⊤ : Subfield 𝒟)
  set E := Subfield.map (K := 𝒟) (L := 𝒟) Φ E'
  have hEK : E ≤ K := fun x hx => by
    obtain ⟨y, _, rfl⟩ := Subfield.mem_map.1 hx
    exact Subfield.mem_map.2 ⟨y, Subfield.mem_top y, rfl⟩
  let _ : Module E K := Module.compHom K (Subfield.inclusion hEK)
  have _ : IsScalarTower E K 𝒟 := ⟨fun e k d => by
    change ((e : 𝒟) * (k : 𝒟)) * d = (e : 𝒟) * ((k : 𝒟) * d)
    rw [mul_assoc]⟩
  have htower := Module.finrank_mul_finrank E K 𝒟
  -- `[K : E] = [𝒟 : E']` through `Φ`
  have hmemE : ∀ r : E', Φ r ∈ E := fun r => Subfield.mem_map.2 ⟨r, r.2, rfl⟩
  have hmemK : ∀ m : 𝒟, Φ m ∈ K := fun m => Subfield.mem_map.2 ⟨m, Subfield.mem_top m, rfl⟩
  let i : E' → E := fun r => ⟨Φ r, hmemE r⟩
  have hi : Function.Bijective i := by
    constructor
    · intro r s h
      exact Subtype.ext (Φ.injective (congrArg Subtype.val h))
    · intro f
      obtain ⟨r, hr, hrf⟩ := Subfield.mem_map.1 f.2
      exact ⟨⟨r, hr⟩, Subtype.ext hrf⟩
  let j : 𝒟 ≃+ K :=
    AddEquiv.ofBijective (show 𝒟 →+ K from
      { toFun := fun m => ⟨Φ m, hmemK m⟩
        map_zero' := Subtype.ext (map_zero Φ)
        map_add' := fun m n => Subtype.ext (map_add Φ m n) })
      ⟨fun m n h => Φ.injective (congrArg Subtype.val h), fun k => by
        obtain ⟨m, _, hm⟩ := Subfield.mem_map.1 k.2
        exact ⟨m, Subtype.ext hm⟩⟩
  have hrank := rank_eq_of_equiv_equiv i j hi (fun r m => by
    apply Subtype.ext
    change Φ ((r : 𝒟) * m) = Φ r * Φ m
    exact map_mul Φ _ _)
  have hEK' : Module.finrank E K = Module.finrank E' 𝒟 := by
    simp only [Module.finrank, hrank]
  rw [← htower, hEK', mul_comm]

/-- Transport of left dimensions along a ring automorphism. -/
theorem finrank_map_equiv (Ψ : 𝒟 ≃+* 𝒟) (K : Subfield 𝒟) :
    Module.finrank (Subfield.map (K := 𝒟) (L := 𝒟) Ψ.toRingHom K) 𝒟 = Module.finrank K 𝒟 :=
  (finrank_eq_of_ringEquiv_maps Ψ K _ rfl).symm

end DC1.H1C
