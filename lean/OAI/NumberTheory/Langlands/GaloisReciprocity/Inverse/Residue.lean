module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.PitchBound
public import OAI.NumberTheory.Langlands.PlacesBasic
public import OAI.NumberTheory.Langlands.ResRing

/-! # The local ring used for recurrence coefficients -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse

variable {E : Type} [Field E] [NumberField E] (v : FinPlace E)

/-- Subring of the number field integral at v. -/
def PitchLocal : Subring E :=
  (integers v.Comp).toSubring.comap (algebraMap E v.Comp)

/-- Map to the completed local ring. -/
def toLocal : PitchLocal v →+* integers v.Comp :=
  ((algebraMap E v.Comp).comp (PitchLocal v).subtype).codRestrict _
    (fun x => x.property)

/-- Reduction. -/
def reduction (k : ℕ) : PitchLocal v →+* ResRing v.Comp k :=
  (integers.reduce v.Comp k).comp (toLocal v)

theorem toLocal_coe (x : PitchLocal v) :
    (toLocal v x : v.Comp) = algebraMap E v.Comp x := rfl

theorem mem_pitchLocal (x : E) : x ∈ PitchLocal v ↔ v.toPlace.abv x ≤ 1 := by
  rw [← Place.norm_algebraMap]
  rfl

theorem integral_mem {x : E} (h : IsIntegral ℤ x) :
    x ∈ PitchLocal v :=
  (mem_pitchLocal ..).mpr (v.abv_int_le_one ⟨x,h⟩)


variable {p : Nat.Primes}

theorem prime_abv (hp : v.p ≠ p) : v.toPlace.abv p.val = 1 := by
  have hc : (p.val : E) ∈ PitchLocal v := natCast_mem _ _
  apply (mem_pitchLocal v _ |>.mp hc).eq_or_lt.resolve_right
  rw [← Place.norm_algebraMap, map_natCast]
  intro h
  exact hp ((v.resChar_comp).symm.trans ((resChar_eq_iff v.Comp p).mpr h))

theorem prime_inv_mem (hp : v.p ≠ p) : (p.val : E)⁻¹ ∈ PitchLocal v := by
  rw [mem_pitchLocal, map_inv₀, prime_abv v hp, inv_one]

theorem pitchSize_mem (hp : v.p ≠ p) {x : E} {d h : ℕ} (hx : PitchSize p d h x) :
    x ∈ PitchLocal v := by
  have he := integral_mem v hx.integral
  simpa [mem_pitchLocal, prime_abv v hp] using he

theorem reduction_surjective (k : ℕ) : Function.Surjective (reduction v k) := by
  intro y
  obtain ⟨z,hz⟩ := integers.reduce_surjective _ _ y
  let s := integers.reduce v.Comp k ⁻¹' {y}
  have hs : IsOpen (Subtype.val '' s) :=
    (integers.isOpen _).isOpenMap_subtype_val _ (integers.isLocallyConstant_reduce _ _ _)
  have hz' : z.val ∈ Subtype.val '' s := ⟨z,hz,rfl⟩
  obtain ⟨x,w,hw,he⟩ := v.toPlace.denseRange.mem_nhds (hs.mem_nhds hz')
  have hx : x ∈ PitchLocal v := by
    change algebraMap E v.Comp x ∈ integers v.Comp
    rw [← he]
    exact w.prop
  refine ⟨⟨x,hx⟩, ?_⟩
  change integers.reduce _ _ (toLocal v ⟨x,hx⟩) = _
  rw [show toLocal v ⟨x,hx⟩ = w from Subtype.ext he.symm]
  exact hw

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
