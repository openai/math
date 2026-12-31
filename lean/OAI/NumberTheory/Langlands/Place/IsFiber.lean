module

public import OAI.NumberTheory.Langlands.PlacesRestrict

/-! Families indexing places above a given place. -/

public section

open NumberField

namespace OAI.NumberTheory.Langlands.Place

open Langlands

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

structure IsFiber (v : Place F) (f : F →+* E) {ι : Type*} (w : ι → Place E) : Prop where
  restrict (i) : (w i).restrict f = v
  injective : Function.Injective w
  surjective (u) : u.restrict f = v → u ∈ Set.range w

lemma isFiber_finite (v : FinPlace F) (f : F →+* E) :
    IsFiber v.toPlace f (fun w : {w : FinPlace E // w.restrict f = v} ↦ w.val.toPlace) where
  restrict w := congrArg Place.finite w.property
  injective _ _ h := Subtype.ext (Place.finite.inj h)
  surjective := by
    rintro (w|w) h
    · exact ⟨⟨w, Place.finite.inj h⟩, rfl⟩
    · cases h

lemma isFiber_infinite (v : InfinitePlace F) (f : F →+* E) :
    IsFiber v.toPlace f (fun w : {w : InfinitePlace E // w.comap f = v} ↦ w.val.toPlace) where
  restrict w := congrArg Place.infinite w.property
  injective _ _ h := Subtype.ext (Place.infinite.inj h)
  surjective := by
    rintro (w|w) h
    · cases h
    · exact ⟨⟨w, Place.infinite.inj h⟩, rfl⟩

end OAI.NumberTheory.Langlands.Place
