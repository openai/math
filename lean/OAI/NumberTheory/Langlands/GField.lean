module

public import OAI.NumberTheory.Langlands.LField.Basic

/-!
# Located finite Galois extensions of ℚ

`GField` is a subtype of `LField`, coercing to `LField` and to a field in the same way.

* `K.G` is an abbreviation for the Galois group.
* `GField.incl` shortens the inclusion between GFields.
* `d` abbreviates the absolute degree `Module.finrank ℚ _`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

-- Diamond (definitionally equal) with characteristic-zero algebra.
attribute [local instance high] IntermediateField.algebra'

namespace LField

abbrev d (K : LField) : ℕ := Module.finrank ℚ K

lemma d_pos (K : LField) : 0 < K.d := Module.finrank_pos

def isoSubfieldAlg (K : LField) : K ≃ₐ[ℚ] K.subfield :=
  AlgEquiv.ofRingEquiv (f := K.isoSubfield) (K.isoSubfield.toRingHom.toRatAlgHom.commutes)

lemma isGalois_subfield (K : LField) : IsGalois ℚ K.subfield ↔ IsGalois ℚ K :=
  ⟨fun _ => IsGalois.of_algEquiv K.isoSubfieldAlg.symm,
   fun _ => IsGalois.of_algEquiv K.isoSubfieldAlg⟩

end LField

/-- Located Galois number fields. -/
@[ext]
structure GField extends LField where
  galois : IsGalois ℚ toLField

namespace GField

instance : Coe GField LField := ⟨toLField⟩

instance : CoeSort GField Type := ⟨fun K => K.toLField⟩

attribute [instance] galois

abbrev G (K : GField) := Gal(K/ℚ)

lemma card_G (K : GField) : Nat.card K.G = K.d :=
  IsGalois.card_aut_eq_finrank _ _

local instance (K : GField) : IsGalois ℚ K.subfield :=
  (K.isGalois_subfield).mpr K.galois

lemma toLField_injective : Function.Injective toLField :=
  fun _ _ h => GField.ext (congrArg LField.subfield h)

instance : LE GField := ⟨fun F E => F.toLField ≤ E.toLField⟩

instance : LT GField := ⟨fun F E => F.toLField < E.toLField⟩

instance : Max GField :=
  ⟨fun F E => ⟨F.toLField ⊔ E.toLField, by
    rw [← LField.isGalois_subfield, LField.subfield_sup]
    exact .mk⟩⟩

instance : Min GField :=
  ⟨fun F E => ⟨F.toLField ⊓ E.toLField, by
    rw [← LField.isGalois_subfield, LField.subfield_inf]
    exact .mk⟩⟩

instance : Lattice GField :=
  toLField_injective.lattice toLField Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : OrderBot GField where
  bot := ⟨⊥, by
    rw [← LField.isGalois_subfield, LField.subfield_bot]
    exact IsGalois.of_algEquiv (IntermediateField.botEquiv _ _).symm⟩
  bot_le := fun F => bot_le (a := F.toLField)

instance : Inhabited GField := ⟨⊥⟩

@[simp] lemma toLField_le {F E : GField} : F.toLField ≤ E.toLField ↔ F ≤ E := Iff.rfl

lemma toLField_sup (F E : GField) :
    (F ⊔ E).toLField = F.toLField ⊔ E.toLField := rfl

lemma toLField_inf (F E : GField) :
    (F ⊓ E).toLField = F.toLField ⊓ E.toLField := rfl

lemma toLField_bot : (⊥ : GField).toLField = ⊥ := rfl

/-- Shorthand for `LField.incl` with a `GField` inequality proof. -/
abbrev incl {F E : GField} (h : F ≤ E) : F →+* E := LField.incl (toLField_le.mpr h)

@[simp] lemma emb_incl {F E : GField} (h : F ≤ E) (x : F) :
    E.emb (incl h x) = F.emb x :=
  LField.emb_incl (toLField_le.mpr h) _

end GField

end OAI.NumberTheory.Langlands
