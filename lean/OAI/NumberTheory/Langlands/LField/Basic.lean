module

public import OAI.NumberTheory.Langlands.GaloisBasic
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Located number fields

`LField` indexes number fields *inside* our fixed algebraic closure of the rationals.

* the underlying subfield `F.subfield`;
* an opaque carrier type `F`, with embedding `F.emb`;
* the order by inclusion; `LField.incl` gives maps between carriers;
* `LField.ofEmb` and the corresponding map `LField.mapEmb` of an arbitrary
  number field equipped with a chosen embedding.

There are **no** extra algebra instances; maps in this API are explicit ring homs.
For `ClosureHom` operations see `OAI.NumberTheory.Langlands.LField.Closure`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

@[expose] section

/-- Located number fields (finite subfields of the fixed algebraic closure of ℚ). -/
@[ext]
structure LField where
  subfield : IntermediateField ℚ (AlgClosure ℚ)
  finite : FiniteDimensional ℚ subfield

attribute [instance] LField.finite

end

namespace LField

@[expose] section

lemma subfield_injective : Function.Injective subfield := fun _ _ => LField.ext

instance : LE LField := ⟨fun F E => F.subfield ≤ E.subfield⟩

instance : LT LField := ⟨fun F E => F.subfield < E.subfield⟩

@[simp] lemma subfield_le {F E : LField} : F.subfield ≤ E.subfield ↔ F ≤ E := Iff.rfl

instance : Max LField := ⟨fun F E => ⟨F.subfield ⊔ E.subfield, inferInstance⟩⟩

instance : Min LField :=
  ⟨fun F E => ⟨F.subfield ⊓ E.subfield, by
    let f := IntermediateField.inclusion (inf_le_left (a := F.subfield) (b := E.subfield))
    exact FiniteDimensional.of_injective f.toLinearMap f.injective⟩⟩

instance : Lattice LField :=
  subfield_injective.lattice subfield Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : OrderBot LField where
  bot := ⟨⊥, inferInstance⟩
  bot_le := fun F => bot_le (a := F.subfield)

instance : Inhabited LField := ⟨⊥⟩

lemma subfield_sup (F E : LField) :
    (F ⊔ E).subfield = F.subfield ⊔ E.subfield := rfl

lemma subfield_inf (F E : LField) :
    (F ⊓ E).subfield = F.subfield ⊓ E.subfield := rfl

lemma subfield_bot : (⊥ : LField).subfield = ⊥ := rfl

end

/-- Implementation detail of `Carrier`. -/
structure Model (F : LField) where
  Carrier : Type
  [field : Field Carrier]
  [nf : NumberField Carrier]
  iso : Carrier ≃+* F.subfield

opaque model (F : LField) : Model F := {
  Carrier := F.subfield
  nf := { to_charZero := inferInstance, to_finiteDimensional := F.finite }
  iso := .refl _ }

@[expose] section

/-- Opaque carrier field. -/
def Carrier (F : LField) : Type := F.model.Carrier

instance : CoeSort LField Type := ⟨Carrier⟩

instance (F : LField) : Field F := F.model.field

instance (F : LField) : NumberField F := F.model.nf

instance (F : LField) : Inhabited F := ⟨0⟩

def isoSubfield (F : LField) : F ≃+* F.subfield := F.model.iso

/-- Embedding of a located field into the ambient field. -/
def emb (F : LField) : F →+* AlgClosure ℚ :=
  F.subfield.val.toRingHom.comp F.isoSubfield.toRingHom

variable {F E L : LField}

lemma mem_subfield {x : AlgClosure ℚ} :
    x ∈ F.subfield ↔ ∃ y, F.emb y = x := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := F.isoSubfield.surjective ⟨x, h⟩
    exact ⟨y, congr_arg Subtype.val hy⟩
  · rintro ⟨y, rfl⟩
    exact (F.isoSubfield y).property

lemma emb_mem_subfield (x : F) : F.emb x ∈ F.subfield :=
  mem_subfield.mpr ⟨x, rfl⟩

/-- Inclusion of located fields. -/
def incl (h : F ≤ E) : F →+* E :=
  E.isoSubfield.symm.toRingHom.comp <|
    (IntermediateField.inclusion (subfield_le.mpr h)).toRingHom.comp F.isoSubfield.toRingHom

@[simp] lemma emb_incl (h : F ≤ E) (x : F) : E.emb (incl h x) = F.emb x :=
  congr_arg Subtype.val (E.isoSubfield.apply_symm_apply
    (IntermediateField.inclusion (subfield_le.mpr h) (F.isoSubfield x)))

lemma le_of_emb (f : F →+* E) (hf : ∀ x, E.emb (f x) = F.emb x) : F ≤ E := by
  rintro y hy
  obtain ⟨x, rfl⟩ := mem_subfield.mp hy
  exact mem_subfield.mpr ⟨_, hf x⟩

@[simp] lemma incl_refl (h : F ≤ F) : incl h = RingHom.id F := by
  ext x
  apply F.emb.injective
  simp

@[simp] lemma incl_incl (h : F ≤ E) (h' : E ≤ L) (x : F) :
    incl h' (incl h x) = incl (h.trans h') x := by
  apply L.emb.injective
  simp

lemma incl_comp_incl (h : F ≤ E) (h' : E ≤ L) :
    (incl h').comp (incl h) = incl (h.trans h') := by
  ext
  exact incl_incl h h' _

/-- The bottom field consists of the rationals. -/
def botEquiv : (⊥ : LField) ≃+* ℚ :=
  (⊥ : LField).isoSubfield.trans (IntermediateField.botEquiv ℚ (AlgClosure ℚ)).toRingEquiv

variable {K : Type} [Field K] [NumberField K]

/-- The field given by an embedding into `AlgClosure ℚ`. -/
def ofEmb (j : K →+* AlgClosure ℚ) : LField :=
  ⟨j.toRatAlgHom.fieldRange,
    FiniteDimensional.of_surjective j.toRatAlgHom.equivFieldRange.toLinearMap
      j.toRatAlgHom.equivFieldRange.surjective⟩

/-- Identification of `K` with its embedded copy. -/
def ofEmbEquiv (j : K →+* AlgClosure ℚ) : K ≃+* ofEmb j :=
  j.toRatAlgHom.equivFieldRange.toRingEquiv.trans (ofEmb j).isoSubfield.symm

@[simp] lemma emb_ofEmbEquiv (j : K →+* AlgClosure ℚ) (x : K) :
    (ofEmb j).emb (ofEmbEquiv j x) = j x :=
  congr_arg Subtype.val ((ofEmb j).isoSubfield.apply_symm_apply
    (j.toRatAlgHom.equivFieldRange x))

lemma mem_subfield_ofEmb {j : K →+* AlgClosure ℚ} {x : AlgClosure ℚ} :
    x ∈ (ofEmb j).subfield ↔ ∃ y, j y = x := Iff.rfl

@[simp] lemma ofEmb_emb (F : LField) : ofEmb F.emb = F :=
  subfield_injective (IntermediateField.ext fun _ => mem_subfield.symm)

/-- Embedding of a number field in a located field, compatible with the given embedding. -/
def mapEmb {j : K →+* AlgClosure ℚ} (h : ofEmb j ≤ F) : K →+* F :=
  (incl h).comp (ofEmbEquiv j).toRingHom

@[simp] lemma emb_mapEmb {j : K →+* AlgClosure ℚ} (h : ofEmb j ≤ F) (x : K) :
    F.emb (mapEmb h x) = j x :=
  (emb_incl h _).trans (emb_ofEmbEquiv _ _)

lemma ofEmb_le {j : K →+* AlgClosure ℚ} (f : K →+* F)
    (hf : ∀ x, F.emb (f x) = j x) : ofEmb j ≤ F := by
  intro z hz
  obtain ⟨x, rfl⟩ := mem_subfield_ofEmb.mp hz
  exact mem_subfield.mpr ⟨_, hf x⟩

end

end LField
end OAI.NumberTheory.Langlands
