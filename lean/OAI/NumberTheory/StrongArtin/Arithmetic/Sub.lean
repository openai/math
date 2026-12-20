module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Finite subextensions

`FinSub k Ω` denotes the lattice of finite subextensions of `Ω/k`.
`NF = FinSub ℚ Qbar` will index our number fields. All number fields occur this way up to isomorphism.
This concrete set-sized model also gives us a common ambient absolute Galois group.

Most API should use embeddings `K →ₐ[ℚ] L` (or inclusions) rather than a chosen
`Algebra K L`. We **do** offer an algebra instance for `Fact (K ≤ L)` to ease
interfacing with mathlib.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.StrongArtin

/-- A finite subextension. -/
structure FinSub (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] where
  /-- Underlying intermediate field. -/
  sub : IntermediateField k Ω
  [finite : FiniteDimensional k sub]

namespace FinSub
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

attribute [instance] finite

theorem sub_injective : Function.Injective (sub : FinSub k Ω → _) :=
  by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl

instance : PartialOrder (FinSub k Ω) :=
  PartialOrder.lift _ sub_injective

instance : Lattice (FinSub k Ω) where
  sup K L := ⟨K.sub ⊔ L.sub⟩
  le_sup_left K L := @le_sup_left _ _ K.sub L.sub
  le_sup_right K L := @le_sup_right _ _ K.sub L.sub
  sup_le K L M := @sup_le _ _ K.sub L.sub M.sub
  inf K L := @mk _ _ _ _ _ (K.sub ⊓ L.sub) <| by infer_instance
  inf_le_left K L := @inf_le_left _ _ K.sub L.sub
  inf_le_right K L := @inf_le_right _ _ K.sub L.sub
  le_inf K L M := @le_inf _ _ K.sub L.sub M.sub

instance : OrderBot (FinSub k Ω) where
  bot := ⟨⊥⟩
  bot_le K := @bot_le _ _ _ K.sub

instance : Inhabited (FinSub k Ω) := ⟨⊥⟩

end FinSub

/-- Qbar's data, bundled so we can hide its model. -/
structure QbarModel where
  carrier : Type
  [field : Field carrier]
  [charZero : CharZero carrier]
  [closure : IsAlgClosure ℚ carrier]

opaque qbarModel : QbarModel := @QbarModel.mk (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instIsAlgClosure ℚ)

/-- A fixed algebraic closure of the rationals. -/
def Qbar : Type := qbarModel.carrier
instance : Field Qbar := qbarModel.field
instance : CharZero Qbar := qbarModel.charZero
instance : IsAlgClosure ℚ Qbar := qbarModel.closure
instance : IsAlgClosed Qbar := IsAlgClosure.isAlgClosed ℚ

/-- Number fields: concrete finite subfields of a fixed algebraic closure. -/
abbrev NF := FinSub ℚ Qbar

/-- Absolute Galois group of ℚ. -/
abbrev GQ := Gal(Qbar/ℚ)

namespace NF
variable (K L : NF)

/-- Field carrier; a named type for TC performance. -/
def Val : Type := K.sub

instance : CoeSort NF Type := ⟨Val⟩
instance : Field K := inferInstanceAs (Field K.sub)
instance : NumberField K where
  to_charZero := inferInstanceAs (CharZero K.sub)
  to_finiteDimensional := K.finite
instance : Algebra K Qbar := inferInstanceAs (Algebra K.sub Qbar)
instance : IsGalois K Qbar := inferInstanceAs (IsGalois K.sub Qbar)
instance : IsScalarTower ℚ K Qbar := .of_algebraMap_eq' rfl

/-- Canonical embedding. -/
def emb : K →ₐ[ℚ] Qbar := IsScalarTower.toAlgHom ℚ K Qbar

abbrev Emb (K L : NF) := K →ₐ[ℚ] L

/-- Canonical inclusion. -/
def inc {K L : NF} (h : K ≤ L) : K.Emb L :=
  @IntermediateField.inclusion ℚ Qbar _ _ _ K.sub L.sub h

namespace Algebra

scoped instance [h : Fact (K ≤ L)] : Algebra K L :=
  (inc h.out).toRingHom.toAlgebra
scoped instance [Fact (K ≤ L)] : IsScalarTower K L Qbar :=
  .of_algebraMap_eq' rfl

end Algebra

/-- Absolute degree. -/
def deg : ℕ := Module.finrank ℚ K

/-- The subgroup fixing K. -/
def G : Subgroup GQ := K.sub.fixingSubgroup
