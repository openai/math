module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.KrullTopology
public import OAI.FieldTheory.Langlands.FieldExtensionScalars

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Profinite

/-!
# Chosen algebraic closures

We use an opaque choice of an algebraic closure of a field. Downstream this
saves on reducibility and also allows setting the rational algebra instance
(obtained using the extension through the base field) to agree definitionally
with the forgetful one.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Field K]

namespace AlgClosure

/-- Implementation detail of the opaque choice. -/
structure Model where
  Carrier : Type
  [inst : Field Carrier]
  map : K →+* Carrier
  closed : IsAlgClosed Carrier
  algebraic : letI := map.toAlgebra; Algebra.IsAlgebraic K Carrier

opaque model : Model K := {
  Carrier := AlgebraicClosure K
  map := algebraMap K (AlgebraicClosure K)
  closed := inferInstance
  algebraic := by
    have h : (algebraMap K (AlgebraicClosure K)).toAlgebra =
        (inferInstance : Algebra K (AlgebraicClosure K)) :=
      Algebra.algebra_ext _ _ (fun _ => rfl)
    rw [h]
    infer_instance }

end AlgClosure

@[expose] section

/-- Our chosen algebraic closure of `K`. -/
@[instance_reducible] def AlgClosure : Type := (AlgClosure.model K).Carrier

namespace AlgClosure

open FieldTheory.Langlands

instance : Field (AlgClosure K) :=
  letI := (model K).inst
  rebaseField (L := (model K).Carrier) (model K).map

instance : Inhabited (AlgClosure K) := ⟨0⟩

variable (k : Type*) [Field k] [Algebra k K]

instance : Algebra k (AlgClosure K) :=
  let f : K →+* (AlgClosure K) := (model K).map
  (f.comp (algebraMap k K)).toAlgebra

-- This specialization guides instance search. `DivisionRing.toRatAlgebra`
-- is definitionally the same, but matching at instances transparency can
-- also require `attribute [local instance_reducible] Rat.castHom`.
instance (priority := high) [Algebra ℚ K] : Algebra ℚ (AlgClosure K) :=
  instAlgebra K ℚ

variable (R : Type*) [Field R] [Algebra R k] [Algebra R K] [IsScalarTower R k K]

instance : IsScalarTower R k (AlgClosure K) :=
  .of_algebraMap_eq (fun x =>
    congrArg ((model K).map ·) (IsScalarTower.algebraMap_apply R k K x))

instance : IsAlgClosed (AlgClosure K) :=
  ⟨(model K).closed.splits⟩

instance : IsAlgClosure K (AlgClosure K) where
  isAlgClosed := inferInstance
  isAlgebraic := (model K).algebraic

instance (priority := low) [Algebra.IsAlgebraic k K] : IsAlgClosure k (AlgClosure K) :=
  ⟨inferInstance, .trans k K _⟩

instance (p : ℕ) [CharP K p] : CharP (AlgClosure K) p :=
  charP_of_injective_algebraMap (algebraMap K (AlgClosure K)).injective p

instance [CharZero K] : CharZero (AlgClosure K) :=
  charZero_of_injective_algebraMap (algebraMap K (AlgClosure K)).injective

instance [PerfectField K] : IsGalois K (AlgClosure K) where

end AlgClosure

/-- Galois group of our chosen algebraic closure, with Krull topology. -/
abbrev AbsGal := Gal(AlgClosure K/K)

instance : T2Space Gal(AlgClosure K/K) :=
  krullTopology_t2

instance [PerfectField K] : CompactSpace Gal(AlgClosure K/K) :=
  inferInstance

end

end OAI.NumberTheory.Langlands
