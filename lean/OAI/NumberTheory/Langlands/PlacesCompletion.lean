module

public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues
public import OAI.FieldTheory.Langlands.FieldExtensionScalars
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Field.Instances

/-!
# Chosen completions

For both finite and infinite places we make an opaque choice of a completion
with respect to the standard normalized absolute value (`‖p‖ = p⁻¹` in
the finite case).

If a base **field** acts on `K`, it acts also on the completion. See
`OAI.FieldTheory.Langlands.FieldExtensionScalars` for the scalar conventions. In particular we
avoid a diamond over `ℚ`.
-/

public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands

open Langlands

variable {K : Type} [Field K] [NumberField K]

namespace Place

open FieldTheory.Langlands

variable (v : Place K)

/-- Implementation detail of the opaque choice. -/
structure Model where
  Carrier : Type
  [inst : NormedField Carrier]
  [complete : CompleteSpace Carrier]
  emb : K →+* Carrier
  norm_eq : ∀ x, ‖emb x‖ = v.abv x
  dense : DenseRange emb

open UniformSpace.Completion

opaque model : Model v := {
  Carrier := v.abv.Completion
  emb := coeRingHom.comp (WithAbs.equiv v.abv).symm.toRingHom
  norm_eq := fun x => norm_coe ((WithAbs.equiv v.abv).symm x)
  dense := denseRange_coe.comp (WithAbs.equiv v.abv).symm.surjective.denseRange
    (continuous_coe _) }

@[expose] section

/-- The completion of `K` at `v`. -/
@[instance_reducible] def Comp : Type := v.model.Carrier

instance : NontriviallyNormedField v.Comp := by
  letI := v.model.inst
  let ff := rebaseField v.model.emb
  have hn : ∃ x : v.model.Carrier, 1 < ‖x‖ := by
    obtain ⟨x, hx⟩ := v.exists_one_lt_abv
    exact ⟨v.model.emb x, (v.model.norm_eq x).symm ▸ hx⟩
  let nf : NormedField v.model.Carrier :=
    { v.model.inst with toField := ff }
  exact { nf with non_trivial := hn }

instance : CompleteSpace v.Comp := v.model.complete

instance : Inhabited v.Comp := ⟨0⟩

instance : MeasurableSpace v.Comp := borel _

instance : BorelSpace v.Comp := ⟨rfl⟩

variable (F : Type*) [Field F] [Algebra F K]

instance instAlgebra : Algebra F v.Comp :=
  let f : K →+* v.Comp := v.model.emb
  (f.comp (algebraMap F K)).toAlgebra

-- As for `AlgClosure`, specialize to ℚ to improve TC matching. Similar
-- diamonds can benefit from `attribute [local instance_reducible] Rat.castHom`.
instance (priority := high) [Algebra ℚ K] : Algebra ℚ v.Comp :=
  instAlgebra v ℚ

instance (R : Type*) [Field R] [Algebra R F] [Algebra R K] [IsScalarTower R F K] :
    IsScalarTower R F v.Comp :=
  .of_algebraMap_eq fun x => congrArg v.model.emb (IsScalarTower.algebraMap_apply R F K x)

theorem norm_algebraMap (x : K) : ‖algebraMap K v.Comp x‖ = v.abv x := v.model.norm_eq x

theorem denseRange : DenseRange (algebraMap K v.Comp) := v.model.dense

instance : CharZero v.Comp :=
  charZero_of_injective_algebraMap (algebraMap K v.Comp).injective

-- Test scalar definitional compatibility.
example : instAlgebra v ℚ = DivisionRing.toRatAlgebra := rfl
example (w : Place ℚ) :
    @instAlgebra ℚ _ _ w ℚ _ (Algebra.id ℚ) = DivisionRing.toRatAlgebra := rfl

end

end Place

@[expose] section

/-- The completion at a finite place. -/
abbrev FinPlace.Comp (v : FinPlace K) := v.toPlace.Comp

/-- The completion at an infinite place. -/
abbrev _root_.OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Comp (v : InfinitePlace K) := v.toPlace.Comp

end

end OAI.NumberTheory.Langlands
