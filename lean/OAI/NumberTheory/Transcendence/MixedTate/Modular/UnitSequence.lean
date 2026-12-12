module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs

/-!
# Intrinsic regulator definition

An extension of the unit by V, and the values of difference vectors computed
on it (Paper four §1 definition). V and E are comparison systems over ℚ,
so we use jump at complex conjugation for real Frobenius. In `FilteredLift`
we take any lift in F⁰; in the intended application we'll prove existence,
uniqueness and arithmeticity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix

variable {I : Type*} {n e : Type} [DecidableEq n] [Fintype n] [DecidableEq e] [Fintype e]

structure UnitSequence (V : RSys ⊥ I n) (E : RSys ⊥ I e) where
  ι : Matrix e n ℂ
  π : Matrix Unit e ℂ
  inj : Function.Injective ι.mulVec
  exactness : Function.Exact ι.mulVec π.mulVec
  surj : Function.Surjective π.mulVec
  hom_ι : V.IsHom E ι
  hom_π : E.IsHom (unit ⊥ I) π

namespace UnitSequence

variable {V : RSys ⊥ I n} {E : RSys ⊥ I e} (S : UnitSequence V E) (h : HT → I)

/-- A rational Betti lift, fixed by real Frobenius. -/
def RealLift (b : e → ℂ) : Prop :=
  S.π *ᵥ b = 1 ∧ IsRationalPoint ℚ b ∧
  (E.jump Complex.conjAe.toRingEquiv).val *ᵥ b = b

/-- Lift in F⁰ on de Rham side. -/
def FilteredLift (a : e → ℂ) : Prop :=
  (E.dR (unit ⊥ I) S.π) *ᵥ a = 1 ∧ a ∈ E.FdR h 0

/-- A value of the difference vector. -/
def HasValue (u : n → ℂ) : Prop :=
  ∃ a b, S.FilteredLift h a ∧ S.RealLift b ∧
    S.ι *ᵥ u = (E.P⁻¹).val *ᵥ a - b

end UnitSequence
end OAI.NumberTheory.Transcendence.Groups.RSys
