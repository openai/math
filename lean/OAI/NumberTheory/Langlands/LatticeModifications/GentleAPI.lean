module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Gentle

/-!
The gentle-contact law in one fixed scalar realization.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

class GentleAPI : Prop where
  gentle {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
      {I : Type} {U : UFrame I} {r : Station I l y} {A : Badges}
      [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
      {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C} {f : Fleet R p}
      (rig : f.Rigorous) (has : f.has D) (q : Gears) (valid : r.Valid U A) :
      r.Gentle U A (r.capsule (C := fun _ => C) (fun _ => D) q ⊤ A)

end OAI.NumberTheory.Langlands.LatticeModifications
