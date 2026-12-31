module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Vital
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
import OAI.NumberTheory.Langlands.LatticeModifications.VitalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.BoxesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw.CyclonesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.UpwindClosure

/-!
# Vital for all strong scopes
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes}

universe u

theorem Closure.vital [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{u}]
    {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
    (rig : f.Rigorous) (sw : f.SweepLaw.{u}) (hs : S.Strong p) (l : S.Scope p) :
    f.Vital.{u} l := by
  obtain ⟨tent,b⟩ := rig.boxLaw sw l
  have := vitalAPI.{u}
  intro _ _ _ _
  exact VitalAPI.vital rig (tent := tent) (T := maker) (by intro _ _; exact b)
    (by intro _; exact sw.cyclones l) (by intro _ _; exact Closure.upwind hs l)

end OAI.NumberTheory.Langlands.LatticeModifications
