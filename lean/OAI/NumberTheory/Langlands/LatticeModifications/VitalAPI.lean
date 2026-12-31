module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Vital
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Maker
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Cyclones
public import OAI.NumberTheory.Langlands.LatticeModifications.Updraft

/-! # Activation of a licensed counter from weather -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

universe u

class VitalAPI : Prop where
  vital [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{u}]
    {K : LabelKit} {R : RateAtlas K}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {tent : BoxTent S} {T : Crystal.Tuning} {f : Fleet R p} :
    f.Rigorous → Fleet.Issues.{u} f l tent T → Fleet.Cyclones.{u} f l →
    l.Upwind → Fleet.Vital.{u} f l

end OAI.NumberTheory.Langlands.LatticeModifications
