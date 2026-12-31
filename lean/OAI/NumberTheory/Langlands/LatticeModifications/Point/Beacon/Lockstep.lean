module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon
public import OAI.CategoryTheory.Langlands.WindowTensor
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution

/-! Physical-law assumptions for one antenna. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon

open CategoryTheory.Langlands

open scoped Ac

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] {B : Backdrop}
    {S : FieldSetup F} {I : Type} (o : Beacon B I)

abbrev tenorino (i) : Vocalist B.rates o.p (o.C i) :=
  ⟨o.tuner, o.geo i, o.choir i, (o.out i).rep, o.vocal i⟩

structure Lockstep [VelocityKit.{0}] (l : S.Scope o.p) where
  [star : ∀ i, StarTensor (o.C i)]
  [window : ∀ i, WindowTensor (o.C i)]
  strong : S.Strong o.p
  hd : 0 < S.clock.totalDim
  fleet : Fleet B.rates o.p
  gears : fleet.gears S.chassis = B.gears
  tuner : fleet.tuner = o.tuner
  rigorous : fleet.Rigorous
  sweep : fleet.SweepLaw.{0}
  member (i) : fleet.Member (o.tenorino i)

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon
