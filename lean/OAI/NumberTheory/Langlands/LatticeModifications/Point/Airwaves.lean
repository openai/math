module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Study.Lumen

/-! Background obligations for antennas. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

variable {F : Type} [Field F] [NumberField F]
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {S : FieldSetup F} {B : Backdrop}

structure Airwaves
    (good : ∀ {I} (o : Beacon B I), S.Scope o.p → Prop) : Prop where
  income {I} {o : Beacon B I} {l} : good o l → o.Income l
  ranks {I} {o : Beacon B I} {l} : good o l → ∀ i, (o.vox i).RankLaw
  sub {I} {o : Beacon B I} {l} : good o l → ∀ s : Study l I, s.Subsidized o
  traffic : Traffic good

end OAI.NumberTheory.Langlands.LatticeModifications.Point