module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Hostess
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Chalet

/-! Canonical shore for hot and cold service. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna

open Supply MGL
variable [GenericKit.{0}] {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {B : Backdrop} {hub : Col} {f : Face} {t : Tuner}
    (a : Antenna S B hub f t) [VelocityKit.{0}]

abbrev chalet : a.Chalet where
  shore := a.s.shore
  cove := a.s.cove
  foot := a.s.blot.foot a.l
  snow T _D P d := a.s.U.sees (P.snow T d)

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna

