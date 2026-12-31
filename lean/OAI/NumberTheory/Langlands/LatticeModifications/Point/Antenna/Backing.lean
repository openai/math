module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Projector
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.Lockstep

/-! Adapter for projector APIs (without proof closures). -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna
open Terrain Supply

theorem backed {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
    [GenericKit.{0}] [VelocityKit.{0}] {a : Antenna S B b f t}
    (h : a.o.Lockstep a.l) : a.Backed :=
  ⟨h.fleet, h.tuner.trans a.tuned, h.rigorous, fun i => (h.member i).has⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna
