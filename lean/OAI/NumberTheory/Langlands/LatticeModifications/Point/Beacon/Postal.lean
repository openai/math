module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Morn
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainWax
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting

/-!
# Settlement law

The settlement clause of a Treaty, with moving outposts.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon

open Terrain

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {I : Type}

def Settles (o : Beacon B I) (l : S.Scope o.p) (D : Daylight S) : Prop :=
  ∀ {U : UFrame I} {y} {T : I → Terrain l y} {v z} {A : Badges} {j}
    {f : Fleck (fun i => (T i).venue) j} {a},
    Fits A.face v → D.Morn U T v z A f a →
    ∃ hc : (o.cap T v z A).Valid U, (o.lease T v z A f).Settled hc a

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon
