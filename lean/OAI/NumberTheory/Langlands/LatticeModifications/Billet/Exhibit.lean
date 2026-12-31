module

public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup.Low
public import OAI.NumberTheory.Langlands.LatticeModifications.Locker.Plain
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Shoreline

/-!
The exact geometry and market for an array of comparisons.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Billet

open ArithmeticIntersections Arith Supply Wall Filigree Solo Moray
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S} {R : Type}

variable (L : Lineup W R)

abbrev Lineup.Seal := { m : Mosaic (L.a.profile false).word // 0 < m.dim }

abbrev Lineup.center (m : L.Seal) (d : R) :
    ((L.g d).shape (L.g d).base).Center := ⟨(), fun _ => rfl, m.val, m.property⟩

structure Exhibit (m : L.Seal) where
  A : Type
  [ring : CommRing A]
  s : (L.a.profile false).Chart m.val A
  market : Set (MGL.AutoSpace S.n F)
  map (d : R) : A →+* (L.donor d).l.field.W
  mask (d : R) : (L.center m d).Masks (L.donor d).l.field.W
  request (d : R) : Locker.Request (L.center m d)

namespace Exhibit

attribute [instance] ring

variable {L} {m} (e : Exhibit L m)

abbrev window (d) :=
  (L.center m d).showplace (stage (L.g d)) _ (fun _ => rfl) e.s (e.map d) (e.mask d)

structure Good : Prop where
  tides : FieldSetup.Tides e.market
  proper : e.s.Proper
  window (d) (b : (e.request d).Package) (Y) :
    ((e.request d).salon b Y).W = e.window d

abbrev point (x : e.s.I → ℤ) : L.Pose :=
  fun d => (L.center m d).face (stage (L.g d)) _ (fun _ => rfl) e.s (e.map d) (e.mask d)
    (fun i => x i) ()

def Bright (h : Face) (X : Col → S.clock.Color) : Prop :=
  ∀ (x : e.s.I → ℤ) y, y ∈ e.market → L.Lit h X (e.point x) y

end Exhibit
end OAI.NumberTheory.Langlands.LatticeModifications.Billet
