module

public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Exhibit
public import OAI.NumberTheory.Langlands.LatticeModifications.Spangle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Enact

/-!
Bases for joint salon windows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Billet

open ArithmeticIntersections Arith Supply Wall Filigree Solo Moray
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {W : Palace S} {R : Type}

namespace Lineup

variable (L : Lineup W R) (m : L.Seal)

section Bare

variable {A : Type} [CommRing A]
  (s : (L.a.profile false).Chart m.val A)
  (market : Set (MGL.AutoSpace S.n F))
  (map : ∀ d, A →+* (L.donor d).l.field.W)
  (mask : ∀ d, (L.center m d).Masks (L.donor d).l.field.W)
  (noAux : ∀ d, ((L.g d).shape (L.g d).base).NoAux)

/-- Bare chronicle request at a common chart. -/
abbrev bare : Exhibit L m where
  A := A
  s := s
  market := market
  map := map
  mask := mask
  request d := .bare (noAux d)

theorem good_bare (proper : s.Proper) (full : s.Full) (tides : FieldSetup.Tides market) :
    (L.bare m s market map mask noAux).Good where
  tides := tides
  proper := proper
  window d _ _ := funext fun r => ((L.center m d).showplace_full (stage (L.g d)) _
    (fun _ => rfl) s (map d) (mask d) full r).symm

end Bare

section Marker

variable {A : Type} [CommRing A]
  (z : (L.a.profile false).Marker m.val A)
  (s : (L.a.profile false).Chart m.val A)
  (market : Set (MGL.AutoSpace S.n F))
  (f : ∀ d, A →+* WittVector (L.donor d).p.val (L.donor d).l.ground.k)
  (q : ∀ d, (L.center m d).Ink)

/-- Marker creation request at a common chart, integral at each donor.
    For authentication users should require a fitted marker and suitable
    graph coefficients; here these are free: Good tests only window
    geometry. -/
abbrev marker : Exhibit L m where
  A := A
  s := s
  market := market
  map d := (Locker.paint (L.donor d).l.field).comp (f d)
  mask _ := 1
  request d := .marker (z.baseChange (f d)) (s.baseChange (f d)) (q d)

theorem good_marker (proper : s.Proper) (tides : FieldSetup.Tides market) :
    (L.marker m z s market f q).Good where
  tides := tides
  proper := proper
  window d _ _ := (L.center m d).showplace_baseChange (stage (L.g d)) _
    (fun _ => rfl) s (f d) (Locker.paint (L.donor d).l.field) 1

end Marker

end Lineup

end OAI.NumberTheory.Langlands.LatticeModifications.Billet
