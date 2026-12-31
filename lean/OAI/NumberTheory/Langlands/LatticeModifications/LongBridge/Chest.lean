module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Cabin
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Vault
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Slot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ports

/-! Cash and aperture bill for a single packet.

This interface is local to the packet. In particular the objects
and maps are independent of path indices and the annual spectrum. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT

variable {I : Type} {B : Machine I} {p : Lamps B}
variable {a b : Batch B.N}
variable [Serre.Available.{0}]

variable {A : Type}
variable {U : UFrame I} {d : WheelDial U p}

abbrev lamp (U : UFrame I) (p : Lamps B) := light U (bulbs p)

structure Chest (A : Type) (d : WheelDial U p) (a : Batch B.N) where
  vault : Vault p
  cabin : Cabin A d (wire U p a)

namespace Chest

variable (x : Chest A d a)

abbrev prism := x.cabin.prism

abbrev cash := x.vault.cash U a

/-- Source of contributions, through the full `W` window. -/
abbrev sourceD := win d.W x.prism.M.model
abbrev source := d.ι x.sourceD

/-- Projection onto the source layer. -/
abbrev slot : Mor x.prism.m.obj x.source :=
  d.slot (BL.layer x.prism.M _)

abbrev spine : Mor x.prism.m.obj (wire U p a) :=
  x.prism.m.incl ≫ₐ x.cabin.icon

structure Live : Prop extends x.prism.Built where
  stable : x.cabin.Stable (x.vault.cut U a false) (x.vault.cut U a true)

/-- Recognition of actual cash as the `W` window, via its quotient map. -/
structure Seal where
  good : (x.vault.ports a).Good U
  iso : IsoA x.source (lamp U p x.cash)
  fits (r : El x.prism.m.obj) : good.sq.has (x.spine r) (iso.hom (x.slot r))

variable [GeneralizedBooleanAlgebra A] (Ω : A) (j : ℚ)

abbrev targetD : d.D := win d.W (x.prism.film.delta Ω j).obj

abbrev target : (wheel U p).world := d.ι (x.targetD Ω j)

/-- Masked contribution of the source to the aperture object, in the short category. -/
abbrev legD (m : A) : Mor x.sourceD (x.targetD Ω j) :=
  (win d.W).map ((x.prism.film.delta Ω j).β m)

abbrev leg (m : A) : Mor x.source (x.target Ω j) :=
  d.ι.map (x.legD Ω j m)

/-- Match with a given nominal amber bill. -/
structure Witness (D : DeltaData A x.cash) extends Seal x where
  beam : IsoA (x.target Ω j) (lamp U p D.obj)
  square (m : A) :
    x.leg Ω j m ≫ₐ beam.hom = iso.hom ≫ₐ (lamp U p).map (D.β m)

def bill : DeltaData A x.cash :=
  Classical.epsilon fun D => Nonempty (x.Witness Ω j D)

abbrev delta := (x.bill Ω j).obj
abbrev beta (m : A) : Mor x.cash (x.delta Ω j) := (x.bill Ω j).β m

abbrev Receipt := x.Witness Ω j (x.bill Ω j)

end Chest

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
