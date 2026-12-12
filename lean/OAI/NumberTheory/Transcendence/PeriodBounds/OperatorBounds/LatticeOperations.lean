module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.AmbientSpaces
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.BasisChange

/-!
# Basic operations on the ambient lattice

Joint archimedean/nonarchimedean interface to
Schanuel.Presentation and PadicSchanuel.Lattices, adapted from Lat, HasCellAction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Filter Topology

variable {ι : Type}

namespace AmbientLattice

variable {C : PriceSystem ι} {d e : Bulk ι} {X Y : Frame ι}

@[implicit_reducible] def Arrow : AmbientLattice C d X → AmbientLattice C d Y → Mats Y X → Prop :=
  PriceSystem.split C (fun _ _ _ => Lat.Arrow) (fun _ _ _ _ => ValuedLattice.Arrow)

@[implicit_reducible] def sum : AmbientLattice C d X → AmbientLattice C d Y → AmbientLattice C d (X.sum Y) :=
  PriceSystem.split C (fun _ _ _ => Lat.sum) (fun _ _ _ _ => ValuedLattice.sum)

@[implicit_reducible] def rescale : AmbientLattice C d X → C.Fits d e → AmbientLattice C e X :=
  PriceSystem.split C (fun _ _ _ => Lat.rescale) (fun _ _ _ _ => ValuedLattice.rescale)

@[implicit_reducible]
def push : AmbientLattice C d X → (Y : Frame ι) → (M : Mats Y X) → (∀ i, Surj (M i)) → AmbientLattice C d Y :=
  PriceSystem.split C (fun _ _ _ => Lat.push) (fun _ _ _ _ => ValuedLattice.push)

@[implicit_reducible]
def pull : AmbientLattice C d Y → (X : Frame ι) → (M : Mats Y X) → (∀ i, Inj (M i)) → AmbientLattice C d X :=
  PriceSystem.split C (fun _ _ _ => Lat.pull) (fun _ _ _ _ => ValuedLattice.pull)

def merge (x : AmbientLattice C d X) (y : AmbientLattice C d Y) (M : Mats Y X) : AmbientLattice C d Y :=
  (x.sum y).push Y _ (fun i => Surj.codiag (M i))

def guardAlong (x : AmbientLattice C d X) (y : AmbientLattice C d Y) (M : Mats Y X) : AmbientLattice C d X :=
  (x.sum y).pull X _ (fun i => Inj.graph (M i))

end AmbientLattice

namespace Twist

variable (C : PriceSystem ι) {X Y : Safe C.mood}

/-- Isomorphism action on the ambient ledger. -/
def move (g : Twist X Y) (x : Ground C X) : Ground C Y :=
  (x.rescale (Pace.fits_of_eq g.bulk_eq)).push _ g.mat g.surj

/-- This isomorphism acts on the origin component. -/
def Active [Hot] (g : Twist X Y) : Prop :=
  Same (zeroPt C Y) (g.move C (zeroPt C X))

end Twist

end OAI.NumberTheory.Transcendence.PeriodBounds
