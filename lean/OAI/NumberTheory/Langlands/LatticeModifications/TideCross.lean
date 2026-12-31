module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Buoy
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Dawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Calendar

/-!
# Lens crossing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

open Projector
variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {I J Z : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U} {P : Projector x y b}

def Backs (wide : Qty → Prop) (ink : Inlay x Z)
    (r : Recipe x.U x.v.lamp Z) :=
  ∀ t : Buoy I K, t.Valid x → wide t.fare →
    ∀ z, ink.k t z = r.k t.fare (t.batch x) z

/-- Comparison on lens strips. At every paid width, on Swells.
This is always comparison of cut subobjects in `Flash`'s common heart. -/
def Cross (h : P.Plugged) (wide : Qty → Prop) (r : Recipe x.U x.v.lamp Z)
    (r' : Recipe y.U y.v.lamp Z) :=
  ∀ {u : P.Band} {a a' q w m c} (s : Strip u a a'), wide q →
    Swell x.M x.hedge.st q a w m c → ∀ (ha : Holds x a) z,
      Paints h.flash.left (Flash.right b y.H) ((s.place h).total ha)
        (r.k q a z) (r'.k q a' z)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open PIT Supply

variable {K : Ac.{0}} [Tensor K]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T}
variable {U : UFrame I} {V : UFrame J} {b : U.Branch V}

/-- Definitionally the Bare lot; a spelling allowing use before cabin definitions. -/
@[instance_reducible]
def Years.harbor (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) : Lot K I where
  M := x.machine m
  v := x.viewer m
  wires i := (x i).wires
  hedge := ⟨m.station U F, x.scenery.rolesSeed, x.scenery.regionSeed, .any _⟩

variable [Serre.Available.{0}]

def Calendar.harbor (c : Calendar x b y) (F : Face) (m : S.Records) (n : T.Records) :
    Projector (x.harbor U F m) (y.harbor V F n) b :=
  ⟨c.scope m n⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
