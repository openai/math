module
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.SoloBox

/-!
# Shared counter, separate appointments

For seeking actual agreement between two stationary donor appointments
for a pair. Even asking about a single donor one gets genuine passage of
masks to the horizontal seat; here we will ask for *common* acquisitions
between two eligible drivers, with one station duty. Keep the degree card
and cradle driver-local; require common speed and threshold.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Storm
open ArithmeticIntersections Arith LatticeModifications Supply Emission ArithmeticShtukas Gig Choreo Cuisine Tide Stereo Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {D : Daylight S} {a : S.QuakeShape}

structure Counter (W : Palace S) where
  seat : Solo.Seat W
  face : Face
  ask : seat.script.Request
  sched : Schedule S.clock
  pair : Twin
  left : pair.fx
  right : pair.fy
  w : S.clock.Panel → ℝ
  j : ℚ
  hi : ℝ

open Clearance Latitude in
structure Rider (c : Counter W) (a : S.QuakeShape) extends Solo.Donor W where
  turn : c.seat.sys.Emb toDonor.out.sys
  offset : S.Leg → ℝ
  n : Anchor.Cradle toDonor.l a
  D : Domain S.clock
  card : TariffCard

variable {I : Type} {U : UFrame I}

abbrev Counter.high (c : Counter W) : Strait c.pair := ⟨c.left.val.2,c.right.val.2,c.hi * c.j⟩

abbrev Counter.seated (c : Counter W) (d : Deck U) (m : (c.seat.script.theme I).Records) :
    Gig.Seat W c.seat.sys U :=
  ⟨c.seat.dress,d,m,c.face,fun _ => c.ask,fun _ => c.sched⟩

namespace Rider

variable {c : Counter W} (r : Rider c a)

abbrev stay : Solo.Stay W :=
  ⟨r.toDonor,c.seat,r.turn,c.face,c.ask,c.sched,r.offset⟩

abbrev tune : Tune r.l a :=
  ⟨c.pair,c.left,c.right,r.n,c.w,r.D,r.card,c.hi⟩

abbrev Place := Terrain r.l fun _ => a

variable [VelocityKit.{0}]

abbrev Scene (t : r.Place) := r.stay.Scene t r.tune c.j

end Rider

variable (P : Solo.Stay W) (θ : Tune P.l a) (j : ℚ)

abbrev counter : Counter W :=
  ⟨P.seat,P.face,P.ask,P.sched,θ.pair,θ.left,θ.right,θ.w,j,θ.hi⟩

abbrev rider : Rider (counter P θ j) a :=
  ⟨P.toDonor,P.turn,P.offset,θ.n,θ.D,θ.card⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Storm
