module

public import OAI.NumberTheory.Langlands.Pendulum
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Dish.Ash
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Aboard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Venue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Adders
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Porch

/-!
# The room of an EP packet

Each reader can be shown in a common ambient room. In an EP year the
common room is the Hall. We assemble these rooms
using absolute lengths at the sleeve width, and *first* show the
D images in this room (even before calling for an actual matched cloud).
Here we set notation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Supply
open scoped Ac

variable {I : Type} {M : Machine I} {D : Type}

namespace Office
variable (o : Office M D)

/-- Raw word quote. No yaw means the outer range; i.e., all fees cleared. -/
def quoteWord (d : Option D) (b : Bool) (i : I) (A : Tokens) :
    (o.lamp i).Cut (M.V i A) :=
  match d with
  | none => if b then ⊥ else ⊤
  | some y => (o.duo.cut y b).signed i A (file M i A)

/-- Staked word quote. -/
def quoteAtom (d : Option D) (b : Bool) (i : I) (z : Atom (M.N i) Grade) :
    (o.lamp i).Cut (M.base i z) :=
  match d with
  | none => if b then ⊥ else ⊤
  | some y => (o.duo.cut y b).atom i z (file M i (word z))

/-- Packet quote. -/
def quotePacket (d : Option D) (b : Bool) (i : I) (p : Pkt (M.N i) Grade) :
    (o.lamp i).Cut (M.wire i p) :=
  match d with
  | none => if b then ⊥ else ⊤
  | some y => (o.duo.cut y b).packet i p (fun j => file M i (word (p.term j)))

end Office
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}

variable (a)

/-- D-zone strips for packets. This is for the gear (no charge yaw). -/
def tusk (p : Batch a.engine.N) :
    Coat.Strip (a.j.eyes t) (a.j.ridgeAir t U) :=
  fun i => (a.kiosk.store i).packet _ (p i)

abbrev DAtom (i : I) := Atom (a.engine.N i) Grade
abbrev DPacket (i : I) := Pkt (a.engine.N i) Grade

variable {a}

namespace Trail
variable (c : a.Trail)

abbrev foam (i : I) : Yard.Fleet := (c.twins i).fleet

/-- Pose of a Trail. -/
abbrev showpiece := x.pose a.v c.policy

abbrev furnace := c.showpiece.air a.j U
abbrev firing := c.showpiece.reel a.j U a.rd

section Year
variable (i : I)

abbrev loft (p : a.DPacket i) : (c.showpiece.heart a.j i).C :=
  (c.foam i).Hall (a.j.level i) p

abbrev ash (p : a.DPacket i) :=
  (c.foam i).table (a.j.level i) p

abbrev kilnShelf (p : a.DPacket i) :=
  (c.foam i).racks (a.j.level i) p

abbrev shardRoom (z : a.DAtom i) : (c.showpiece.heart a.j i).C :=
  (c.foam i).Room (a.j.level i) z.aux z.g

abbrev chipDish (z : a.DAtom i) :=
  (c.foam i).plate (a.j.level i) z.aux z.g

end Year

section Quotes
variable (d : Option D) (b : Bool) (i : I)

/-- Annual room determination from the D quote. -/
def glazeD (p : a.DPacket i) : Sb (c.loft i p) :=
  (c.ash i p).feeD (a.office.quotePacket d b i p)

/-- Annual room determination from the actual quotes in the Echo. -/
def glazeA (p : a.DPacket i) : Sb (c.loft i p) :=
  (c.ash i p).feeA (fun j => c.office.quotePacket d b ⟨i,j⟩ ((c.foam i).pA p j))

def crumbD (z : a.DAtom i) : Sb (c.shardRoom i z) :=
  (c.chipDish i z).feeD (a.office.quoteAtom d b i z)

def crumbA (z : a.DAtom i) : Sb (c.shardRoom i z) :=
  (c.chipDish i z).feeA (fun j => c.office.quoteAtom d b ⟨i,j⟩
    { aux := (c.foam i).each z.aux j, g := z.g })

def moteD (A : Tokens) :=
  (c.foam i).priceD (a.j.level i) (deg A) (a.office.quoteWord d b i A)

def moteA (A : Tokens) :=
  (c.foam i).priceA (a.j.level i) (deg A) (fun j => c.office.quoteWord d b ⟨i,j⟩ A)
end Quotes

/-- Actual packets from D packets. -/
def parrot (p : Batch a.engine.N) : Batch c.engine.N :=
  fun i => (c.foam i.1).pA (p i.1) i.2

/-- Common room as an object in the EP air. -/
abbrev kiln (p : Batch a.engine.N) :=
  c.furnace.obj fun i => c.loft i (p i)

section Read
/-- Gear, specialized in the EP air. -/
abbrev bisque (p : Batch a.engine.N) :=
  c.firing.read (a.tusk p)

/-- Gear window in the room. -/
def heartwood (p : Batch a.engine.N) : Sq (c.kiln p) (c.bisque p) :=
  c.firing.q (a.tusk p)

/-- Left reader embedded in the EP air. -/
abbrev displayCase : AF c.left.heart.C c.furnace.plan.cat :=
  a.kiosk.turnsIncl c.firing

/-- Charged window in the room. -/
def mulberry (x : Sheet a.engine.N D) :
    Sq (c.kiln x.box) (c.displayCase (c.left.obj x)) :=
  c.firing.q (a.kiosk.strip x)

end Read

abbrev cistern := ridge (x.burst U) c.office.ink

/-- Actual evaluated gear. -/
abbrev nacre (p : Batch c.engine.N) :=
  c.cistern.obj (c.office.obj p)

def nacreMap {p q : Batch c.engine.N} (g : MX c.engine p q) :
    Mor (c.nacre p) (c.nacre q) :=
  c.cistern.plan.map _ _ (c.office.map g)

variable {p q : Batch a.engine.N}

abbrev Scripts (p q : Batch a.engine.N) :=
  ∀ i, (c.foam i).EMat (a.j.level i) (p i) (q i)

/-- Operator in the common room, from an annual lift. -/
def turntable (g : c.Scripts p q) : Mor (c.kiln p) (c.kiln q) :=
  c.furnace.plan.map _ _ (fun i => (c.foam i).action _ (g i))

def Scripted (f : MX a.engine p q) (g : c.Scripts p q) : Prop :=
  ∀ᶠ i in U.f, (c.foam i).LiftDM (a.j.level i) (f.val i ()) (g i)
end Trail

variable (a)

def tuskMap {p q : Batch a.engine.N} (f : MX a.engine p q) :
    Mor (a.tusk p).obj (a.tusk q).obj :=
  (a.j.ridgeAir t U).plan.map _ _ (a.office.map f)

variable {a}

def Trail.bisqueMap (c : a.Trail) {p q : Batch a.engine.N} (f : MX a.engine p q) :
    Mor (c.bisque p) (c.bisque q) :=
  c.firing.map (a.tusk p) (a.tusk q) (a.tuskMap f)


abbrev dumbwaiter (a : Arena x t s U f D ι) :=
  (a.j.ridgeAir t U).meter fun i => (a.office.lamp i).τ

namespace Trail
variable (c : a.Trail)

abbrev dumbwaiterA := c.cistern.meter fun i => (c.office.lamp i).τ

abbrev stair (i : I) :=
  c.showpiece.lens.A.scalar (a.j.level i) (Cloud.normalize (x.W₀ i))

abbrev dumbwaiterE := c.furnace.meter c.stair
end Trail

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
