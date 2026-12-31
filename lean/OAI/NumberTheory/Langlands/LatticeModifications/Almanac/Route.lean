module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Placard
public import OAI.NumberTheory.Langlands.LatticeModifications.AnchorStage
import OAI.NumberTheory.Langlands.LatticeModifications.TerrainPostmark
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Routes

Epoch display of a shipment by a fixed pair of badge words.
`Registered` characterizes an epoch dispensing the unary
receipts with the appropriate point service. We introduce here
only conditions at this single epoch: no uniformity on bounds
or reserves.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Anchor Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}

@[ext] structure Route (I : Type) where
  X : Badges
  Y : Badges
  A : Badges
  zoom : I → Badge → ℕ

namespace Route
variable {I J : Type} (r : Route I)

abbrev shipment (i : I) : Shipment :=
  ⟨r.X.withZoom (r.zoom i), r.Y.withZoom (r.zoom i), r.A.withZoom (r.zoom i)⟩

abbrev reindex (g : J → I) : Route J :=
  { r with zoom := r.zoom ∘ g }

lemma sound (h : CatWords r.X r.Y r.A) (i) : (r.shipment i).Sound :=
  h.asZoom _

abbrev land {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    (T : I → Terrain l y) (t : Terrain l y) := Terrain.land T t r.zoom

end Route

open Classical in
def changeWord (C : Sigils → Type*) [∀ w, Bot (C w)]
    (target : Sigils) {src : Sigils} (x : C src) : C target :=
  if h : src = target then h ▸ x else ⊥

lemma changeWord_self (C : Sigils → Type*) [∀ w, Bot (C w)]
    (src) (x : C src) : changeWord C src x = x := by simp [changeWord]


lemma changeWord_again (C : Sigils → Type*) [∀ w, Bot (C w)]
    {u v} (h : u = v) (x : C u) : changeWord C u (changeWord C v x) = x := by
  subst v
  rw [changeWord_self, changeWord_self]

lemma gap_changeWord (C : Sigils → Type*) [∀ w, Lattice (C w)] [∀ w, OrderBot (C w)]
    [∀ w, Ranked (C w)] {u v} (h : u = v) (x y : C u) :
    gap (changeWord C v x) (changeWord C v y) = gap x y := by
  subst v
  rw [changeWord_self, changeWord_self]

variable [GenericKit.{0}]

abbrev redirect (o : Outpost B) (S : FieldSetup F) (target : Sigils) {src : Sigils}
    (x : o.Cuts S src) := changeWord (o.Cuts S) target x

lemma redirect_actual (o : Outpost B) {s t : Shipment} (e : s = t)
    (x : o.Cuts S s.x) (y : o.Cuts S s.y) :
    t.actual S o (redirect o S _ x) (redirect o S _ y) =
      redirect o S t.w (s.actual S o x y) := by
  subst t; simp [redirect, changeWord_self]

variable [VelocityKit.{0}]

abbrev stage (o : Outpost B) (I : Type) : Stage B.rates o.p I where
  C _ := o.C
  D _ := o.vox
  gears := B.gears

namespace Route

variable {I : Type}
  (r : Route I) (o : Outpost B)
  {l : S.Scope o.p} {y : ℕ → S.QuakeShape} (T : I → Terrain l y) (t : Terrain l y)

abbrev cap (A : Badges) := (stage o I).cap (r.land T t) A

abbrev lease (A : Badges) {x} (f : Fleck (venues T) x) :=
  (stage o I).lease (r.land T t) A f

lemma cap_unit (A : Badges) (i) :
    (r.cap o T t A).unit i = (T i).unit B.gears (A.withZoom (r.zoom i)) := by
  rw [Terrain.unit_withZoom]
  exact Reserve.top_unit ..

open scoped Ac
lemma rect (h : CatWords r.X r.Y r.A)
    (u : ∀ i, o.Cuts S (r.shipment i).x) (v : ∀ i, o.Cuts S (r.shipment i).y) (i) :
    (stage o I).rect (r.land T t) h u v i =
      (r.shipment i).actual S o (u i) (v i) := by
  let X := B.Addr S (r.shipment i).x
  let Y := B.Addr S (r.shipment i).y
  let e := (r.land T t).joinLab B.rates ⊤ h i
  unfold Shipment.actual Shipment.freight Shipment.load
  rw [Shipment.mul_eq B S _ (r.sound h i)]
  change o.rep.fiber.sub.act e (o.rep.fiber.sub.mul (u i) (v i)) =
    o.sys.map ((B.rep.tensIso X Y).hom ≫ₐ (B.rep.gate e).hom) (o.sys.ten.rect (u i) (v i))
  erw [← o.parcel_eq, PP.map_seq]
  rfl

end Route

variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type}
variable {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
variable {t : Terrain l (fun _ => a)}

namespace Placard

variable (P : Placard o b T s) (r : Route I)

def printX (f : Fleck (venues T) b.x) (u : ℝ) (i : I) :
    o.Cuts S (r.X.withZoom (r.zoom i)) :=
  redirect o S _ (P.x i (f.center i) f.blot u)

def printZ (f : Fleck (venues T) b.z) (u : ℝ) (i : I) :
    o.Cuts S (r.Y.withZoom (r.zoom i)) :=
  redirect o S _ (P.z i (f.center i) f.blot u)

def printer (t : Terrain l (fun _ => a)) : Printer b (stage o I) (r.land T t) r.X r.Y where
  x := P.printX r
  z := P.printZ r

lemma receipt_eq (e : Partition b.x b.z r.X r.Y r.A)
    {i : I} (hi : r.shipment i = s i)
    (p : Portico S) (q : Fare) (c : b.Centers (venues T)) :
    (P.printer r t).receipt e p q c i =
      redirect o S (r.shipment i).w (P.receipt i p q (c i)) := by
  unfold Printer.receipt
  erw [r.rect]
  exact redirect_actual o hi.symm _ _

variable [Serre.Available.{0}]

structure Registered (U : UFrame I) (r : Route I) (t : Terrain l (fun _ => a)) : Prop where
  part : Partition b.x b.z r.X r.Y r.A
  route : r.shipment =ᶠ[U.f] s
  valid : (r.land T t).Valid U r.A
  same : ∀ᶠ i in U.f, b.Same (T i).venue
  left (f : Fleck (venues T) b.x) : f.FirstLight U b.root → f.blot.w = b.w →
    (r.lease o T t r.X f).Issues U b.j (P.printX r f)
  right (f : Fleck (venues T) b.z) : f.FirstLight U b.root → f.blot.w = b.w →
    (r.lease o T t r.Y f).Issues U b.j (P.printZ r f)

namespace Registered
variable {P r} {U : UFrame I} (h : P.Registered U r t)
include h


lemma issues : (P.printer r t).Issues U :=
  ⟨h.same, h.left, h.right⟩

lemma sound : ∀ᶠ i in U.f, (s i).Sound := by
  filter_upwards [h.route] with i hi
  rw [← hi]; exact r.sound h.part.cat i

end Registered

end Placard

end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
