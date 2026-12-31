module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Look
public import OAI.NumberTheory.Langlands.CoutureCourse
public import OAI.NumberTheory.Langlands.LatticeModifications.VendorTicket
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Hitch

/-!
# The horizontal move

From a horizontal look (no width) to a family of looks, all movement
syntax is uniform in

* the destination family (widths at an actual venue, or again
  horizontal);
* a family of *physical specializations*, the route;
* the frame viewing this family.

This file fixes that syntax. No approval of all such moves is implied.
The move has a geometric side (motion of the physical ribbon system).
That side feeds the reel, hence what happens on passive cuts and
campaigns. And it has an active side: Tracks on the course wind is
distance convergence along the *amplified* route. In a valid ticket,
that's exactly a lens predicate on the active wires.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway

open WireSys Emission Filter Rush

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X Y Z : WireSys B.N} [Reamp.{0}]
variable {I J K : Type} {U : UFrame I} {V : UFrame J} {Z' : UFrame K}
variable (h : Hallway M g) (d : RankDress X.op M)

section Angle

variable (w : J → Look M Y) (p : J → X.Spec Y)

/-- Move at an angle: always the course of this physical route.
In particular reel given by its `facet`. -/
abbrev tour (V : UFrame J) (w : J → Look M Y) (p : J → X.Spec Y) :=
  d.course h.seed h.test h.shop V (fun j => (w j).y) (fun j => (w j).v)
    (fun j => (w j).shine) p

/-- The physical cut reel is determined by the route alone.
The active wind track relation is also determined by the route, by
lifting along the source amplification (stored in `d`). -/
theorem tour_tracks {A} {x : d.port.sys.pred A} {y : ∀ j, (w j).sys.pred A} :
    (h.tour d V w p).wind.Tracks A x y ↔
      (facet V (fun j => (w j).leg d (p j))).rel x y :=
  d.course_tracks ..

variable [Serre.Available.{0}]

/-- The move's coil. -/
def coil (V : UFrame J) (w : J → Look M Y) (p : J → X.Spec Y) :
    Coil (h.year (h.look d)) V (h.years w) :=
  (h.tour d V w p).coil V

/-- Angle credentials (at a crystal-specializable angle): the tour is open, in particular licensed,
and the chosen coinage did print, so the admitted records come
with tickets. -/
structure Baked (V : UFrame J) (w : J → Look M Y) (p : J → X.Spec Y) : Prop where
  crystal : Crystal V (fun j => (w j).special.comp (p j).op)
  permit : (h.tour d V w p).Permit V
  warm : (h.tour d V w p).Open V
  printed : (h.tour d V w p).Printed V

end Angle

variable [Serre.Available.{0}]

/-- Era of moves. -/
def shift (b : U.Branch V) (w : J → Look M Y) (p : Route I J X Y) :
    Shift (h.years (fun _ => h.look d)) b (h.years w) :=
  ⟨fun i => h.coil d (b.over i) w (p i)⟩

/-- Baked in the era. -/
def Done (b : U.Branch V) (w : J → Look M Y) (p : Route I J X Y) : Prop :=
  ∀ᶠ i in U.f, h.Baked d (b.over i) w (p i)

/-- Crossing to width-indexed looks. Its shift is the shift above.
Reel is width-independent! -/
def hitch {A : Type*} (w : ℝ → Look M Y) (go : A → X.Spec Y) :
    Hitch A (h.year (h.look d)) (fun r => h.year (w r)) where
  reel V p := Tender.reel S (facet V (go ∘ p))
  day V p r := (h.tour d V (w ∘ r) (go ∘ p)).day V

/-- Static absolute hitch. -/
abbrev visit (w : ℝ → Look M Y) (e : X.Emb Y) :=
  h.hitch d w (fun _ : Unit => e.spec)

end OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway
