module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stitch

/-!
# Comparing K in a common level (paper 4)

* `Assay`: compare two kernels on a sticker by their negatives.
* `Coat`: a common seat (through which we can make such comparisons).
* Admissibility setup: `Balcony`, `Coat.Lit`.
* Sticker eligibility with specified mass: `Tender`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris

open ArithmeticIntersections Arith Supply Emission Stereo Cuisine Tide
open Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {I : Type} {U : UFrame I}

/-- A common negative plate. Each sleeve (`Seat`) embeds here;
later we'll ask turns to factor. -/
structure Coat (A B : Seat W) where
  joint : Seat W
  left : A.sys.Emb joint.sys
  right : B.sys.Emb joint.sys

section Static

abbrev entries (A : Seat W) (I : Type) := (A.script.theme I).Records

/-- Second calendar on *exactly* this tray sequence. -/
abbrev matchTo {R T : Theme I} (m : R.Records) (n : T.Records) :
    T.Records :=
  fun i => ⟨m.tray i, n.plan i, n.scale i⟩

variable (A : Seat W)
variable (U)
variable (m : entries A I) (z : Buoy I W.bg.N.op)
variable [Reamp.{0}]

-- Annual coordinates of the assay. Definitionally Stamp's, but
-- syntactically may be read at a Seat, without a stay.

abbrev broadcast : Radio W.shop (fun _ : I => A.sys) :=
  fun i => ⟨A.tailor, (), m i, z.bag i, z.aux i⟩

abbrev Bank :=
  ∀ i, A.dress.port.sys.pred (broadcast A m z i).shot.src

abbrev imprint (x : (broadcast A m z).Domain) : Bank A m z :=
  fun i =>
    let s := (broadcast A m z i).shot
    s.port.tag (s.feed.pull (x i))

/-- Eligible at stated mass. -/
structure Tender (g : Face) (c : ℝ) : Prop where
  focal : z.toSticker.Focal (m.station U g)
  limit : Tendsto (fun i => A.year.rank (z.aux i) *
    (m.station U g).unit z.mark i) U.f (𝓝 c)

variable {A} {B : Seat W}

/-- Amplify the embedding. -/
abbrev raise (e : A.sys.Emb B.sys) : A.dress.port.sys.Emb B.dress.port.sys :=
  A.dress.direct_full.liftEmb B.dress.direct e.op

/-- The two banks match through coat coordinates. -/
def Strike (C : Coat A B) (m) (n : entries B I) (z)
    (f : Bank A m z) (g : Bank B (matchTo m n) z) : Prop :=
  Tendsto (fun i => rdist (raise C.left (f i)) (raise C.right (g i))) U.f (𝓝 0)

abbrev returns (A : Seat W) (m : entries A I) (z : Buoy I W.bg.N.op) : Table I :=
  (broadcast A m z).table U

variable [Serre.Available.{0}]

/-- Agreement through annual negatives. -/
def Assay (C : Coat A B) (m) (n : entries B I) (z)
    (k : (returns U A m z).Result) (l : (returns U B (matchTo m n) z).Result) : Prop :=
  ∃ x y,
    (returns U A m z).vote x = k ∧
    (returns U B (matchTo m n) z).vote y = l ∧
    Strike U C m n z (imprint _ _ _ x) (imprint _ _ _ y)

end Static

/-- A second observation post at the same donor. -/
structure Balcony (P : Stay W) where
  seat : Seat W
  turn : seat.sys.Emb P.out.sys
  face : Face
  ask : seat.script.Request
  sched : Schedule S.clock
  offset : S.Leg → ℝ

variable {P : Stay W}

abbrev Balcony.stay (J : Balcony P) : Stay W :=
  { J with toDonor := P.toDonor }

abbrev Balcony.flip (J : Balcony P) : Balcony J.stay :=
  { P with }

/-- Sector illumination of the coat (the arms land correctly). -/
def Coat.Lit (J : Balcony P) (C : Coat P.seat J.seat) : Prop :=
  ∃ e : C.joint.sys.Emb P.out.sys,
    e.comp C.left = P.turn ∧ e.comp C.right = J.turn

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris
