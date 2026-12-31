module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris.Stipend
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris.Calendars
public import OAI.NumberTheory.Langlands.WireSys.Attained

/-!
# K criterion at a horizontal level

Statement (`AssayLaw`) about recognizing mask kernels at one
seat in terms of a reference measurement at a second.
Given the setting for comparison (`Balcony`, booking, etc.):

* At each eligible sticker there is a recipe kernel at the reference seat.
* Now at our seat we have a criterion for the authenticity (`Accrues`)
  of a proposed kernel: matches that reference kernel in a common seat.
* At positive mass we can even speak of **raw** cuts (reference:
  the role of the second seat). `Prompt`: there are genuine such cuts
  at the seat and they're precisely the static readings (`Impressed`)
  of that kernel.
* Thus also two raw-cut criteria for authenticity at our seat.
  Via `Frost`: comparing to the raw reference itself by the negatives.
  Under attainment, via agreement even on raw cuts (`raw_test`).

About sticker kernels in general; see Criterion.lean for
formulation on the passive slot wires.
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

open ArithmeticShtukas Choreo

variable [Reamp.{0}]

section
variable (U)
variable (A : Seat W) (m : entries A I) (z : Buoy I W.bg.N.op)

/-- Image negative of a scroll: dualize the raw cuts, append ribbon
and auxiliary, and amplify by the unit. -/
abbrev tracePlate (x : Scroll A m z.toSticker) : Bank A m z :=
  fun i =>
    let L := A.sys.op
    A.dress.direct.base
      (L.ten.cyl (z.aux i) (L.ten.cyl (W.foundry.ribbon.v _) (A.sys.toOp _ (x i))))

variable [Serre.Available.{0}]

/-- Static reading of a kernel: doesn't depend on any donor. The sequence x
of wire subspaces is identified with the kernel via their annual negatives.
We require this for *some* annual representative of k. -/
def Impressed (k : (returns U A m z).Result) (x : Scroll A m z.toSticker) : Prop :=
  ∃ v, (returns U A m z).vote v = k ∧
    Tendsto (fun i => dist (imprint A m z v i) (tracePlate A m z x i)) U.f (𝓝 0)

end

section
variable (U) [Serre.Available.{0}] {A B : Seat W}

/-- Comparing to a reference at the second seat. The dual cut y at that seat
represents the reference. Compare the user's Gear kernel to it via annual negatives.
Both images are taken at the raw domain (with auxiliaries and amplification),
through to a common seat. -/
def Frost (C : Coat A B) (m) (n : entries B I) (z)
    (k : (returns U A m z).Result) (y : Scroll B (matchTo m n) z.toSticker) : Prop :=
  ∃ v, (returns U A m z).vote v = k ∧
    Strike U C m n z (imprint _ _ _ v) (tracePlate _ _ _ y)

end

variable [VelocityKit.{0}] [Serre.Available.{0}]

section
variable (P : Stay W)
variable {a : S.QuakeShape} (t : Terrain P.l fun _ => a) (θ : Tune P.l a) (j : ℚ)

/-- There is authentic horizontal achievement and the kernel means exactly this:
its static readings are precisely the genuine achievements `Draws`. -/
structure Prompt (U : UFrame I) (m) (z) (Ω : Anchor.Plaque S)
    (k : (returns U P.seat m z).Result) : Prop where
  achieves : ∃ x, Draws P t θ j U m z.toSticker Ω x
  exact_test (x) : Draws P t θ j U m z.toSticker Ω x ↔ Impressed U P.seat m z k x

end

variable {P : Stay W}
variable (J : Balcony P) (C : Coat P.seat J.seat)
variable {a : S.QuakeShape} (t : Terrain P.l fun _ => a) (θ : Tune P.l a) (j : ℚ)

/-- Conclusion at a single appointment. At positive charge, we can even
interpret kernels on raw cuts. -/
structure License (U : UFrame I) (m) (n) (z) (c : ℝ)
    (Ω : Anchor.Plaque S) (l : (returns U J.seat (matchTo m n) z).Result) : Prop where
  agreement (k) : P.Accrues t θ j U m z Ω k ↔ Assay U C m n z k l
  frost (k) {y} : Draws J.stay t θ j U (matchTo m n) z.toSticker Ω y →
    (P.Accrues t θ j U m z Ω k ↔ Frost U C m n z k y)
  compare (x) {y} : Draws J.stay t θ j U (matchTo m n) z.toSticker Ω y →
    (Draws P t θ j U m z.toSticker Ω x ↔ Consensus U C m n z.toSticker x y)
  reads (k) {x} : Draws P t θ j U m z.toSticker Ω x →
    Impressed U P.seat m z k x → P.Accrues t θ j U m z Ω k
  right : 0 < c → Prompt J.stay t θ j U (matchTo m n) z Ω l
  left : 0 < c → P.seat.sys.Attained →
    ∀ k, P.Accrues t θ j U m z Ω k → Prompt P t θ j U m z Ω k

/-- At a pair of Era calendars, with common deck. The second calendar is
a booking; here is its contact kernel. -/
abbrev bookedValue (d : Deck U) (m : entries P.seat I) (n)
    (r : (J.stay.role d (matchTo m n)).sheets) (z) (Ω : Anchor.Plaque S) :
    (returns U J.seat (matchTo m n) z).Result :=
  (ink ((J.stay.role d (matchTo m n)).series θ.pair) r).k z Ω

/-- Comparison result uniform in all the calendars considered here; intended
for Day activation. Note in particular that the assay and impressions
do *not* depend on which meeting place/turns were used to secure the booking.
They are arithmetic conditions on the two calendar seats. -/
def AssayLaw (W : Palace S) (D : Daylight S) : Prop :=
  ∀ {I : Type} {U : UFrame I} {P : Stay W} {J : Balcony P} {C : Coat P.seat J.seat}
    {a : S.QuakeShape} {t : Terrain P.l fun _ => a} {θ : Tune P.l a} {j : ℚ} {d : Deck U}
    {m} {n} {r}
    (_ : C.Lit J)
    (_ : (P.pulp t).Fits)
    (_ : (P.pulp t).RankDeck θ.pair.face d m)
    (_ : Primed U (P.seat.dials I) (fun _ => S.clock.totalDim) θ.pair.face m)
    (_ : J.stay.Scene t θ j D)
    (_ : J.stay.Booked t θ j U d (matchTo m n) r)
    {z} {c} (_ : Tender U P.seat m z θ.pair.face c)
    (_ : (θ.high j).Wide z.fare) (Ω),
      License J C t θ j U m n z c Ω (bookedValue J θ d m n r z Ω)

variable {J C t θ j}
variable {m : entries P.seat I} {n : entries J.seat I}
  {z : Buoy I W.bg.N.op} {c : ℝ} {Ω : Anchor.Plaque S}
  {l : (returns U J.seat (matchTo m n) z).Result}

/-- Raw arithmetic test for withdrawing the kernel: match the booking
horizontally in coat coordinates, even at the level of pre-auxiliary
subspaces. No meeting place appears on the right.

Furthermore by `right` and `left` these raw subspaces themselves
achieve the foreground gift. -/
theorem raw_test (L : License J C t θ j U m n z c Ω l) (pos : 0 < c)
    (atn : P.seat.sys.Attained) (k) :
    P.Accrues t θ j U m z Ω k ↔ ∃ x y,
      Impressed U P.seat m z k x ∧ Impressed U J.seat (matchTo m n) z l y ∧
      Consensus U C m n z.toSticker x y := by
  have r := L.right pos
  constructor
  · intro h
    have a := L.left pos atn k h
    obtain ⟨x,hx⟩ := a.achieves
    obtain ⟨y,hy⟩ := r.achieves
    exact ⟨x,y,(a.exact_test x).mp hx,(r.exact_test y).mp hy,(L.compare x hy).mp hx⟩
  · rintro ⟨x,y,hx,hy,e⟩
    exact L.reads k ((L.compare x ((r.exact_test y).mpr hy)).mpr e) hx

/-- At a single booking, achievements exist at the raw seat level
and they are characterized by the recipe kernel's static reading. -/
theorem AssayLaw.prompt {D} (law : AssayLaw W D)
    (scene : P.Scene t θ j D)
    {d : Deck U} {r} (h : P.Booked t θ j U d m r)
    (offer : Tender U P.seat m z θ.pair.face c) (high : (θ.high j).Wide z.fare)
    (pos : 0 < c) (Ω : Anchor.Plaque S) :
    Prompt P t θ j U m z Ω ((ink ((P.role d m).series θ.pair) r).k z Ω) := by
  let J : Balcony P := { P with }
  let C : Coat P.seat J.seat := ⟨P.seat, .id _, .id _⟩
  have lit : C.Lit J := ⟨P.turn, P.turn.comp_id, P.turn.comp_id⟩
  exact (law (n := m) lit scene.vi.toFits h.rank h.claim.ready.xy scene h offer high Ω).right pos

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris
