module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Payer
public import OAI.NumberTheory.Langlands.LatticeModifications.Pad.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Dawn

/-!
# Yearbook bids

Padding a word to cross a threshold.
A might lose the strict test but A∪D gets it back.
Vacancy and the price-bump law admit charging back
through a raw cash position. This is at *one* station
(including one Tailor view at a time).

`debt`: charge an A score against a plate.
`tally`: charge an A∪D score in cash against the unpadded plate.
All estimates tested in the target A-price unit. In particular,
to exert `Pin.clears`, the strict payment must be tiny *in this unit*
(and the raw A score must pay closely enough in cash).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bid

open Filter Supply PIT Bursary Pad
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
    {g : Foundry B S} {s : g.Shop} {I : Type}

structure Yearbook (s : g.Shop) (I : Type) where
  W : WireSys B.N
  t : Tailor W
  v : I → t.a.View
  r : I → (B.script S W).Record

namespace Yearbook

variable (y : Yearbook s I)

abbrev script : Theme I := fun _ => B.script S y.W
abbrev records : y.script.Records := y.r
abbrev cos : Costume.Yearly g.costumer y.script := fun _ => y.t.actor s
abbrev years := y.cos.years y.v
abbrev M := y.years.machine y.records
abbrev p := y.years.lamp y.records

abbrev word (A : I → Tokens) (i : I) : Sigils :=
  ((y.r i).tray.base (A i)).withZoom (y.r i).tray.badgeZoom
abbrev Scores := I → ∀ w, B.Cuts S y.W w

variable (A D : I → Tokens)

abbrev plus := fun i => A i ∪ D i

abbrev padAt (X : y.Scores) (i) :=
  g.pad (y.word D i) (X i (y.word A i))

abbrev cashAt (Z : y.Scores) (i) :=
  g.cash (y.word A i) (y.word D i) (Z i (y.word (plus A D) i))

abbrev hole (i) :=
  g.hole (y.word A i) (y.word D i) ((y.r i).plan (y.word (plus A D) i))

abbrev station := y.records.station

variable (P Q : Plate y.p)

abbrev debt (X : y.Scores) (i : I) : ℝ :=
  let k := y.t.actor s
  let bp := ((y.t.a.eye (y.v i)).eval.map (k.bill (y.r i) (A i))).pull
    (P.cut i (A i))
  rdist bp ((y.t.special (y.v i)).sp (g.dye (y.word A i) (X i _)))

abbrev tally (Z : y.Scores) (i : I) : ℝ :=
  y.t.cashDebt s (y.v i) (y.r i) (A i) (D i) (plus A D i)
    (Q.cut i (A i)) (Z i _)

abbrev Tiny (U : UFrame I) (f : Face) (n : I → Marker) (w : I → ℝ) :=
  Tendsto (fun i => w i / (y.station U f).unit n i) U.f (𝓝 0)

structure Pin (U : UFrame I) (f : Face) (n : I → Marker) : Prop where
  stable : g.Stable y.W
  hole : y.Tiny U f n (y.hole A D)
  tallies (Z : y.Scores) :
    y.Tiny U f n (y.debt (plus A D) P Z) → y.Tiny U f n (y.tally A D Q Z)
  clears (X Z : y.Scores) :
    y.Tiny U f n (y.debt (plus A D) P Z) →
    y.Tiny U f n (fun i => rdist (y.padAt A D X i) (y.cashAt A D Z i)) →
    y.Tiny U f n (y.debt A Q X)

structure Access (U : UFrame I) (f : Face) : Prop where
  ready : g.Ready
  staffed : (y.t.actor s).Staffed
  sound : ∀ᶠ i in U.f, (y.r i).Sound
  quotes : ∀ᶠ i in U.f, y.t.Quotes s (y.r i)
  aboard : Aboard (y.station U f) y.p

/-- Under access, charge the width payment through any frame. -/
def Available : Prop :=
  ∀ {A D : I → Tokens} {P Q : Plate y.p}
    {U : UFrame I} {f} {x} {n}, y.Access U f →
    Frame (y.station U f) x A D n →
    Renewal (y.station U f) x P Q →
    y.Pin A D P Q U f n

def Holes : Prop :=
  ∀ {A D : I → Tokens} {U : UFrame I} {f} {x} {n},
    y.Access U f → Frame (y.station U f) x A D n → y.Tiny U f n (y.hole A D)

end Yearbook
end OAI.NumberTheory.Langlands.LatticeModifications.Bid
