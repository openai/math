module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Thin
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

/-!
# Concourse of earlier positions

Network for horizontal comparisons at a fixed width and ambient palette.
See `Consensus`. The spot needn't work in the ambient palette. E.g.
work with two supply speeds; only the second (later) supply uses the
new colors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo
open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

theorem Pulp.Thin.series {W : Palace S} {P : Pulp W} {G K L : Face}
    (t : P.Thin G K) (u : P.Thin K L) : P.Thin G L := by
  obtain ⟨x,y,p,e⟩ := t.axes
  obtain ⟨z,q,d⟩ := u.hem p
  exact ⟨t.sub.trans u.sub,t.slots.trans u.slots,x,z,q,e.trans d⟩

structure Concourse (W : Palace S) where
  P : Pulp W
  ambient : Face
  ne {G} : P.Thin G ambient → G.Nonempty
  sub : ambient ⊆ P.face
  mode : Seal.Mode
  H : ℝ
  high : 1 ≤ H

namespace Concourse

variable [VelocityKit.{0}] {W : Palace S}
  (x : Concourse W)

abbrev width : Index → ℝ := fun _ => x.H

abbrev Pad := (x.P.script.theme Index).Pad frame

abbrev Fits (G : Face) (i : x.Pad) :=
  (x.P.target Index).Fits ⊤ G x.P.face i

structure Spot (G : Face) where
  d : Deck frame
  m : (x.P.script.theme Index).Records
  thin : x.P.Thin G x.ambient
  act : x.P.ActDeck G d m x.width

variable {G K : Face}

abbrev stop (t : x.P.Thin G x.ambient) {i : x.Pad} (h : x.Fits G i) :
    x.Spot G :=
  ⟨{i.card},i.data,t,Pulp.onDeck h (x.ne t),h.works,.of_forall fun _ => x.high⟩

variable {x}

namespace Spot

abbrev earlier (A : x.Spot K) (t : x.P.Thin G K) : x.Spot G :=
  ⟨A.d,A.m,t.series A.thin,
   ⟨x.ne (t.series A.thin), A.act.under, fun _ s => t.sub.trans (A.act.covers _ s)⟩,
   A.act.ok, A.act.wide⟩

structure Weaves (A : x.Spot G) (B : x.Spot K) : Prop where
  thin : x.P.Thin G K
  deck : A.d ⊆ B.d
  agree : Theme.Agree A.d A.m B.m

structure Anchor (A : x.Spot G) (i : x.Pad) : Prop where
  fit : x.Fits G i
  mem : i.card ∈ A.d
  agree : Theme.Agree {i.card} i.data A.m

structure Last (A : x.Spot G) (i : x.Pad) : Prop extends A.Anchor i where
  top : i.card = A.d.last

abbrev tempo (A : x.Spot G) := A.d.last.tempo

end Spot

variable [Serre.Available.{0}] [W.Installed]

variable (x)

abbrev years := (x.P.film x.P.pol).years x.width
abbrev showstage := x.years.stage frame

/-- Criterion: dawn in season, and horizontal admission on deck
enlargement and entry to wider palettes. -/
structure Open : Prop where
  dawn : x.years.Dawn frame ((x.P.plate x.P.pol).buttons x.width) x.P.degree
    (x.P.target Index) x.P.face
  admits {G K : Face} (t : x.P.Thin G K) (A : x.Spot K) :
    x.showstage.Admits x.mode G K A.m

abbrev hub (G : Face) (i : x.Pad) := x.years.venue frame x.mode G i.data

abbrev walk (G : Face) (i j : x.Pad) : (x.hub G i).C ⟶ (x.hub G j).C :=
  (bareDepot _ x.mode).walk x.years (x.P.target Index) G x.P.face i j

abbrev enter (G K : Face) (i : x.Pad) : (x.hub G i).C ⟶ (x.hub K i).C :=
  x.years.next frame x.mode G i.data K i.data

variable {x}

abbrev Spot.venue (A : x.Spot G) := x.years.venue frame x.mode G A.m

abbrev Spot.next (A : x.Spot G) (B : x.Spot K) : A.venue.C ⟶ B.venue.C :=
  x.years.next frame x.mode G A.m K B.m

abbrev Spot.incl (A : x.Spot G) (i : x.Pad) : (x.hub G i).C ⟶ A.venue.C :=
  x.years.next frame x.mode G i.data G A.m

end Concourse
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
