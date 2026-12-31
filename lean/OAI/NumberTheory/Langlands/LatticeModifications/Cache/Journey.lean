module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Tour
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Dose
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Woven.Cross

/-!
# Journey criterion
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory Filter DG Emission Cuisine Supply PIT Freight
open scoped Ac
open Stand

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {F : Face} {m : S.Records}
variable {I' : Type} {S' : Theme I'} {x' : Years K S'} {U' : UFrame I'}
  {F' : Face} {m' : S'.Records}
variable {Z : DGCat.{0}}

/-- Dynamic sides and gate. -/
structure Duet (L : (venue x U F m).C ⟶ Z) (R : (venue x' U' F' m').C ⟶ Z) where
  s : Scanner Z
  H : Heart
  B : Bandstand s H
  a : Flute x U F m s.high H
  b : Flute x' U' F' m' s.high H
  g : Tube.Gate a.tube b.tube
  A : Tour B L a
  D : Tour B R b
  bridge : A.Bridge D g

variable {G : Face} {h : Perch x U F G m} {G' : Face} {h' : Perch x' U' F' G' m'}
variable {M : Type} {d : Unit → ℕ}
namespace Trolley

structure JourneyS (t : Trolley h M) (t' : Trolley h' M)
    (X : h.X ⟶ h'.X) (L : h.Y ⟶ Z) (R : h'.Y ⟶ Z)
    {σ} (p : h.tX.Pencil d σ) {σ'} (p' : h'.tX.Pencil d σ') where
  k : Perch.Core X
  duet : Duet L R
  high : ∀ᶠ i in duet.s.high, t.HotY (duet.a.tick i)
  high' : ∀ᶠ i in duet.s.high, t'.HotY (duet.b.tick i)
  dose : Nonempty (t.DoseS t' duet.g k p p')


structure JourneyT (t : Trolley h M) (t' : Trolley h' M)
    (X : h.X ⟶ h'.X) (L : h.X ⟶ Z) (R : h'.X ⟶ Z)
    (q : h.tY.Packet) (q' : h'.tY.Packet) where
  k : Perch.Core X
  duet : Duet L R
  high v : ∀ᶠ i in duet.s.high, t.HotX v (duet.a.tick i)
  high' v : ∀ᶠ i in duet.s.high, t'.HotX v (duet.b.tick i)
  dose : Nonempty (t.DoseT t' duet.g k q q')

open Drape

/-- A pencil eligible for S crossing. -/
structure Bright (t : Trolley h M) {σ} (p : h.tX.Pencil d σ) : Prop where
  zero : σ.origin = 0
  pos : ∀ c, 0 < σ.dir () c
  high v : ∀ᶠ i in lineHigh d, t.HotX v (p.f.obj i)

end Trolley

namespace Stand
abbrev strokeEdge {v w : (net x U F m).Obj} (e : (net x U F m).edge v w) :
    (bill x U F m).seeds.edge (vertex v) (vertex w) :=
  @Graph.BoxEdge.horizontal _ (relief (bill x U F m).edict.head.eff) _ _ e (0 : Idle)


/-- Comparison of two tapes for strokes. -/
def Tracks (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) : Prop :=
  ∀ {v w : (net x U F m).Obj} (e : (net x U F m).edge v w) (p : (test x U F m).Packet),
  (bill x U F m).roll.live (vertex v) p →
  (bill x U F m).roll.live (vertex w) p →
  (bill x U F m).roll.stroke (strokeEdge e) p =
    mealMap U (x.lamp m) ((e.shoot.tape.wl (bill x U F m).stamp.batch).wr p.val.box)

end Stand

variable [GeneralizedBooleanAlgebra M]

namespace Trolley
open Drape


abbrev pay (t : Trolley h M) (v : h.seed) (p : h.tX.Packet) (q : h.tY.Packet) :=
  due x U m t.recipe t.Ω (t.label v p q) (t.joint v p q)

abbrev pays (t : Trolley h M) (v : h.seed) (p : h.tX.Packet) (q : h.tY.Packet) :=
  len (coeff x U m).C (t.pay v p q).tgt

structure Backing (t : Trolley h M) : Prop where
  complete : LengthComplete (coeff x U m).C
  funds v p q : t.HotX v p → t.HotY q →
    ∃ μ, Assembly t.Ω (t.recipe.k (t.label v p q) (t.joint v p q)) μ (t.pay v p q).cash
  value {v w} (e : h.net.edge v w) {p q} :
    Bolted h.hedgeX.grove h.posGen e →
    t.HotX (h.node v) p → t.HotX (h.node w) p → t.HotY q →
    t.pays (h.node v) p q = t.pays (h.node w) p q
  ticket : Nonempty (t.Voucher t.hull)
  root {d : Unit → ℕ} {σ} (p : h.tX.Pencil d σ) : t.Bright p →
    Nonempty ((t.SPlane p).Root h.posGen)
  tracksX : Tracks h.ex U F m
  tracksY : Tracks h.ey U G m
  peg v : ∃ e : h.net.edge v v, e.shoot = Shoot.id _ _ ∧
    h.rawGen.map e = 𝟙 _ ∧ h.posGen.map e = 𝟙 _
  id p : h.program.arrow p p (MX.id _ _) = 𝟙 _

end Trolley


/-- Bounds permitting a crossing. -/
structure Arches (X : h.X ⟶ h'.X) : Prop where
  bounds : ∃ z ∈ F.cone.tube, ∃ z' ∈ F'.cone.tube,
    (h.vX.P.price z).MapBounded (h'.vX.P.price z') X.h

def Prices [Stable Z] (L : (venue x U F m).C ⟶ Z)
    (R : (venue x' U' F' m').C ⟶ Z) : Prop :=
  ∃ z ∈ F.cone.tube, ∃ z' ∈ F'.cone.tube,
    ∃ Q : Price Z.triCat, Q.DirectComplete ∧
      ((venue x U F m).P.price z).Display Q L.h ∧
      ((venue x' U' F' m').P.price z').MapBounded Q R.h

/-- Reverse source axis with a retraction. -/
def Arches.ReturnTrip (X : h.X ⟶ h'.X) : Prop :=
  ∃ Y : h'.X ⟶ h.X, Arches Y ∧ Nonempty (X.h ⋙ Y.h ≅ 𝟭 _)

namespace Trolley

variable [RoofLaw]

structure Funded (t : Trolley h M) : Prop extends t.Backing, t.Woven


/-- Journey criterion for crossings. -/
structure Crossings (t : Trolley h M) (t' : Trolley h' M) (X : h.X ⟶ h'.X) : Prop where
  S {Z : DGCat.{0}} [Stable Z] {L : h.Y ⟶ Z} {R : h'.Y ⟶ Z}
    {d : Unit → ℕ} {σ} {p : h.tX.Pencil d σ} {σ'} {p' : h'.tX.Pencil d σ'}
    (j : t.JourneyS t' X L R p p') :
    t.Bright p → Prices L R → t'.Safe →
      t.Safe ∧ (t.rack.SOn p.arm).Posted (t'.rack.SOn p'.arm) X (L.diag _) (R.diag _)
  back {Z : DGCat.{0}} [Stable Z] {L : h.Y ⟶ Z} {R : h'.Y ⟶ Z}
    {d : Unit → ℕ} {σ} {p : h.tX.Pencil d σ} {σ'} {p' : h'.tX.Pencil d σ'}
    (j : t.JourneyS t' X L R p p') :
    t'.Bright p' → Prices R L → Perch.Core.Back j.k → Arches.ReturnTrip X →
      t.Safe → t'.Safe
  T {Z : DGCat.{0}} [Stable Z] {L : h.X ⟶ Z} {R : h'.X ⟶ Z}
    {q : h.tY.Packet} {q' : h'.tY.Packet}
    (j : t.JourneyT t' X L R q q') :
    t.HotY q → t'.HotY q' → Prices L R → t.Safe → t'.Safe →
      (t.rack.T q).Posted (t'.rack.T q') X L R

end Trolley


class JourneyLaw : Prop where
  cross [RoofLaw] {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F G : Face} {m : S.Records} {h : Perch x U F G m}
    {I' : Type} {S' : Theme I'} {x' : Years K S'} {U' : UFrame I'}
    {F' G' : Face} {m' : S'.Records} {h' : Perch x' U' F' G' m'}
    {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Trolley h M} {t' : Trolley h' M} {X : h.X ⟶ h'.X} :
    t.Ω = t'.Ω → t.Funded → t'.Funded → Arches X → t.Crossings t' X

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
