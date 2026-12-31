module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Courier
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Stand.Countertop
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Down
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Facing

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open Peak PIT Supply Lab Wall Shuttle

variable {r : Roster} {S : Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}
  {p : Duo x y v} {w : Kiosk B}

namespace Kiosk

/-- Vertex of the packing table. No width restrictions yet. -/
structure Garnish (w : Kiosk B) (x y : Pod S B) where
  s : w.Seed
  X : x.edict.Packet
  Y : y.edict.Packet

namespace Garnish

abbrev lot (a : Garnish w x y) := w.lot x y a.s a.X a.Y

structure Edge (a b : Garnish w x y) where
  σ : w.hedge.Arrow a.s.grain b.s.grain
  f : MX B a.X.val.box b.X.val.box
  g : MX B a.Y.val.box b.Y.val.box

variable {a b : Garnish w x y}

def Edge.tape (e : Edge a b) : Lots a.lot b.lot :=
  product x y e.σ a.X b.X a.Y b.Y e.f e.g

section
variable (w x y v)

@[instance_reducible]
def seed : LoomNet (v.turret.machine B) (Edge (w := w) (x := x) (y := y)) where
  ob a := v.turret.parcel B a.s.grain.box
  run e := v.turret.act v.mask e.σ.shoot.mx

@[instance_reducible]
def lx : LoomNet (v.turret.machine B) (Edge (w := w) (x := x) (y := y)) where
  ob a := v.turret.parcel B a.X.val.box
  run e := v.turret.act v.mask e.f

@[instance_reducible]
def ry : LoomNet (v.turret.machine B) (Edge (w := w) (x := x) (y := y)) where
  ob a := v.turret.parcel B a.Y.val.box
  run e := v.turret.act v.mask e.g

abbrev panel := (lx x y v w).joint (ry x y v w)

abbrev crimp (z : Stamp B) := v.turret.parcel B z.batch
abbrev orb := v.turret.parcel B w.satellite.box

open LoomNet

abbrev raw :=
  (((still (crimp v w.left)).joint (seed x y v w)).joint (lx x y v w)).joint <|
    ((still (crimp v w.right)).joint (still (orb v w))).joint (ry x y v w)

abbrev aim (z : Stamp B) :=
  ((still (crimp v z)).joint ((seed x y v w).joint (still (orb v w)))).joint (panel x y v w)

end

variable {z : Stamp B}

def ribbon (x y : Pod S B) (sibling : w.Sibling (v := v) z) :
    LoomNet.Ribbon (raw x y v w) (aim x y v w z) :=
  LoomNet.reflow (crimp v w.left) (crimp v w.right) (crimp v z) _ (fun _ =>
    { reindex := ⟨fun _ => (),fun _ => ((),()),fun _ => rfl,fun _ => rfl⟩
      degree := fun _ => (sibling.split _).symm
      iso := fun _ => .ofEq (sibling.aux _).symm }) _ _ _

lemma raw_run (u : w.Ready p) (e : Edge a b) :
    (raw x y v w).run e = Bracket.amplify v e.tape := by
  dsimp only [raw,LoomNet.joint,LoomNet.still,Edge.tape,product]
  rw [u.mask]
  simp only [MX.wr_id, MX.wl_id, MX.id_seq]
  rfl

lemma aim_run (p : Duo x y v) (z : Stamp B) (e : Edge a b) :
    (aim x y v w z).run e =
      ((w.payload p z e.σ).wr ((panel x y v w).ob a)).seq
        (((panel x y v w).run e).wl (w.context p z b.s).sheet.box) := by
  dsimp only [aim,LoomNet.joint,LoomNet.still]
  rw [MX.wr_id, MX.wl_id, MX.id_seq, MX.seq_id]
  rfl

lemma commute (u : w.Ready p) (sibling : w.Sibling (v := v) z) (e : Edge a b) :
    ((ribbon x y sibling).side a).hom.seq
      (((w.payload p z e.σ).wr ((panel x y v w).ob a)).seq
        (((panel x y v w).run e).wl (w.context p z b.s).sheet.box)) =
    (Bracket.amplify v e.tape).seq ((ribbon x y sibling).side b).hom := by
  have k := (ribbon x y sibling).comm e
  rw [aim_run p, raw_run u] at k
  exact k

abbrev upper (p : Duo x y v) (j : ℚ) (a : Garnish w x y) :=
  Bracket.upper p a.lot j

def Up (p : Duo x y v) (j : ℚ) (a : Garnish w x y) :=
  v.head.Live (upper p j a).tag

end Garnish


structure Facade (w : Kiosk B) (p : Duo x y v) (z : Stamp B) (bid : v.Bids)
    (P : High v) (R : Crown v) : Prop where
  ready : w.Ready p
  sibling : w.Sibling (v := v) z
  credit : w.Credit (x := x) (y := y) bid P R
  links : p.Links bid

namespace Facade
open Garnish
variable {z : Stamp B} {bid : v.Bids} {P : High v} {R : Crown v}
  (c : w.Facade p z bid P R) (j : ℚ)

include c in
lemma resonance : Resonant (v.edict bid).st v.head P R where
  toReads := c.credit.reads
  across {p q f} a b e := by
    refine c.credit.passage.growth _ _ _ a b ?_ ?_ (Guard.ok_any _)
    · rw [e]; exact Filter.Eventually.of_forall fun _ => le_rfl
    · rw [e, PIT.Heading.relax, sub_self]
      exact c.credit.basic.heading.zero

@[instance_reducible]
def atoll : Stand p bid :=
  ⟨c.ready.fits,c.ready.slots,c.ready.regions,c.credit.basic,c.links,j⟩

abbrev q (a : Garnish w x y) := (c.atoll j).point a.X a.Y
abbrev g (a : Garnish w x y) := w.parcel p z a.s (c.q j a).val

lemma tag (a : Garnish w x y) : (upper p j a).tag = (c.g j a).tag := by
  let l := (v.legacy p.left).entry
  let r := (v.legacy p.right).entry
  let α := (a.s.grain.sheet (0 : x.P.Yaw)).tag
  let β := (w.satellite.sheet (0 : y.P.Yaw)).tag
  let m : Entry (v.turret.Year I) v.Yaw := .pure (Bracket.angle v j)
  have t : (c.q j a).val.tag = m + l a.X.val.tag + r a.Y.val.tag :=
    congrArg (· + r a.Y.val.tag) (Entry.ext (zero_add _).symm (zero_add _).symm rfl)
  change m + l (0 + α + _) + r (0 + β + _) =
    0 + (l α + r β) + (c.q j a).val.tag
  rw [t, zero_add, zero_add, zero_add, map_add, map_add]
  ac_rfl

variable {j} {a b : Garnish w x y}

lemma pair (u : Up p j a) : w.LitPair p bid z a.s (c.q j a) := by
  change v.head.Live (c.g j a).tag
  rw [← c.tag]
  exact u

def face (u : Up p j a) :
    Facing (v.edict bid).st v.head (upper p j a) (c.g j a) where
  lace := (ribbon x y c.sibling).side a
  tag := c.tag ..
  lit := c.ready.lit c.sibling (c.pair u)

abbrev flip (u : Up p j a) := (c.face u).iso c.resonance


open _root_.CategoryTheory
open scoped Ac

lemma license (u : Up p j a) (d : Up p j b)
    (e : Edge a b)
    (l : x.edict.program.Go false a.X.val b.X.val e.f)
    (r : y.edict.program.Go false a.Y.val b.Y.val e.g) :
    P.pass false (upper p j a) (upper p j b) (Bracket.amplify v e.tape) ∧
      R.map (upper p j a) (upper p j b) (Bracket.amplify v e.tape) ≫ₐ (c.flip d).hom =
        (c.flip u).hom ≫ₐ
          (send p z R (c.q j a).val e.σ ≫
            relay p z R b.s (c.q j a).val (c.q j b).val ((c.atoll j).move e.f e.g)) := by
  have k := forward_of_arrow e.σ
  have a1 := c.pair u
  have a2 := c.ready.lit_forward k a1
  have L := c.credit.reads.seq (c.face u).lit
    (c.ready.lit c.sibling a2) (c.face d).lit
    (c.ready.payload_pass c.sibling c.credit a1 a2 k ((w.payload p z e.σ).wr _))
    (c.ready.parcel_pass c.sibling c.credit a2 (c.pair d) ((c.atoll j).go l r))
  have g := (c.face u).toward (c.face d) c.resonance L.1 (commute c.ready c.sibling e)
  rw [L.2] at g
  exact g


include c
lemma passes (u : Up p j a) (d : Up p j b)
    {s : a.s ⟶ b.s} {f : a.X ⟶ b.X} {g : a.Y ⟶ b.Y} {m}
    (k : Presents x y s f g m) :
    P.pass false (upper p j a) (upper p j b) (Bracket.amplify v m) := by
  rcases k with ⟨_,q⟩ | ⟨σ,f,g,_,l,_,r,_,rfl⟩
  · have e : Bracket.amplify v m = 0 := MX.ext fun _ _ => q _
    rw [e]
    exact (c.credit.reads.zero _ _ (c.face u).source (c.face d).source).1
  exact (c.license u d ⟨σ,f,g⟩ l r).1

lemma eligible {h : ℚ} (pos : 0 < h) (a : Garnish w x y)
    (l : w.cx x ((p.C+1)*h) a.s a.X)
    (r : w.cy y ((p.C+1)*h) a.s a.Y)
    (k : a.X.val.tag.yaw = 0 ∨ a.Y.val.tag.yaw = 0) :
    Bracket.Open p h a.lot := by
  have u : Up p h a :=
    Bracket.live_of_margins c.ready.fits a.lot l r ⟨h,pos,le_rfl⟩
  exact Bracket.open_of_lit _ l r
    (k.imp (fun q => (wx_yaw ..).trans q) (fun q => (wy_yaw ..).trans q))
    c.ready.pad c.credit.basic.heading (c.face u).source

variable {h : ℚ} {i : Peak.Side} {d : Deck (passive x y i)}

theorem open_packet (pos : 0 < h) (g : d.Good) (t : (w.rack x y ((p.C+1)*h) i d).trip) :
    Bracket.Open p h (packet t) := by
  cases i
  · exact c.eligible pos ⟨_,_,_⟩ t.ok t.s.ok (.inr (g.yaw _))
  · exact c.eligible pos ⟨_,_,_⟩ t.s.ok t.ok (.inl (g.yaw _))

theorem cover (pos : 0 < h) (g : d.Good) : w.Cover p P h i d := by
  refine ⟨c.open_packet pos g, ?_⟩
  intro t u f m k j
  have ht := (c.open_packet pos g t).live c.ready.fits j
  have hu := (c.open_packet pos g u).live c.ready.fits j
  cases i
  · exact c.passes (a := ⟨_,_,_⟩) (b := ⟨_,_,_⟩) ht hu k
  · exact c.passes (a := ⟨_,_,_⟩) (b := ⟨_,_,_⟩) ht hu k

end Facade
end Kiosk
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
