module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk

/-!
# Actual specialization: caller interface
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open Peak PIT Supply Lab Wall
variable {r : Roster} {S : Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}

open _root_.CategoryTheory DG Shuttle
open scoped Ac

namespace Kiosk

variable (w : Kiosk B) (p : Duo x y v) (a : v.Bids)

/-- Common last marker; using all years for the word split
(talk to the planner implementing the marker choice before using). -/
structure Sibling (z : Stamp B) : Prop where
  final : z.Final v.wharf.st
  split (i : I) : deg (z.text i) = deg (w.left.text i) + deg (w.right.text i)
  aux (i : I) : z.aux i = w.left.aux i ⊗ₒ w.right.aux i

/-- Low two-slot market conditions. -/
structure Ready : Prop where
  fits : p.Fits
  slots : Disjoint x.F.slots y.F.slots
  nonempty_left : x.F.Nonempty
  nonempty_right : y.F.Nonempty
  regions : ∀ᶠ i in v.wharf.st.U.f, Disjoint (x.wharf.region i) (y.wharf.region i)
  pad : 0 ≤ v.wharf.st.pad
  mask : w.mask = v.mask
  yard : w.hedge.st = x.wharf.st
  seed_role : ∀ᶠ i in v.wharf.st.U.f, Disjoint (w.hedge.roles i) (v.wharf.roles i)
  seed_region : ∀ᶠ i in v.wharf.st.U.f, Disjoint (w.hedge.region i) (v.wharf.region i)
  pred : ∀ s, w.pred s → w.hedge.Grown s
  satellite : PIT.Parcel B y.wharf.st (fun i => (v.wharf.roles i)ᶜ)
    (w.satellite.sheet (0 : y.P.Yaw))
  left : w.left.Final x.wharf.st
  right : w.right.Final y.wharf.st
  hinge_guard : w.hedge.guard = Guard.any B

  hinge_bank : BankZone w.hedge.st.U w.hedge.region
  hinge_eye : ∀ᶠ i in w.hedge.st.U.f, (w.viewer.lamp i).eye.Rich

/-- Viewer germ test on a Peak arrow: zero in the Eye on every matrix entry. -/
def Fleck (v : Arena S B) {a d : Sheet (v.turret.machine B).N v.Yaw}
    (f : MX _ a.box d.box) :=
  ∀ᶠ i in (v.turret.frame v.wharf.st.U).f,
    ∀ k r s, (w.viewer.lamp i.2).eye.map ((f.val i k).at r s).arr = 0

variable (P : High v) (R : Crown v)

/-- Market peak-reader conditions beyond Legacy linkage and Bourse validity. -/
structure Credit : Prop where
  basic_left : x.edict.Basic
  good_left : x.test.Good
  basic_right : y.edict.Basic
  good_right : y.test.Good
  basic : (v.edict a).Basic
  rises : (v.edict a).Rise
  rich : ∃ n, (v.test a).Rich n
  passage : P.Valid (v.edict a)
  reads : P.Reads R (v.edict a).st v.head
  checks : R.Checks (v.edict a)
  fleck (q d) (f) :
    Lit (v.edict a).st v.head q → Lit (v.edict a).st v.head d →
    (∀ᶠ i in (v.edict a).st.U.f, q.tag.year i ≤ d.tag.year i) →
    q.tag.yaw = d.tag.yaw →
    w.Fleck v f → R.map q d f = 0


variable (z : Stamp B)

/-- Peak station reading for the joint context, **before**
the Legacy comparison (different packing from `Kiosk.lot`). -/
@[instance_reducible]
def context (s : w.Seed) : Context (v.turret.machine B) v.Yaw where
  stamp := v.turret.stamp z
  pre := (v.legacy p.left).sheet (s.grain.sheet 0) *
    (v.legacy p.right).sheet (w.satellite.sheet 0)

@[instance_reducible]
def parcel (s : w.Seed) (q : Sheet (v.turret.machine B).N v.Yaw) :=
  (w.context p z s).sheet * q

def payload {s t : w.Seed} (σ : w.hedge.Arrow s.grain t.grain) :
    MX (v.turret.machine B)
      (w.context p z s).sheet.box (w.context p z t).sheet.box :=
  (((v.legacy p.left).act σ.shoot.mx).wr _).wl _

def LitPair (s : w.Seed) (q : (v.edict a).Packet) :=
  v.head.Live (w.parcel p z s q.val).tag

/-- Origin certification for the Peak charge on all X seeds. -/
structure Origin (N : Mint R.heart)
    (G : Enh (cpx w.Seed) ((v.test a).Rep N.metal.C)) where
  iso (s : w.Seed) (q) (_ : w.LitPair p a z s q) :
    (G.ob ((cpx.ι _).obj s)).h.obj ((v.test a).gen.obj q) ≅
      N.up.obj (R.obj (w.parcel p z s q.val))

  seed {s t : w.Seed} (q) (u v')
    (σ : w.hedge.Arrow s.grain t.grain) (f : s ⟶ t) :
    Represents σ f →
    atV (G.h.map ((cpx.ι _).map f)) ((v.test a).gen.obj q) ≫ (iso t q v').hom =
    (iso s q u).hom ≫ N.up.map
      (R.map _ _ ((w.payload p z σ).wr _))
  packet (s : w.Seed) (q d) (u v') (f) :
    (v.edict a).program.Go false q.val d.val f →
    (G.ob ((cpx.ι _).obj s)).h.map
      ((v.test a).gen.map ((v.edict a).program.arrow q d f)) ≫ (iso s d v').hom =
    (iso s q u).hom ≫ N.up.map
      (R.map _ _ (f.wl (w.context p z s).sheet.box))


/-- Input to numerical transfer: Peak award settles every charge
for the given sequence and target fare function. In the application,
from **Tiny only**, not from any Rees specialization output. -/
def Cash
    (links : p.Links a) (q : Award x y) (sat : ℚ) (inp : ℂ → Fare)
    (X : Diag DG.seq (cpx w.Seed)) :=
  ∀ N : Mint R.heart, N.Good 1 →
    ∀ G, Nonempty (w.Origin p a R z N G) →
      Settles links q sat N.metal inp (G.comp X)


/-- All earnings, also for individual canonical trip witnesses
omitted by the caller. -/
def Cover (h : ℚ) (i) (d : Deck (passive x y i)) :=
  let r := w.rack x y ((p.C+1)*h) i d
  (∀ o : r.trip, Bracket.Open p h (packet o)) ∧
  (∀ o t : r.trip, ∀ u m, Witness o t u m →
    ∀ j : Window h,
      P.pass false (Bracket.upper p (packet o) j) (Bracket.upper p (packet t) j)
        (Bracket.amplify v m))

end Kiosk

/-- Rees actual-specialization seam. -/
class KioskLaw : Prop where
  goal {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
    {x y : Pod S B} {v : Arena S B}
    {w : Kiosk B} {p : Duo x y v} {a : v.Bids}
    {P : High v} {R : Crown v} {z : Stamp B}
    (links : p.Links a)
    (ready : w.Ready p)
    (sibling : w.Sibling (v := v) z)
    (credit : w.Credit (x := x) (y := y) a P R)
    [Serre.Available.{0}]
    {H K} {A : Mint H} {b : Bourse x y H K}
    (good : A.Good 1)
    (valid : b.Valid p P R) :
    (∀ h, 0 < h → ∀ i d, d.Good → w.Cover p P h i d) ∧
    w.Available p.C A b ∧
    ∀ (q : Award x y), q.Ready p → ∀ sat inp X,
      w.Cash p a R z links q sat inp X → w.Paid p.C A b q sat inp X

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
