module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Flow
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Paid
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Leaf.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Frame.Current
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Postage
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Customers
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Leaf.Wages
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.YearCharges

/-!
# Year profit

The raw booklet print laws (on the speed slices) let us bid
for any year applicant, since on almost every date the register is
that of a wheel customer at the mask spot fee. Together with
the economics for applicants, obtain reserve, thus profit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
variable {r : PIT.Station I}
variable {R : Turret} {f : Frame Ω R} {u : e.O.Sale}
variable {Q : Floor r h e} {paint : Worth.Paint S r} {k : R.Pick}
variable {i j : R.Aperture} {A B C : R.Year I → Tokens}

namespace Floor

variable [PrintingKit]

lemma Basic.bid (q : Q.Basic) (g : f.Good)
    (c : (f.leaf e paint k).Applicant i A) (u : e.O.Sale) :
    (Q.calendar paint f k u).Bid i A := by
  have nn := q.imprint.pos.le
  have page := c.toCustomer.page q
  have uses := c.steady.mono fun _ p => q.uses p.toPlainPage
  refine {
    reads := page.mono fun _ h => { h.2 with }
    tune := page.mono fun y h => (f.leaf e paint k).tune u y.1 y.2 h.2
    fiscal := R.U.eventually_prod.mpr (uses.mono fun _ h => h.fiscal)
    width := R.U.eventually_prod.mpr (uses.mono fun _ h => h.width)
    deep := R.U.eventually_prod.mpr (uses.mono fun _ h => h.deep _ nn)
    room := ?_
    sal := ?_
    full := ?_
    shift := fun a _ => .of_forall fun y => f.shift k nn i a y.1
    cover := fun _ _ _ _ _ cover => .of_forall fun y => f.cover k cover i y.1
  }
  · intro a ha
    refine R.U.eventually_prod.mpr ?_
    filter_upwards [uses, g.small k q.eagle c.pos (fromSale ha)] with t x small
    have w : SmallFee (fun _ : s.Pair => Q.W) := ⟨fun _ => nn, _, nn, fun _ => le_rfl⟩
    exact (x.room small).and (x.room (small.add w))
  · intro a _
    exact R.U.eventually_prod.mpr (.of_forall fun t =>
      (q.frames (f.current k i a t) (A ∘ Prod.mk t)).mono fun _ h => h.2.1)
  · intro a ha
    refine R.U.eventually_prod.mpr ?_
    filter_upwards [c.steady, g.small k q.eagle c.pos (fromSale ha)] with t p x
    exact (q.charge p.toPlainPage x).full.mono fun _ ⟨E, x, y⟩ => ⟨E, y, x⟩

lemma Paid.matched (q : Q.Paid)
    (m : (f.leaf e paint k).Mates i A j B C) (u : e.O.Sale) :
    (Q.calendar paint f k u).Matched i A j B C where
  reads := m.reads q.toBasic
  add a b _ _ := .of_forall fun y => f.add k i j a b y.1
  blend := by
    have d : Tendsto Prod.snd (R.frame r.U).f r.U.f := fun _ h =>
      R.U.eventually_prod.mpr (.of_forall fun _ => h)
    have e := d.eventually q.same
    filter_upwards [m.left.toCustomer.page q.toBasic, m.right.toCustomer.page q.toBasic,
      m.product.toCustomer.page q.toBasic, m.cat_pay, e]
      with y a b c m z
    exact z _ _ _ a.1 b.1 c.1 m

variable [CouponKit.{0}] {offers : e.O.Sale → Prop} {allows : Province l → Prop}

lemma Paid.profit (q : Q.Paid) (price : Clerk.PriceTest r Q.D e paint Q.Z)
    (ec : Q.Economy paint offers allows) (slack : Slack r)
    (g : f.Good) (v : Q.Permits paint f k u) :
    (f.leaf e paint k).Profit Q u := by
  refine Leaf.Reserve.profit ?_ q.toBasic slack
  exact {
    usable := v.usable
    bid := fun a => q.toBasic.bid g a u
    charged := q.toBasic.charged g price v.usable
    dribble := q.toBasic.dribble g v
    matched := fun m => q.matched m u
    glazed := fun m => q.toBasic.glazed g (ec.picker _ (g.age k) (g.pos k)).1 slack v.usable m
  }

end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
