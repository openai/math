module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Calendar.Issuing

/-!
# A pair auction

With three matched bids, year price multiplication has negligible
defect; so does multiplication by any trim paying era-wise. A move
diving through such a trim has negligible toll.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply
open scoped Ac Topology
open Pillar (Orchard Annual Cash addC Button)

namespace Calendar
variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {σ : Type}
variable {s : Station I} {O : Orchard σ} {H : Type} [AddCommGroup H]
  {S : Type*} {T J : Type} {q : Calendar s h O H S T J}
variable {k j : H} {A B C : I → Tokens} {m : I → Marker} {a b c : O.Fee}

section
variable (q) (k : H) (A : I → Tokens) (j : H) (B C : I → Tokens)

structure Market : Prop where
  base : q.Setup
  ctx : q.Bid k A
  buyer : q.Bid j B
  product : q.Bid (k+j) C
  par : Par (q.coin A) (q.coin C)
  matched : q.Matched k A j B C

abbrev rectCost (a c : O.Fee) (F : Battery M) (U : h.Cuts (cell B F)) :=
  fun i => costR (g := h.gears i) (q.price k A a i) (U i) (link M A B C i)
    (q.price (k+j) C c i)

end

open Budget

abbrev Rank (_ : Calendar s h O H S T J) {B : I → Tokens} (x : Button M B) :=
  ∀ᶠ i in s.U.f, (h i).c.rank (x i).carrier = 1

abbrev Dives (_ : Calendar s h O H S T J) {B : I → Tokens} (F : Battery M)
    (U : h.Cuts (cell B F)) (x : Button M B) :=
  ∀ᶠ i in s.U.f, (h i).c.Dives (F i) (U i) (x i)

variable {F : Battery M} {U : h.Cuts (cell B F)} {x : Button M B}

lemma Dives.rank (d : q.Dives F U x) : q.Rank x :=
  d.mono fun _ h => h.rank

lemma Leasing.dives (l : q.Leasing F U x) : q.Dives F U x :=
  l.mono fun _ h => h.dives

lemma Setup.button (z : q.Setup) (r : q.Rank x) :
    ∀ᶠ i in s.U.f, (M.bench i).rank (x i).carrier = 1 := by
  filter_upwards [z.sleeve, r] with i sl rk using (sl.valid.rank _).symm.trans rk

lemma Coupon.rank (c : q.Coupon j B b x) : q.Rank x := by
  obtain ⟨F, U, l, _⟩ := c
  exact Lease.rank (show q.Leasing F U x from l)

namespace Market
variable (D : q.Market k A j B C)
include D

lemma mul (ha : O.Valid a) (hb : O.Valid b) :
    (q.coin A).pays
      (fun i => gap (q.mulPrice k A j B C a b i) (q.price (k+j) C (a+b) i)) 0 := by
  refine D.par.pays (D.product.tiny D.base ?_)
  filter_upwards [D.ctx.readout ha, D.buyer.readout hb, D.product.readout (ha.add hb),
    D.matched.add a b ha hb, D.matched.reads, D.matched.blend]
  rintro t ⟨e⟩ ⟨f⟩ ⟨g⟩ eq rd ⟨_, blend⟩
  have pay := blend.pays e.fiscal f.fiscal g.fiscal e.room.1 f.room.1 g.room
    (by rintro _ _ _ ⟨rfl, rfl⟩; rw [eq]; exact le_rfl) e.full.pay f.full.pay
  apply payEq (g.fiscal.spans g.full pay)
  filter_upwards [rd, e.sync, f.sync, g.sync] with i mul E F G
  exact ((E.product F mul).gap_eq G).symm

lemma right (ha : O.Valid a) (hb : O.Valid b) (hf : q.Single F) (pays : q.Pays j B b F U) :
    (q.coin A).pays (q.rectCost k A j B C a (a+b) F U) 0 := by
  refine D.par.pays (D.product.tiny D.base ?_)
  filter_upwards [D.ctx.readout ha, D.buyer.readout hb, D.product.readout (ha.add hb),
    D.matched.add a b ha hb, D.matched.reads, D.matched.blend, pays, D.base.slice hf]
  rintro t ⟨e⟩ ⟨f⟩ ⟨g⟩ eq rd ⟨_, blend⟩ ⟨W, wp, sync⟩ light
  apply payEq (blend.tiny e.fiscal f.fiscal g.fiscal e.room.1 f.room.1 g.room
    (by rintro _ _ _ ⟨rfl, rfl⟩; rw [eq]; exact le_rfl) light e.full.pay wp g.full)
  filter_upwards [rd, e.sync, f.sync, g.sync, sync] with i mul E F G W
  exact (E.right_eq G W F.src mul).symm

lemma carry (ha : O.Valid a) (hb : O.Valid b)
    (hf : q.Single F) (pays : q.Pays j B b F U) (d : q.Dives F U x) :
    (q.coin A).pays (q.toll k A j B C x a (a+b)) 0 := by
  apply tinyLe (D.right ha hb hf pays)
  filter_upwards [d] with i di
  exact ⟨fee_nonneg (g := h.gears i) .., dives_cost (g := h.gears i) di ..⟩

end Market

section
variable (q) (k : H) (A : I → Tokens) (j : H) (B C : I → Tokens)

abbrev Carried (b : O.Fee) (x : Button M B) :=
  ∀ a, O.Valid a → (q.coin A).pays (q.toll k A j B C x a (a+b)) 0

abbrev Fortune (a b : O.Fee) (x : Button M B) :=
  ∀ w : ℝ, 0 < w →
    (q.coin A).min (w * O.gross (q.z k A)) (q.toll k A j B C x a (addC (a+b) w))

end

lemma Pledged.clears (P : q.Pledged A m)
    (z : q.Setup) (D : q.Bid k A) (E : q.Bid (k+j) C)
    (ca : q.Carried k A j B C b x)
    (fo : ∀ a, O.Live (q.z k A) a → q.Fortune k A j B C a b x) :
    q.annual.Clears x j b k A C m where
  carry a ha hc := (P.cost z D E ha hc x).pays (ca a ha)
  mono a ha hc w hw :=
    (P.cost z D E ha.valid (hc.valid.shift z.sound hw.le) x).min (fo a ha w hw)

lemma Coupon.carried (c : q.Coupon j B b x) (D : q.Market k A j B C) (hb : O.Valid b) :
    q.Carried k A j B C b x := by
  obtain ⟨F, U, l, pays, _⟩ := c
  change q.Leasing F U x at l
  exact fun _ ha => D.carry ha hb (Lease.light l) pays l.dives

lemma Coupon.fortune (c : q.Coupon j B b x) (t : q.Toll k A j B C a b) :
    q.Fortune k A j B C a b x := by
  obtain ⟨F, U, l, _, tiny⟩ := c
  intro w hw
  refine allMin fun r hr => ?_
  obtain ⟨_, hd, e⟩ := t w hw _ (sub_pos.mpr hr)
  simpa only [sub_sub_cancel] using e F U x l (raiseMax (toMax tiny) hd.le)

namespace Reliable

lemma market (z : q.Reliable) (ctx : q.annual.Post k A m)
    (buyer : q.Bid j B) (prod : q.annual.Post (k+j) C m) (m : q.Matched k A j B C) :
    q.Market k A j B C :=
  ⟨z.toSetup, (z.post ctx).1, buyer, (z.post prod).1,
    (z.post ctx).2.1.par (z.post prod).2.1, m⟩

lemma valid (z : q.Reliable) : q.annual.Valid where
  window := z.window
  rate := inv_pos.mpr z.window
  stock _ _ _ p := by
    obtain ⟨D,P,ch,r⟩ := z.post p
    exact D.stocked z.toSetup P ch r
  funds ctx buyer prod l a b ha hb := by
    have D := z.market ctx (z.post buyer).1 prod (z.matched ctx buyer prod l)
    exact (z.post ctx).2.1.bridge z.toSetup
      (D.ctx.display_mul D.buyer z.toSetup ha hb _)
      (D.product.display z.toSetup (ha.add hb)) (D.mul ha hb)

end Reliable
end Calendar

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
