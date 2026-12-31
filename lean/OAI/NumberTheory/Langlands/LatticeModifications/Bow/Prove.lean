module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.Card
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Greenery
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Focus.View
import OAI.NumberTheory.Langlands.LatticeModifications.BowCurrency
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dichotomy
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Focus.Read
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Packet
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-! # Paid measurement authentication -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bow

open _root_.CategoryTheory DG Supply PIT Emission Pair.Illum
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

structure Kit : Prop where
  bright [Serre.Available.{0}]
    {I D ι : Type} [AddCommGroup D] {M : Machine I}
    {B : Playbill M D ι} {o : Office M D} {b : ℕ}
    {Y : Mint B.reader.heart} :
    B.Stocked b → B.Sent o → Y.Good 1 → B.Glint o Y b ∧ ∀ p, B.Laser Y p
  green {I : Type} [Serre.Available.{0}]
    (S : Session I) {r s} :
    S.t.Backed S.U S.F S.a S.m r s → S.O.fol.bill.grove.Green S.O.gen

private lemma traffic {I D ι : Type} [AddCommGroup D] {M : Machine I}
    {B : Playbill M D ι} {o : Office M D}
    (k : Keystone B.edict o) : B.Traffic := by
  intro p q f g
  exact ⟨Loom.uses g, (Edict.dichotomy k.appro.ascending q.ok g).imp_right UpFee.le⟩

private lemma finishes [CastLaw] {I D ι : Type} [AddCommGroup D] {M : Machine I}
    {B : Playbill M D ι} {Y : Mint B.reader.heart} {p : B.PrintFrame Y} {d}
    (s : B.Stocked d) (l : B.Laser Y p) :
    B.Finishes Y p := by
  intro x y a b ha hb e
  rw [← sub_eq_zero, ← l.sub ha hb]
  apply l.kill (ha.sub hb)
  intro t u v
  obtain ⟨_,_,r⟩ := s.verified.via
  obtain ⟨h,z⟩ := r.zero _ _ (s.lit u) (s.lit v)
  have e' : (B.stampMX (a - b) t.val).Same B.edict.st.U 0 := by
    simpa only [MX.wl_zero, MX.wr_zero] using! (e.diff.wl B.stamp.batch).wr t.val.box
  exact (r.same (s.lit u) (s.lit v) h e'.symm).2.symm.trans z

private lemma let_same [OpenWater] {I D ι : Type} [AddCommGroup D] {M : Machine I}
    {s : Station I} {h : Heading D ι} {o : Office M D}
    (v : o.Fluent s h)
    {p q} (a : Valuable s h p) (b : Valuable s h q)
    (e : p.tag.yaw = q.tag.yaw) (l : p.tag.width ≤ q.tag.width)
    (f : MX M p.box q.box) :
    (o.lease s).pass false p q f := by
  have w := v.aboard.sail.ward _ _ v.heading v.regular.toRates v.regular.stretch
  intro k
  rw [Office.rate, Office.rate,← e, Bool.or_false]
  exact (w.holds _ _ (w.rates.zone a.live) _ b.swarm.white l).2 _ a.swarm b.swarm _

namespace Session

variable {I : Type} [Serre.Available.{0}] [Db.Law] (S : Session I)

private lemma hits (b : S.Finder) (i : b.focus.Window) {d}
    (h : S.O.fol.bill.Glint (S.t.office S.F S.a S.m) b.focus.gauge.ink d)
    (k : S.O.fol.bill.Laser b.focus.gauge.ink (b.focus.printOn i)) :
    b.focus.Hits i := by
  intro x y A e p u v
  exact Focus.hit k e p u v <|
    b.glass.v.lease_natural (b.glass.valuable x p u) (b.glass.valuable y p v) _
      (h.across A e.2 p u v)

private lemma level [OpenWater] (b : S.Finder) {d}
    (l : S.t.Life S.U S.F S.a S.m d) : S.Level b := by
  intro x y p q u v e i f
  let a := b.glass.valuable x p u
  let z := b.glass.valuable y q v
  have at_frame (x p u) : (b.focus.frame x p u).range = (b.focus.l.row x p u).range :=
    (b.ready.snap x p u).hom_epic.range_seq _
  rw [at_frame, at_frame]
  exact b.glass.v.lease a z _ (let_same l.sent.fluent a z e i f)

lemma card [CastLaw] [CanvasLaw] [XP.Service] [CoreLaw] [OpenWater]
    (q : Kit) {r s} (w : S.f.W.Inert) (h : S.t.Backed S.U S.F S.a S.m r s) :
    S.Card s := by
  have a := CoreLaw.night w h S.c
  have l := h.life
  have v (b : S.Finder) : b.focus.Vista (S.F.light s) :=
    Focus.see l.polished.toProduction (a.movie b).sharp
  have k := fun b => q.bright l.polished.toStocked l.sent (v b).valued.good
  have ex (b : S.Finder) (i : b.focus.Window) : S.O.Change :=
    Focus.exchange (i := i) (q.green S h) ((k b).2 _)
  have coupons (b : S.Finder) (i : b.focus.Window) (u) :
      (b.focus.withRays i u).Coupons S.O.L S.c :=
    Focus.coupons (ex b i) ((k b).2 _)
  refine ⟨l,a,?_,v,fun b => (k b).1,fun b i => (k b).2 _,fun b i =>
    S.hits b i (k b).1 ((k b).2 _), ex, coupons,
    fun b i u => Studio.Expanse.Coupons.iso (@coupons b i u)
      (v b).valued.valid (v b).valued.good,
    fun b => S.level b l, traffic l.keystone,
    l.polished.same _, fun b i => finishes l.polished.toStocked ((k b).2 _)⟩
  intro p
  exact (S.O.edict.ok_iff.mp p.ok).approaches.supports

end Session

theorem prove [CastLaw] [CanvasLaw] [XP.Service] [CoreLaw] [OpenWater] (q : Kit) :
    Document where
  valued := fun a y => a.valued y
  vista := fun b h => Focus.see b h
  card S _ _ := S.card q

end OAI.NumberTheory.Langlands.LatticeModifications.Bow
