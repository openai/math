module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Resolution
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.RAM
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Tickets

/-!
# Licenses, income and rectangular recovery
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply
open scoped Ac Topology
open Pillar (Orchard Annual Cash addC Button)

variable {I : Type} {M : Machine I} {p : Lamps M} {σ : Type}

namespace Period
variable {s : Station I} {h : Holders p} {O : Orchard σ} {q : Period s h O}
variable {A B C : I → Tokens} {x : Qty} {m : I → Marker}

namespace Palette
variable (P : Palette q)
include P

variable {a b : O.Fee} {x : Button M B}

lemma market (j : q.Joint A B C) : q.calendar.Market 0 A 0 B C :=
  ⟨P.setup, P.bid j.left, P.bid j.right, P.bid j.product, P.par j, P.matched j⟩

lemma toll (j : q.Joint A B C) (l : Steady s A) (r : Steady s B)
    (ha : O.Valid a) (hb : O.Live (q.z B) b) :
    q.calendar.Toll 0 A 0 B C a b :=
  (P.market j).toll (P.heat j l r ha) ha hb

lemma file (r : Steady s B) (hb : O.Live (q.z B) b)
    (c : q.calendar.Coupon 0 B b x) : q.Repaid B b x :=
  P.repayment r.toPlainPage hb.valid c.rank (fun _ _ j l =>
    ⟨c.carried (P.market j) hb.valid, fun _ ha => c.fortune (P.toll j l r ha hb)⟩)

lemma license (r : Steady s B) (hb : O.Live (q.z B) b)
    (c : q.Coupon B b x) : q.annual.License x O.native 0 (q.z B) b where
  earns := (P.file r hb c).1
  detects := (P.file r hb c).2
  raises _ hc le := by
    obtain ⟨y, k, z⟩ := (P.bid r.toPlainPage).raise P.setup hb.valid c le hc.valid
    exact ⟨y, k, P.file r hc z⟩

lemma promotes : q.annual.Promotes := by
  intro w hw Y k b
  obtain ⟨g, e⟩ := step_steady q hw k
  rw [← show q.z Y = q.annual.ink w from e]
  intro h
  obtain ⟨x, c⟩ := (P.bid g.toPlainPage).get_coupon P.setup h.valid
  exact ⟨x, P.license g h c⟩

lemma ready : q.Ready where
  reliable := P.reliable
  bid := P.bid
  matched j := ⟨P.matched j, P.par j⟩
  heat j l r h := P.heat j l r h
  cost := P.cost
  valid := P.reliable.valid
  whole := P.whole
  promotes := P.promotes
  mirror := P.mirror
  pay := P.pay_gap
  license := P.license

open Budget

lemma recovery (j : q.Joint A B C) (l : Steady s A) (r : Steady s B)
    (ha : O.Valid a) (hb : O.Live (q.z B) b) : q.Recovers A B C a b := by
  intro ε he
  obtain ⟨w, hw, le⟩ := P.horizon ha
  obtain ⟨δ, hd, t⟩ := P.toll j l r ha hb w hw ε he
  refine ⟨δ, hd, ?_⟩
  intro U V D E hU hV sal tiny
  let box := q.calendar.box 0 B b V
  let S := fun i => box i ⊓ E i
  have d := P.bid j.right
  have good : ∀ᶠ i in s.U.f, (h i).sal (S i) :=
    ((d.salBox hb.valid V).and sal).mono fun i z => (h i).shelf.inf z.1 z.2
  obtain ⟨x, lease⟩ := P.setup.issue hV good
  have pays : q.calendar.Pays 0 B b V S :=
    d.boxPays P.setup hb.valid hV (.of_forall fun _ => inf_le_left)
  have m := P.market j
  have dv := lease.dives
  have short : (q.coin B).max δ (q.calendar.shortfall 0 B b V S) := by
    apply maxLe tiny
    apply Eventually.of_forall
    intro i
    change gap (box i) (box i ⊓ E i) ≤ gap (box i) (E i)
    simp only [gap, ← inf_assoc, inf_idem, le_refl]
  have ca : q.calendar.Carried 0 A 0 B C b x :=
    fun _ ha => m.carry ha hb.valid hV pays dv
  have sh := P.exposure j l ha hb.valid hw le dv.rank ca (t _ _ _ lease short)
  apply maxTick sh (m.right ha hb.valid hV pays)
  filter_upwards [hU, dv, dv.rank] with i ru dives rank
  have bill := Tickets.reclaim (g := h.gears i)
    (Calendar.link M A B C i) (q.price C (a+b) i) (q.price A a i)
    (U := D i) dives (show S i ≤ E i from inf_le_right) ru
  exact bill.trans (add_le_add (TestGap.shortage (g := h.gears i)
    _ rank (q.price A a i) (q.price C (a+b) i)
    (Palet.plug (x i).val (Calendar.link M A B C i))) le_rfl)

omit P in
private lemma carrier {g : Mirror.Gear} {X Y : g.N} {x : Spigot X} {y : Spigot Y}
    (e : Sync Spigot x y) : x.carrier = y.carrier := by cases e; rfl

lemma income (fix : P.wash = fun _ => q.pigment)
    (page : PlainPage s B) (hb : O.Valid b) (v : q.Income B b x) : q.Repaid B b x := by
  apply P.repayment page hb
  · apply q.D.epoch.eventually_iff.mpr
    filter_upwards [v] with t vt
    obtain ⟨_, e, _⟩ := vt
    filter_upwards [e] with i r
    rw [carrier (g := h.gears i) r.1]; exact r.2
  intro A C j l
  have d := P.bid j.left
  have m := P.matched j
  have win : ∀ᶠ t in s.U.f,
      (q.till B t).crate.Room b ∧ ∃ w,
      q.calendar.Echo t x w ∧ q.Tally t (A t).pay (B t).pay (C t).pay b w := by
    filter_upwards [P.room page hb, v, P.ok j.left, P.ok j.product, j.cat, j.lag]
      with t r vt i k c lag
    obtain ⟨w, e, h⟩ := vt
    exact ⟨r, w, e.mono fun _ => And.left, h _ _ i k c.pay lag⟩
  constructor
  · intro a ha
    apply d.tiny P.setup
    filter_upwards [win, d.readout ha, (P.bid j.product).readout (ha.add hb), m.reads]
    rintro t ⟨r, w, e, u⟩ ⟨f⟩ ⟨g⟩ k
    exact payEq ((u r a ha f.room _ f.full).1 g.room _ g.full)
      (e.earn (j := 0) f g k)
  · intro a ha W hw
    apply allMin
    intro z hz
    apply d.min_annual P.setup
    filter_upwards [win, d.readout ha,
      (P.bid j.product).readout ((ha.add hb).shift P.loose.sound hw.le), m.reads,
      ((P.gross l).const_mul W).eventually (le_mem_nhds hz)]
    rintro t ⟨r, w, e, u⟩ ⟨f⟩ ⟨g⟩ k le
    apply lowerMin
      (minLe ((u r a ha f.room _ f.full).2 W hw g.room _ g.full)
        ((e.earn (j := 0) f g k).mono fun _ h => h.le))
    change z * 1 ≤ _
    rw [mul_one]
    simpa only [swatch, fix] using le

end Palette

lemma Good.results (g : q.Good) : q.Sound := by
  obtain ⟨P, fix⟩ := g.palette
  exact {P.ready with repaid := fun p v x => P.income fix p v x}

end Period

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
