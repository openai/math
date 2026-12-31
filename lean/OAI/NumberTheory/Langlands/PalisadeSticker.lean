module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Docket
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Merchant
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Charging through a sticker

Given an earned cabinet of sales, read off plate cuts for the associated
Era by charging the sales' clips through bill. This is exact (absolute)
up to the marker unit density, so gives an honest docket.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Filter LatticeModifications
open scoped Ac

variable {B : Bench} {p : Lamp B} {h : Holder p}

namespace Holder.Valid

variable (v : h.Valid)
include v

lemma flaw_showCut {X : B.N} {A A' : h.c.Cut X} (s : h.sal A) (s' : h.sal A') :
    p.flaw (h.showCut A) (h.showCut A') = gap A A' / h.width := by
  rw [Lamp.flaw, gap, mul_sub, ← v.inf s s']
  exact (congrArg₂ (· - ·) (v.length s) (v.length (h.shelf.inf s s'))).trans
    (sub_div ..).symm

lemma stamp {X Y : B.N} (f : Mor X Y) (hf : ∃ g, g ≫ₐ f = aid _)
    {A : h.c.Cut X} {T : h.c.Cut Y} (s : h.sal A) (t : h.sal T) :
    let a := (p.eval.map f).push (h.showCut A)
    let e := dist A (h.c.comap f T) / h.width
    p.flaw a (h.showCut T) ≤ e ∧ p.flaw (h.showCut T) a ≤ e := by
  have epic : (p.eval.map f).Epic := by
    obtain ⟨g, hg⟩ := hf
    apply Mor.Epic.of_seq (f := p.eval.map g)
    rw [← AF.map_seq, hg, AF.map_aid]
    exact fun x => ⟨x, Mor.aid_apply ..⟩
  have e : (p.eval.map f).push (h.showCut (h.c.comap f T)) = h.showCut T := by
    rw [v.comap f t, epic.push_pull]
  have small (U V : h.c.Cut X) (su : h.sal U) (sv : h.sal V) :
      p.flaw ((p.eval.map f).push (h.showCut U)) ((p.eval.map f).push (h.showCut V)) ≤
        dist U V / h.width := by
    refine (p.flaw_push (B.F.map f) ..).trans ?_
    rw [v.flaw_showCut su sv]
    exact div_le_div_of_nonneg_right (gap_le_rdist ..) h.pos.le
  dsimp only
  rw [← e]
  have sal := h.shelf.comap f t
  refine ⟨small _ _ s sal, ?_⟩
  rw [dist_comm]
  exact small _ _ sal s

end Holder.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Cabinet

open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac _root_.Topology
open PIT Supply Emission Lander Teller Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {g : Foundry B S}
    {I : Type} {U : UFrame I} {T : Theme I}
    {r : Run g.costumer T} {m : T.Records}
    {σ : Type} {O : Pillar.Orchard σ}
    {f : Face} {q : YearPeriod r m U f O}

/-- Plate of a price, read year by year as a through bill. -/
def Sticker (c : Cabinet r O) (m : T.Records) (a : O.Fee) : Plate (r.month m).lamp :=
  fun i A => ((r.pay i).lamp.eval.map ((r.actor i).bill (m i) A)).push
    ((r.pay i).showCut (c i a (Addr (m i).tray A)).clip)

variable {c : Cabinet r O} {a : O.Fee}

variable [PrintingKit]

theorem adjacent (o : Operating q) (h : Earned c q)
    {x} (l : O.Live (q.annual.ink x) a) :
    (Sticker c m a).Adjacent (q.annual.plate 0 a) (m.station U f) x ∧
      (q.annual.plate 0 a).Adjacent (Sticker c m a) (m.station U f) x := by
  let e (A : I → Tokens) (μ) i :=
    dist (c i a (Addr (m i).tray (A i))).clip (pricePull q a i (A i)) / q.W /
      (m.station U f).unit μ i
  have tends (A μ) (mk : OrdMark (m.station U f) x A μ) :
      Tendsto (e A μ) U.f (𝓝 0) := by
    rw [← zero_div q.W]
    apply ((h.marker o.bank.toGood l mk).div_const _).congr
    intro i; exact div_right_comm ..
  have fee (A μ) (mk : OrdMark (m.station U f) x A μ) :
      ∀ᶠ i in U.f,
      let C := (Sticker c m a).cut i (A i)
      let P := (q.annual.plate 0 a).cut i (A i)
      let w (u v) := ((r.month m).lamp i).flaw u v / (m.station U f).unit μ i
      w C P ≤ e A μ i ∧ w P C ≤ e A μ i := by
    have price : Holders.Panel.Sal U (q.panel a) := q.booklet.pin_sal ..
    have page := o.bank.printing.written
    rw [o.actual.book] at page
    filter_upwards [o.actual.tray, o.actual.sound, page, mk.plain, mk.allowed.valid, price]
      with i eq hu pw pl sub sal
    rw [eq] at pw
    have st := (o.ground.sleeve i).valid.stamp _
      (Costume.bill_auth (o.actual.ready i) hu pw sub pl)
      (h.sal i a (Addr (m i).tray (A i))) (sal (A i))
    have w : q.W = (r.pay i).holder.width := (o.width i).trans (o.ground.width i).symm
    dsimp only [e]
    rw [w]
    exact ⟨div_le_div_of_nonneg_right st.1 (Scale.unit_pos ..).le,
      div_le_div_of_nonneg_right st.2 (Scale.unit_pos ..).le⟩
  constructor
  · intro A μ mk
    exact squeeze_zero' (.of_forall fun i =>
      div_nonneg (Lamp.flaw_nonneg ..) (Scale.unit_pos ..).le)
      ((fee A μ mk).mono fun _ => And.left) (tends A μ mk)
  · intro A μ mk
    exact squeeze_zero' (.of_forall fun i =>
      div_nonneg (Lamp.flaw_nonneg ..) (Scale.unit_pos ..).le)
      ((fee A μ mk).mono fun _ => And.right) (tends A μ mk)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Cabinet
