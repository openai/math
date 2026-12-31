module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DraftBunk
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# A year-local draft

Given year, mask, prefix word, quoted cuts for one lamp:
issue a bid and lift columns supported on the bank.
When the quotes and challenge entries are active the
bid reaches solution, the lift columns give decomposition
modulo destination cuts, and the loss is the solution
shortage.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

namespace Challenge

variable {I D : Type} {M : Machine I} {t : Term I D} (c : Challenge M t) {i : I}

abbrev board (M : Machine I) (t : Term I D) (i : I) (X : Tokens) :=
  layer M t (fun _ => X) i

def thrust (X : Tokens) (m : M.Mask i) (k) :=
  (c.head (fun _ => X) k).fire i m

def steer (X : Tokens) (m : M.Mask i) (k j) :=
  (c.shaft (fun _ => X) j k).fire i m

variable {c}
variable (r : (M.bench i).S.Region) (X : Tokens) (m : M.Mask i) (b : c.Bill i)

def gang (t : Term I D) (d : Disjoint X (t.text i)) :=
  M.arrive i r (board M t i X) ((),()) (X ∪ t.text i)
    (deg_union d) (tLUnit _).symm

namespace Bill

def price := rootRate b.high r (X ∪ t.text i)
def tier := b.high.ticketCut r (board M t i X)
def shelf (j) := (b.port j).ticketCut r (c.spoke (fun _ => X) j i)
def floor (k) := (b.low k).ticketCut r (c.tip (fun _ => X) k i)
def lot :=
  Desk.cut b.lamp (c.thrust X m) (c.steer X m) (b.shelf r X) (b.floor r X)

/-- Inputs to the chase. -/
structure Posted : Prop where
  bank : (M.bench i).S.Bank r
  furnished : Furnished b.lamp
  fresh : Disjoint X (t.text i)
  high : CoverFee b.high r (X ∪ t.text i)
  ready : Desk.Ready r b.lamp (c.thrust X m) (c.steer X m) (b.shelf r X) (b.floor r X)

end Bill

variable {r X}

namespace Draft

def column (q : c.Draft i r X) (j) := M.fire i (q.col j)
def signal (q : c.Draft i r X) (d : Disjoint X (t.text i)) :=
  (M.bench i).F.map (M.germ i).inv ≫ₐ q.bid.coin ≫ₐ gang r X t d

/-- Conditions on the output columns. -/
structure Awarded (q : c.Draft i r X) : Prop where
  paid : q.bid.Paid b.lamp (b.price r X) r
  loss : q.bid.loss b.lamp (b.price r X) = b.lamp.gap (b.tier r X) (b.lot r X m)
  signal (d) : (b.lamp.eye.map (q.signal d)).range ≤ b.tier r X
  carry (j) : (b.lamp.eye.map (q.column j)).range ≤ b.shelf r X j
  residual (d k) : (b.lamp.eye.map
    (q.signal d ≫ₐ c.thrust X m k - ∑ j, q.column j ≫ₐ c.steer X m k j)).range ≤ b.floor r X k

structure Covered (q : c.Draft i r X) : Prop where
  backs : (M.bench i).s.Supports r (slipCoin q.bid)
  carries (j) : MatCover r (q.col j)

theorem covered_exists :
    ∃ q : c.Draft i r X, q.Covered := by
  refine ⟨⟨⟨⟨tUnit _,0⟩,0⟩,0⟩,?_,?_⟩
  · change (M.bench i).s.Supports _ (0 ≫ₐ _)
    rw [Mor.zero_seq]
    exact (M.bench i).s.supports_zero ..
  · intro j _ _
    exact (M.bench i).s.supports_zero ..

end Draft

theorem Bill.delivers (h : b.Posted r X m) :
    ∃ q : c.Draft i r X, q.Covered ∧ q.Awarded m b := by
  have hb : Subsingleton (board M t i X).idx := inferInstanceAs (Subsingleton (Unit × Unit))
  have hi := h.high.2.map (X ∪ t.text i)
  have hg : (M.bench i).s.Supports r (gang r X t h.fresh) :=
    hi.seq ((M.bench i).s.supports_passive ..)
  have hp : (b.lamp.eye.map (gang r X t h.fresh)).push (b.price r X) = b.tier r X :=
    b.high.arrive r h.furnished.toGood ..
  have hd := h.ready.drawer h.bank h.furnished.rich
  obtain ⟨w,paid,loss,p,q⟩ := bid_reach h.furnished h.bank h.high.1 hd hg hp
  let g := (M.bench i).F.map (M.germ i).inv ≫ₐ w.coin ≫ₐ gang r X t h.fresh
  have small : (b.lamp.eye.map g).range ≤
      (b.lamp.eye.map (w.coin ≫ₐ gang r X t h.fresh)).range := by
    unfold g
    rw [b.lamp.eye.map_seq]
    exact Mor.range_seq_le ..
  have hw := paid.2.2.2
  obtain ⟨f,hf,low,rem⟩ := h.ready.solve h.bank h.furnished.rich
    (((M.bench i).s.supports_passive ..).seq (hw.seq hg)) (small.trans q)
  choose n hn e using fun j => M.write_col i (f j) (hf j)
  let d : c.Draft i r X := ⟨w,n⟩
  have he : d.column = f := funext e
  refine ⟨d,⟨hw.seq hi,hn⟩,paid,loss,fun _ => small.trans p,?_,?_⟩
  · rw [he]
    exact low
  · rw [he]
    exact fun _ => rem

def Maker.forms (a : c.Maker) :=
  ∀ i r X m b, (a i r X m b).Covered ∧
    (b.Posted r X m → (a i r X m b).Awarded m b)

theorem Maker.exists_forms : ∃ a : c.Maker, a.forms := by
  have k : ∀ i r X m b, ∃ q : c.Draft i r X,
      q.Covered ∧ (Bill.Posted r X m b → q.Awarded m b) := by
    intro i r X m b
    by_cases h : b.Posted r X m
    · obtain ⟨q,g,l⟩ := b.delivers m h
      exact ⟨q,g,fun _ => l⟩
    · obtain ⟨q,g⟩ := Draft.covered_exists (c := c) (r := r) (X := X)
      exact ⟨q,g,fun l => (h l).elim⟩
  choose a e using k
  exact ⟨a,e⟩

end Challenge

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
