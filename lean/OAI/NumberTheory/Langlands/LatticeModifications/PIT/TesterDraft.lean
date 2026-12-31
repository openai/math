module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reverse
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation

/-!
# Drafting pulses for a challenge

The final layer of a coupon can be occupied by a minted slip,
passing between a plain root and a signed word.
To produce pulsing solutions to a challenge:

* trim a high ordinary cut on the root, paying at most the fee demanded
  by the signed solution;
* at an auxiliary rank-one battery present a passive trim map;
* take a turned column there and pass through the slip.

Here the **data** for such a solution. Year-local and mask-local.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

section trim

variable {B : Bench} {Y : B.N}

/-- Passive trim. -/
structure Shave (Y : B.N) where
  aux : B.N
  trim : Mor (Y ⊗ₒ aux) (Y ⊗ₒ aux)

namespace Shave
variable (s : Shave Y) (p : Lamp B) (U : p.Cut Y)

/-- Carried ordinary cut. -/
abbrev goal := p.wr U s.aux

abbrev given := (p.eval.map s.trim).range

def valid : Prop := s.given p ≤ s.goal p U

def loss : ℝ := p.ν ((s.goal p U).defect (s.given p))

end Shave

/-- Attempt at a pulse on an ordinary cut. -/
structure TokenBid (Y : B.N) extends Shave Y where
  coin : Coin B Y

def TokenBid.Paid (w : TokenBid Y) (p : Lamp B) (U : p.Cut Y) (r : B.S.Region) :=
  w.valid p U ∧ TurnedVia w.coin w.trim ∧
    (p.eye.map w.coin).range ≤ U ∧ B.s.Supports r w.coin

end trim

variable {I D : Type} {M : Machine I}

/-- Local covers, at a year and word. -/
def Slip.Supported {i : I} (u : Slip M i) (r : (M.bench i).S.Region) :=
  (M.bench i).s.Supports r u.fee

instance (i : I) : Nonempty (Slip M i) :=
  ⟨⟨∅, ∅, 0⟩⟩

/-- Default local slip (valid on nonnegative words). -/
def ticket (M : Machine I) (i) (r : (M.bench i).S.Region) (A : Tokens) : Slip M i :=
  Classical.epsilon fun u => u.Valid A ∧ u.Supported r

/-- Receipts using local slips. -/
def padlock (r : Region M) (p : Batch M.N) : Receipts M p :=
  fun i j => ticket M i (r i) (word ((p i).term j))

section
variable {i : I}

/-- At a word, attempt before the final slip. -/
abbrev Bid (M : Machine I) (i : I) (r : (M.bench i).S.Region) (Y : Tokens) :=
  TokenBid (M.V i (ticket M i r Y).root)

def slipCoin {r Y} (g : Bid M i r Y) : EntryCoin M i Y :=
  g.coin ≫ₐ (ticket M i r Y).map Y

/-- A chart for a year: prices on plain words. -/
abbrev Chart (p : Lamp (M.bench i)) := ∀ A, p.Cut (M.V i A)

def rootRate {p : Lamp (M.bench i)} (w : Chart p)
    (r : (M.bench i).S.Region) (Y : Tokens) :=
  w (ticket M i r Y).root

def CoverFee {p : Lamp (M.bench i)} (w : Chart p)
    (r : (M.bench i).S.Region) (Y : Tokens) :=
  p.Free (rootRate w r Y) ∧ (ticket M i r Y).Supported r

def CoverFees {p : Lamp (M.bench i)} (w : Chart (M := M) (i := i) p)
    (r : (M.bench i).S.Region) (a : Pkt (M.N i) Grade) :=
  ∀ j, CoverFee w r (word (a.term j))

end

variable {s : Term I D}

namespace Challenge
variable (c : Challenge M s)

/-- One year: prices for source, ports and destinations. -/
structure Bill (i : I) where
  lamp : Lamp (M.bench i)
  high : Chart lamp
  port : c.src → Chart lamp
  low : c.tgt → Chart lamp

/-- A local attempt with prefix X, including lifting columns on the ports. -/
structure Draft (i : I) (r : (M.bench i).S.Region) (X : Tokens) where
  bid : Bid M i r (X ∪ s.text i)
  col (j : c.src) : Mat (M.R i) (M.bench i).A (.unit _ _)
    (((Batch.text M (fun _ => X)) i).mul ((c.port j).box i))

/-- Procedure: receives the prefix, mask, bill and region. -/
abbrev Maker := ∀ i r X, M.Mask i → c.Bill i → c.Draft i r X

/-- Prices by one provider. -/
structure Quote where
  v : Viewer M
  high : Plate v.lamp
  port : c.src → Plate v.lamp
  low : c.tgt → Plate v.lamp

variable {c}

def Quote.bill (g : c.Quote) (i : I) : c.Bill i :=
  ⟨g.v.lamp i, g.high i, fun j => g.port j i, fun k => g.low k i⟩

variable (c)

/-- Multiple masks quoted independently. -/
abbrev Bills := ∀ i, M.Mask i → c.Bill i

/-- Attempts across the years and masks. -/
structure Offer (r : Region M) (X : I → Tokens) where
  draft (i) : M.Mask i → c.Draft i (r i) (X i)

variable {c}

def offer (a : c.Maker) (r : Region M) (X : I → Tokens) (f : c.Bills) : c.Offer r X :=
  ⟨fun i j => a i _ _ j (f i j)⟩

section
variable (c) (X : I → Tokens)

/-- Shifted source. -/
@[instance_reducible]
def layer (M : Machine I) (s : Term I D) (X : I → Tokens) :=
  (Batch.text M X).mul (Batch.text M s.text)

/-- Shifted port. -/
@[instance_reducible]
def spoke (j) := (Batch.text M X).mul (c.port j).box

/-- Shifted destination. -/
@[instance_reducible]
def tip (k) := (Batch.text M X).mul (c.dest k).box

@[instance_reducible]
def head (k) : MX M (layer M s X) (c.tip X k) :=
  (c.aim k).wl (Batch.text M X)

@[instance_reducible]
def shaft (j k) : MX M (c.spoke X j) (c.tip X k) :=
  (c.via j k).wl (Batch.text M X)
end

namespace Quote
variable (g : c.Quote) (r : Region M) (X : I → Tokens)

def price (i) :=
  rootRate (g.high i) (r i) (X i ∪ s.text i)

def main (i) := g.high.claim (padlock r (layer M s X)) i

def tall (j i) := (g.port j).claim (padlock r (c.spoke X j)) i
def sill (k i) := (g.low k).claim (padlock r (c.tip X k)) i

/-- Solution cut, on the signed source. -/
def cut (i) : Sb (g.v.obj (layer M s X) i) :=
  let a := bipro.lift fun k => g.v.map (c.head X k) i
  let b := bipro.matrix fun k j => g.v.map (c.shaft X j k) i
  a.pull (b.push (Sb.prodPi fun j => g.tall r X j i) ⊔
    Sb.prodPi fun k => g.sill r X k i)

/-- Fee budget. -/
def shortage (i) :=
  (g.v.lamp i).ν ((g.main r X i).defect (g.cut r X i))

end Quote

namespace Offer

variable {r : Region M} {X : I → Tokens} (o : c.Offer r X)

def bid (i j) := (o.draft i j).bid

def pulse : Pulse M (together X s.text) :=
  fun i j => slipCoin (o.bid i j)

def lift (j) : Shot M (c.spoke X j) :=
  fun i a => (o.draft i a).col j

def change (k) : Shot M (c.tip X k) :=
  (toPair o.pulse).seq (c.head X k) -
    ∑ j, (o.lift j).seq (c.shaft X j k)

end Offer

variable {r : Region M} {X : I → Tokens}

structure Offer.Wins (o : c.Offer r X) (g : c.Quote) (i : I) : Prop where
  paid : (o.bid i (g.v.mask i)).Paid (g.v.lamp i) (g.price r X i) (r i)
  loss : (o.bid i (g.v.mask i)).loss (g.v.lamp i) (g.price r X i) ≤ g.shortage r X i
  pulse : (g.v.map (toPair o.pulse) i).range ≤ g.main r X i
  lift (j) : (g.v.map (o.lift j) i).range ≤ g.tall r X j i
  change (k) : (g.v.map (o.change k) i).range ≤ g.sill r X k i

/-- Pointwise support at a mask. -/
def backs (r : Region M) {p q} (f : MX M p q) (i : I) (a : M.Mask i) :=
  ∀ j k, (M.bench i).s.Supports (r i) ((f.val i a).at j k).arr

structure Offer.Backed (o : c.Offer r X) : Prop where
  pulse (i a) : (M.bench i).s.Supports (r i) (o.pulse i a)
  lift (j i a) : backs r (o.lift j) i a

structure Quote.Live (g : c.Quote) (r : Region M) (X : I → Tokens) (i : I) : Prop where
  bank : (M.bench i).S.Bank (r i)
  furnished : Furnished (g.v.lamp i)
  fresh : Disjoint (X i) (s.text i)
  high : CoverFee (g.high i) (r i) (X i ∪ s.text i)
  port (j) : CoverFees (g.port j i) (r i) (c.spoke X j i)
  low (k) : CoverFees (g.low k i) (r i) (c.tip X k i)
  aim (k) : backs r (c.aim k) i (g.v.mask i)
  via (j k) : backs r (c.via j k) i (g.v.mask i)

structure Maker.Good (a : c.Maker) : Prop where
  backed (r X f) : (offer a r X f).Backed
  wins (r X f) (g : c.Quote) (i) :
    g.Live r X i → (g.bill i = f i (g.v.mask i)) → (offer a r X f).Wins g i

variable (c) [AddCommGroup D]

/-- Price request at yaw offset d. -/
@[instance_reducible]
def request (o : Office M D) (d : D) : c.Quote where
  v := o.toViewer
  high := o.duo.hi (d + s.tag.yaw)
  port j := o.duo.hi (d + (c.port j).tag.yaw)
  low k := o.duo.lo (d + (c.dest k).tag.yaw)

theorem solution_request (o : Office M D) (r : Region M) (x : Term I D) (i : I) :
    (c.request o x.tag.yaw).cut r x.text i =
      c.solution o (x.sheet M) (fun _ => padlock r _) (fun _ => padlock r _) i := rfl

end Challenge

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
