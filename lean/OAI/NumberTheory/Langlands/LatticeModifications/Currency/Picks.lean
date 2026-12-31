module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Lodge
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PlotAPI

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac

/-!
# Picking a landing port after restriction
-/

variable {S T : Ac.{0}} [Tensor S] [Abel S] [Measured S]
    [Tensor T] [Abel T] [Measured T] {p : Tax S T}
    {x : Hall T} {y : Hall T} {l : Lodge p x}
    {z : Hall T} {h : Landing T}

abbrev Tax.land (p : Tax S T) (h : Landing T) : Landing S where
  cat := h.cat
  price := h.price
  w := p.toAF.seq h.w
  shape := h.shape
  coeff := h.coeff
  screen := h.screen

/-- The sparse list realizes the indices of this port.
No uniqueness or closure requirement. -/
structure Picks (l : Lodge p x) (P : Port x h) where
  idx : h.shape.Label → l.ix
  mapped : ∀ i, l.idx (idx i) = P.idx i

abbrev Picks.port {P : Port x h} (k : Picks l P) : Port l.down (p.land h) where
  send := P.send
  seed := P.seed.pre p.toAF
  idx := k.idx
  ext := P.ext
  compare i := (AI.ofEq (congrArg (fun j => (x.view j).seq (P.ext i))
    (k.mapped i))).trans (P.compare i)

abbrev carry (P : Port x h) {a b : T} (f : Mor (x.w a) (x.w b)) :
    Mor (h.w a) (h.w b) :=
  (P.seed.app _).inv ≫ₐ P.send.map f ≫ₐ (P.seed.app _).hom

/-- Two ports act alike on spins and insertions. In particular this
can hold if both kinds of arrows come from a joint active action. -/
structure Sync (P : Port x h) (Q : Port z h)
    (m : Lodge p y) (rot : Spin x m) (rot' : Spin z m) : Prop where
  spin (j : m.ix) : carry P (rot j).hom = carry Q (rot' j).hom
  insert (B a : T) (hb : len T B = 1) :
    carry P (x.insert B a hb).hom = carry Q (z.insert B a hb).hom

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
