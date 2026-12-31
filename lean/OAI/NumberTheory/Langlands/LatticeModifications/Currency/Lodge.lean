module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal
public import OAI.NumberTheory.Langlands.ATBasic
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac

/-!
# Lodging in a larger wire system

`Tax` connects two wire systems; go upstairs to use a larger year model.
Not every atom need have a wire downstairs: we work with *sparse* lists of
downstairs gauges for upstairs atoms (`Lodge`).

For horizontal pricing, transfer landing and contact tests across this
restriction, using the fact that observations and prices refer to the **same**
underlying category upstairs and down.
-/

universe u v

structure Tax (S T : Ac.{0}) [Tensor S] [Abel S] [Measured S]
    [Tensor T] [Abel T] [Measured T] extends TFun S T where
  scale : toAF.Scales 1

variable {S T : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Tensor T] [Abel T] [Measured T]

instance : CoeFun (Tax S T) (fun _ => S → T) := ⟨fun p => p.obj⟩

/-- Selection with new gauge. Take some atom indices of `x` and assign them
small wires. Upstairs these wires still read those observations.

Order of operations: regauge **upstairs** (`up`) so the wires descend;
restrict the seed by precomposition with the tax functor (`down`). The
regauged Hall may use different comparison isos than before; pulse
compatibility is how we move deals through it. -/
structure Lodge (p : Tax S T) (x : Hall.{v} T) where
  ix : Type u
  wire : ix → S
  idx : ix → x.ix
  compare (i) : AI ((tLeft (p (wire i))).seq x.real) (x.w.seq (x.view (idx i)))

namespace Tax

variable (p : Tax S T)

abbrev base (b : Base T) : Base S where
  cat := b.cat
  w := p.toAF.seq b.w
  insert B a h := (b.w.iso (p.mul B a).symm).trans
    (b.insert (p B) (p a) ((p.scale.len_eq B).trans h))

abbrev house (x : House T) : House S where
  toBase := p.base x.toBase
  coeff := x.coeff
  real := p.toAF.seq x.real

/-- Transport an edge cut to the upstairs wires. -/
def liftCut {a b : S} (U : Sb (a ⊗ₒ b)) : Sb (p a ⊗ₒ p b) :=
  (p.mul a b).hom.pull (p.sub U)

def left (a : S) : AI (p.toAF.seq (tLeft (p a))) ((tLeft a).seq p.toAF) :=
  ⟨fun b => p.mul a b, fun f => p.mul_nat_left a f⟩

end Tax

variable {p : Tax S T}

namespace Lodge

variable {x : Hall T} (l : Lodge p x)

abbrev up : Hall T where
  toHouse := x.toHouse
  ix := l.ix
  atom i := ⟨x.view (l.idx i), p (l.wire i), l.compare i⟩

abbrev down : Hall S where
  toHouse := p.house x.toHouse
  ix := l.ix
  atom i := ⟨x.view (l.idx i), l.wire i,
    ((p.left (l.wire i)).symm.post x.real).trans ((l.compare i).pre p.toAF)⟩

/-- Re-reading a small-world booth on lifted wires. -/
abbrev loft (g : Booth l.down) : Booth l.up where
  shape := g.shape
  idx := g.idx
  price := g.price
  edge t k := p.map (g.edge t k)
  move := g.move

end Lodge

variable {M : Type}

variable {x : Hall T} {y : Hall T}

/-- Through the left hall, switch the right wire back to the original one. -/
abbrev Spin (x : Hall T) (m : Lodge p y) :=
  ∀ j : m.ix, IsoA (x.w (p (m.wire j))) (x.w (y.wire (m.idx j)))

variable {l : Lodge p x} {m : Lodge p y}

/-- Realized cut, placed in the observation. -/
def kst {h : House T} (i : Atom h) {a : T} (U : Sb (i.wire ⊗ₒ a)) : Sb (i.view (h.w a)) :=
  (i.run a).hom.push (h.real.sub U)

/-- Agreement of contact in both wire systems, on the selected lists.
For the kernels, gauge change for both atoms is built into this criterion.
It is oriented (for lifts in the left hall), and just uses the realized cut
and spin; in particular, needn't identify new wires with old wires *in
the passive system*. -/
structure Pulse (l : Lodge p x) (m : Lodge p y) (D : Deal x y M)
    (d : Deal l.down m.down M) (rot : Spin x m) : Prop where
  ker (i j ω) : ((x.view (l.idx i)).map (rot j).hom).push
      (kst (l.up.atom i) (p.liftCut (d.ker i j ω))) =
    kst (x.atom (l.idx i)) (D.ker (l.idx i) (m.idx j) ω)
  mass (i j ω) : d.mass i j ω = D.mass (l.idx i) (m.idx j) ω

/-- Transfer positive lift data down, same target. -/
def spinOffer (rot : Spin x m) {j : m.ix}
    (u : Offer x.toBase (y.wire (m.idx j)) M) :
    Offer (p.base x.toBase) (m.wire j) M where
  tgt := u.tgt
  arrow a := (rot j).hom ≫ₐ u.arrow a

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
