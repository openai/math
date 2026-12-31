module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Pad

/-!
# Positive pairing halls

Public interface between arithmetic aperture, pairing, and exchange, especially
P4 §exchange and P5 §detection.

One `House` supplies a triangulated category, coefficient category, seed on wires
and explicit realization. One `Atom` is an arbitrary observation, usually one grade
or one sum, with a literal wire reading the observation on every seed object.
A `Hall` indexes the observations in use, usually at many positive high widths.

`Booth` is a choice of positive test grid in a Hall: a price and a screen with
views given by the specified atoms. Choices vary; the goal is to prove values
independent of these choices. For instance the pairing values will be independent
of booth **across different pencils** when lifting through the same contact masks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

universe u

structure House (S : Ac.{0}) [Tensor S] [Abel S] [Measured S] extends Base S where
  coeff : Ac.{0}
  [abel : Abel coeff]
  [measured : Measured coeff]
  real : AF S coeff

attribute [instance] House.abel House.measured

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]

/-- Atomic observation (e.g., a grade). -/
structure Atom (h : House S) where
  view : AF h.cat.ac h.coeff
  wire : S
  compare : AI ((tLeft wire).seq h.real) (h.w.seq view)

/-- A workspace with indexed observations. -/
structure Hall (S : Ac.{0}) [Tensor S] [Abel S] [Measured S] extends House S where
  ix : Type u
  atom : ix → Atom toHouse

variable {h : House S} {x : Hall.{u} S}

namespace Atom

variable (i : Atom h)

/-- Literal reading. -/
abbrev run (a : S) : IsoA (h.real (i.wire ⊗ₒ a)) (i.view (h.w a)) :=
  i.compare.app a

/-- Observation of arrow, with literal domain realized. -/
def output {a : S} {z : h.cat.ac} (f : Mor (h.w a) z) :
    Mor (h.real (i.wire ⊗ₒ a)) (i.view z) :=
  (i.run a).hom ≫ₐ i.view.map f

/-- Battery insertion on observations. -/
def move (B a : S) (hb : len S B = 1) :
    IsoA (h.real (i.wire ⊗ₒ B ⊗ₒ a)) (h.real (i.wire ⊗ₒ a)) :=
  (i.run _).trans ((i.view.iso (h.insert B a hb)).trans (i.run a).symm)

def Pos (z : h.cat.ac) : Prop :=
  Above i.view 0 (h.cat.unpack z) ∧ Below i.view 0 (h.cat.unpack z)

structure Good : Prop where
  pos (a) : i.Pos (h.w a)
  insert B a hb (U : Sb (i.wire ⊗ₒ a)) :
    (i.move B a hb).hom.push (h.real.sub (amp B U)) = h.real.sub U

end Atom

abbrev Hall.view (x : Hall S) (i : x.ix) := (x.atom i).view
abbrev Hall.wire (x : Hall S) (i : x.ix) := (x.atom i).wire

structure Hall.Good (x : Hall S) : Prop where
  scale : x.real.Scales 1
  atom (i) : (x.atom i).Good

/-- A grid (formats packaged here to reduce index plumbing). -/
structure Booth (x : Hall S) where
  shape : Format
  idx : shape.Label → x.ix
  price : Price x.cat
  edge (t : shape.Test) (k : ℕ) :
    Mor (x.wire (idx (shape.atTerm t k))) (x.wire (idx (shape.atTerm t (k+1))))
  move (t : shape.Test) (k : ℕ) :
    AT (x.view (idx (shape.atTerm t k))) (x.view (idx (shape.atTerm t (k+1))))

namespace Booth

variable (g : Booth x)

abbrev screen : Screen g.shape x.cat x.coeff where
  view i := x.view (g.idx i)
  edge := g.move

abbrev station : Station x.toBase g.shape where
  price := g.price
  coeff := x.coeff
  screen := g.screen
  real := x.real
  wire i := x.wire (g.idx i)
  edge := g.edge
  compare i := (x.atom (g.idx i)).compare

abbrev Label := g.shape.Label
abbrev box := g.idx g.shape.box

/-- Bridge to Pair. -/
abbrev Good : Prop := g.station.Good

theorem good (hx : x.Good) (hp : g.screen.Projects g.price)
    (edge : ∀ a t k,
      ((x.atom _).run a).hom ≫ₐ (g.move t k).app (x.w a) =
      x.real.map (g.edge t k ▷ₐ a) ≫ₐ ((x.atom _).run a).hom) : g.Good where
  projects := hp
  scale := hx.scale
  pos a i := (hx.atom (g.idx i)).pos a
  edge := edge
  insert i := (hx.atom (g.idx i)).insert

end Booth

/-- For a specified atom, exhibit its observation as a summand of a sum
of positive-grid observations at the given price.

Only the functors on underlying categories matter; don't require the
summand structure to have a passive/literal counterpart.
-/
structure Spans (P : Price x.cat) (i : x.ix) where
  J : Type
  [finite : Fintype J]
  booth : J → Booth x
  label : ∀ j, (booth j).Label
  good (j) : (booth j).Good
  cost (j) : (booth j).price = P
  proj (j) : AT (x.view i) (x.view ((booth j).idx (label j)))
  incl (j) : AT (x.view ((booth j).idx (label j))) (x.view i)
  total (z) : ∑ j, ((proj j).app z ≫ₐ (incl j).app z) = aid _

attribute [instance] Spans.finite

/-- Simultaneous coverage property used in comparing pairings across
grids and across tiles. Each target in a *finite* family can be spanned
at one common price by positive test grids.

In applications choose the price at very large width, and for each grade
choose a single-axis pencil passing through this grade, nearly parallel
to the width ray.
-/
def Hall.Covers (x : Hall S) : Prop :=
  ∀ s : Finset x.ix, ∃ P : Price x.cat, ∀ i ∈ s, Nonempty (Spans P i)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
