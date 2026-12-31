module

public import OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive.Split
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Register
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.LiftAPI

/-!
# Separate positive lifts for contact pairings

The proposition `Witness`: lift package for the contact arrows, including pencil
actions and separate positivity measurements on any register.

It applies to the actual kernels (`d.ker`) and literal evaluations, at all
masks and at all atoms (so for an application to a batched deal, including
batches). Apply at **the same operands** as the reading and comparison formulas.
This module does not address geometric meaning or attainment of this
hypothesis.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive

open Pair
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x : Hall S} {y : Hall S} {M : Type} [GeneralizedBooleanAlgebra M]
  {d : Deal x y M} {bank : Bank S}

/-- A pair of matching arrows on wires and on evaluations. Use for pencil
maps, and even for batch matrices. -/
structure Move (x : Hall S) (i i' : x.ix) where
  wire : Mor (x.wire i) (x.wire i')
  changeView : AT (x.view i) (x.view i')
  onW (a : S) :
    ((x.atom i).run a).hom ≫ₐ changeView.app (x.w a) =
    x.real.map (wire ▷ₐ a) ≫ₐ ((x.atom i').run a).hom

/-- The (passive) contact arrow at one pair of measurements and mask.
It's equipped also with arrows β for any further restrictions. -/
structure Cell (d : Deal x y M) (i : x.ix) (j : y.ix) (Ω : M) where
  delta : S
  β : M → Mor (x.wire i ⊗ₒ y.wire j) delta

def Cell.f {i j Ω} (c : Cell d i j Ω) := c.β Ω

/-- Universal for contributions at this kernel system in the passive
category. In particular, a source identification matching kernels gives
a canonical isomorphism of cells. -/
structure Universal {i j Ω} (c : Cell d i j Ω) : Prop where
  contrib : Contrib Ω (d.ker i j) c.β
  extend {V T : S} {K : M → Sb V} {γ : M → Mor V T} :
    Contrib Ω K γ → ∀ m : Mor (x.wire i ⊗ₒ y.wire j) V,
    (∀ a, m.push (d.ker i j a) ≤ K a) →
    ∃! t, ∀ a, c.β a ≫ₐ t = m ≫ₐ γ a
  ext {T : S} {t v : Mor c.delta T} :
    (∀ a, c.β a ≫ₐ t = c.β a ≫ₐ v) → t = v

structure Atlas (d : Deal x y M) where
  cell : ∀ i j Ω, Cell d i j Ω

open Filter Topology in
structure Accounts (r : Atlas d) (bank : Bank S) : Prop where
  kernel (i j Ω) : (r.cell i j Ω).f.ker = d.ker i j Ω
  credit (i j Ω) : bank (d.ker i j Ω) 0
  length (i j Ω) : len S (r.cell i j Ω).delta = d.mass i j Ω
  split (i j) : Splits (fun Ω => (r.cell i j Ω).β)
  universal (i j Ω) : Universal (r.cell i j Ω)
  cokers (i j Ω) (p : Finpartition Ω) :
    ∑ a ∈ p.parts, len S (r.cell i j a).f.range.quot = d.deficit i j p
  exhaust (i j Ω) :
    Tendsto (d.deficit i j (Ω := Ω)) atBot (𝓝 0)
  register (i j Ω) (p : Finpartition Ω) :
    bank (d.mask i j p) 0 ∧ len S (d.mask i j p).quot ≤ d.mass i j Ω

/-- A family of lifts, for x active. -/
structure Lifts (r : Atlas d) where
  offer : ∀ j (_ : M), d.OfferAt j
  display (i j Ω) :
    IsoA (x.real (r.cell i j Ω).delta) (x.view i (offer j Ω).tgt)

variable {r : Atlas d}

structure Pencil (d : Deal x y M) : Prop where
  preserves {i i'} (j Ω) (m : Move x i i') :
    (m.wire ▷ₐ y.wire j).push (d.ker i j Ω) ≤ d.ker i' j Ω

structure Shows (u : Lifts r) : Prop where
  source (i a) : (x.atom i).Pos (x.w a)
  target (i j Ω) : (x.atom i).Pos (u.offer j Ω).tgt
  realizes (i j Ω a) :
    x.real.map ((r.cell i j Ω).β a) ≫ₐ (u.display i j Ω).hom =
    (x.atom i).output ((u.offer j Ω).arrow a)
  spans (i j Ω) (s : Sb (x.view i (u.offer j Ω).tgt)) :
    (∀ a, ((x.atom i).output ((u.offer j Ω).arrow a)).range ≤ s) → s = ⊤
  respects {i i'} (j Ω) (m : Move x i i') (t) :
    (∀ a, (r.cell i j Ω).β a ≫ₐ t =
      (m.wire ▷ₐ y.wire j) ≫ₐ (r.cell i' j Ω).β a) →
    x.real.map t ≫ₐ (u.display i' j Ω).hom =
      (u.display i j Ω).hom ≫ₐ m.changeView.app _
  /-- Additionally, given a positive test booth with direct-complete price,
  these lifts subdivide even in the triangulated category. -/
  split [LiftAPI] (g : Booth x) :
    g.Good → g.price.DirectComplete → ∀ j, Splits (fun Ω => (u.offer j Ω).arrow)
  /-- In the same circumstances there's even descent to induce arrows
  on lifts. -/
  descent [LiftAPI] (g : Booth x) :
    g.Good → g.price.DirectComplete →
      ∀ j Ω T, (∀ i, (x.atom i).Pos T) →
      ∀ b : M → Mor (x.w (y.wire j)) T,
        (∀ i, ∃ t, ∀ a, (x.atom i).output ((u.offer j Ω).arrow a) ≫ₐ t =
          (x.atom i).output (b a)) →
        ∃! v, ∀ a, (u.offer j Ω).arrow a ≫ₐ v = b a

def Lifts.liftRegister (u : Lifts r) (j) {Ω} (p : Finpartition Ω) :
    Mor (x.w (y.wire j ⊗ₒ reg S p.parts)) (u.offer j Ω).tgt :=
  ((u.offer j Ω).enter p).arrow

structure PhaseBounds (u : Lifts r) (g : Booth x) : Prop where
  source (a) : g.price.Ioc (-5/100) (5/100) (x.cat.unpack (x.w a))
  target (j Ω) : g.price.Ioc (-5/100) (5/100) (x.cat.unpack (u.offer j Ω).tgt)
  bound (j Ω) : g.price.mass (x.cat.unpack (u.offer j Ω).tgt) ≤
    (1/250) * d.mass g.box j Ω
  fibre (j Ω) (p : Finpartition Ω) {F} {f : Mor F _} :
    x.cat.tri f.untri (u.liftRegister j p).untri →
    g.price.Ioc (-105/100) (5/100) (x.cat.unpack F) ∧
    ∀ l : g.Label,
      let i := g.idx l
      Above (x.view i) (-1) (x.cat.unpack F) ∧
      Below (x.view i) 0 (x.cat.unpack F) ∧
      len x.coeff (obs (x.view i) (x.cat.unpack F) 1) = d.deficit i j p

/-- Register kernel before realization: `d.mask`, the direct sum of
the cell kernels (intersecting pullbacks along register projections).
The colength of the image in the lift target is the same as the
cokernel sum. Each component of this lift is the corresponding β,
by definition of `enter`. -/
structure Positive (u : Lifts r) : Prop where
  display (i j Ω) (p : Finpartition Ω) :
    let v := (x.atom i).output (u.liftRegister j p)
    v.ker = x.real.sub (d.mask i j p) ∧ len x.coeff v.range.quot = d.deficit i j p
  prices (g : Booth x) : g.Good → PhaseBounds u g

/-- Lift package, first orientation. -/
def Side (d : Deal x y M) (bank : Bank S) : Prop :=
  Pencil d ∧ ∃ r : Atlas d, Accounts r bank ∧
    ∃ u : Lifts r, Shows u ∧ Positive u

/-- Lift package. Includes both orientations; their passive data
identify canonically by universality. -/
structure Witness (d : Deal x y M) (bank : Bank S) : Prop where
  left : Side d bank
  right : Side d.swap bank

end OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive
