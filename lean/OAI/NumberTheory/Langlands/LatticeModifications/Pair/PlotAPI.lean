module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.HubScalar

/-!
# Plotting paired values

Main categorical theorem for P4 pairing exchange, P5 detection.
This file is the API statement, not the proof.

## Summary

Suppose a deal covers on the X side. On the Y side we fix a good booth
and a quoted charge; also fix the offset mask.
The theorem gives a **linear functional on readings on X-objects**.

* Taking an atom of X gives a Y-active assembly in our mask. The
  Y-charge on this object is the linear functional at the Euler reading
  of the X atom. In particular, Euler interpolation laws hold!
* Pairing values against horizontal X-charges are the same linear
  functional at the X-charge pulled back (more precisely, they're evaluations
  of the functional at common charges on overlaps, as specified here).

For instance in the paid exchange argument, X pays an extra exceptional
order; plot for X against the chosen Y-charge. The paid Euler polynomial
sent through the functional exactly plots the Y-charge of the active
assemblies. Pairing at the ordinary scene against the capped center charge
is evaluation, on that plotted polynomial, of the normal prescription.

## Simplification

We won't need multi-axis grids for this. Use the coverage property: for
any finite set of desired X Euler readings and any finite set of overlap
atoms, choose a large price far away at which these can all be recovered
from positive grids (e.g., by a ray through each one, slopes nearly
parallel). Use whichever masking partitions we need. Listening to a
Y-program in X gives an object common across all these grids; the exact
choice of prices away from our finite set does not matter. Finite-error
arguments let us plot all readings simultaneously.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

universe u v w

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]

/-- A host for comparing across an overlap.

In a paid argument the host may be the collapsed-price book, with
a charge with the through bound on this book.
-/
structure Landing (S : Ac.{0}) where
  cat : TriCat.{0}
  price : Price cat
  w : AF S cat.ac
  shape : Format
  coeff : Ac.{0}
  [abel : Abel coeff]
  [measured : Measured coeff]
  screen : Screen shape cat coeff

attribute [instance] Landing.abel Landing.measured

variable {x : Hall.{u} S} {y : Hall.{v} S} {z : Hall.{w} S}
  {M : Type} [GeneralizedBooleanAlgebra M]

/-- Map to landing; identifies readings at the overlap. -/
structure Port (x : Hall S) (h : Landing S) where
  send : AF x.cat.ac h.cat.ac
  seed : AI (x.w.seq send) h.w
  idx : h.shape.Label → x.ix
  ext : h.shape.Label → AF x.coeff h.coeff
  compare (i) : AI ((x.view (idx i)).seq (ext i)) (send.seq (h.screen.view i))

namespace Port

variable {h : Landing S} (p : Port x h)

def obj (z : x.cat) : h.cat := h.cat.unpack (p.send (x.cat.pack z))

structure Good : Prop where
  scale (i) : (p.ext i).Scales 1
  shift (z j) : Nonempty
    (IsoA (h.cat.pack (p.obj (x.cat.shift z j))) (h.cat.pack (h.cat.shift (p.obj z) j)))

def run (i) (a : S) :
    IsoA (p.ext i (x.real (x.wire (p.idx i) ⊗ₒ a))) (h.screen.view i (h.w a)) :=
  ((p.ext i).iso ((x.atom _).run a)).trans (((p.compare i).app _).trans
    ((h.screen.view i).iso (p.seed.app a)))

def render (i) {a : S} (U : Sb (x.wire (p.idx i) ⊗ₒ a)) :
    Sb (h.screen.view i (h.w a)) :=
  (p.run i a).hom.push ((p.ext i).sub (x.real.sub U))

/-- Contact kernel read on the overlap (also with extra battery). -/
def link (d : Deal x y M) (i j) (Ω : M) (B : S) :
    Sb (h.screen.view i (h.w (B ⊗ₒ y.wire j))) :=
  p.render i (amp B (d.ker (p.idx i) j Ω))

end Port

/-- Compatibility condition. The overlapping positive-grid format has to
project on the common landing. The atoms used by the second port must
occur in the booth `e`. Require matching contact kernels rendered
under these comparisons. -/
structure Overlap (d : Deal x y M) (d' : Deal z y M) (e : Booth z)
    {h : Landing S} (p : Port x h) (q : Port z h) : Prop where
  projects : h.screen.Projects h.price
  left : p.Good
  right : q.Good
  within i : ∃ k, q.idx i = e.idx k
  eq (i j ω B) : len S B = 1 → p.link d i j ω B = q.link d' i j ω B

def Landing.Bounded (h : Landing S) (χ : h.cat → ℝ) : Prop :=
  IsCharge χ ∧ ∃ C, ∀ T, |χ T| ≤ C * h.price.mass T

/-- The interpolation conclusion. Here the Hall indexing universe of
endpoints is specified by the third universe parameter. -/
structure Deal.Plot (d : Deal x y M) (bank : Bank S)
    (b : Booth y) (ψ : y.cat → ℝ) (Ω : M)
    (f : (x.cat → ℝ) →ₗ[ℝ] ℝ) : Prop where
  /-- Euler values read charges on assemblies with X passive (Y active). -/
  atom {i} {a : d.swap.OfferAt i} :
    d.swap.Offered Ω a → f (x.atom i).euler = ψ (y.cat.unpack a.tgt)
  /-- Horizontal paired readings. -/
  pair {z : Hall.{w} S} {d' : Deal z y M} {e : Booth z}
    {h : Landing S} {p : Port x h} {q : Port z h}
    {χ : h.cat → ℝ} {L} :
    d'.Good bank → e.Good → Overlap d d' e p q →
    h.Bounded χ → Quotes bank e.station (χ ∘ q.obj) L →
    f (χ ∘ p.obj) = d'.pair e b (χ ∘ q.obj) ψ Ω

class PlotAPI : Prop where
  exists_plot {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
    {x : Hall.{u} S} {y : Hall.{v} S} {M : Type} [GeneralizedBooleanAlgebra M]
    {d : Deal x y M} {bank : Bank S} {b : Booth y} {ψ : y.cat → ℝ} {K} (Ω : M) :
    d.Good bank → x.Covers → b.Good → Quotes bank b.station ψ K →
    ∃ f, Deal.Plot.{u,v,w} d bank b ψ Ω f

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
