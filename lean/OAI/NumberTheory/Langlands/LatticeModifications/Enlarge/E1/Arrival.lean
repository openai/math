module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1.Endpoint
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.PostalBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Flame

/-!
# E1 at stamped destinations

Syntax for reading via the chosen stamps and appointed evaluations.
Used by the comparison theorem.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1

open _root_.CategoryTheory DG
open scoped Ac

set_option autoImplicit false

-- reduce defeq costs
set_option backward.isDefEq.lazyProjDelta false

open Licence Lab

variable {ι : Type} [Fintype ι] {U : Studio ι}
variable {m : Seal.Mode}

variable {V : (orthant ι).Venue} {g : U.seed.Rep V.C.Obj}

/-- All appointments for measuring at the destination. -/
structure Arrival (d : ι → ℕ) {s : Stamp U} (p : Posted s (orthant ι) m V g) where
  good : s.Good 1
  matchesRaw : s.Matches
  pin : p.Pin
  a : Measure s.heart
  w : Watch d a.Y.metal (s.roll.post a.Y.up)
    (s.address (orthant ι) m).P.price ((s.studio.stage (orthant ι)).gen m)

namespace Arrival

variable {d : ι → ℕ} {s : Stamp U} {p : Posted s (orthant ι) m V g}
variable (r : Arrival d p)

abbrev endpoint : Endpoint V U.heart where
  toMail := p.mail
  toMeasure := r.a.pre (v := s.ink) ⟨r.good.exact, r.good.mass, zero_le_one⟩
  shows := p.shows
  test := U.test
  view := r.w.view

/-- Stamped raw reading. For Measure from a gauge and
Watch with its view and chart, recovers Ready.snap. -/
abbrev snap (i t) (h : s.roll.live i t) :
    IsoA (r.endpoint.Γ t (((s.studio.stage (orthant ι)).gen m).obj i))
      (r.a.loc (s.roll.obj i t)) :=
  (r.a.h0.iso (acIso (r.w.iso i t h))).trans (r.a.settle.app _)

abbrev raw (i t) (h : U.roll.live i t) :
    IsoA (s.roll.obj (s.inc.obj i) t) (s.ink (U.roll.obj i t)) :=
  let z := r.matchesRaw.iso i t (r.good.live h)
  ⟨z.inv, z.hom, z.inv_hom_id, z.hom_inv_id⟩

/-- Reading on *original* generators of U measured after the enlargement.
Uses snap (stamped raw reading), via the given generator pin
and the given match of rolls. -/
abbrev frame (i t) (h : U.roll.live i t) :
    IsoA (r.endpoint.Γ t (r.endpoint.j (g.obj i)))
      (r.endpoint.loc (U.roll.obj i t)) :=
  ((r.endpoint.Γ t).iso (acIso (r.pin.atObj i))).trans <|
    (r.snap _ t (r.good.live h)).trans (r.a.loc.iso (r.raw i t h))

end Arrival

section

variable [CanvasLaw] {d : ι → ℕ} {b : ℕ} {K : Heart}

abbrev gaugeWatch (v : U.Valid (orthant ι) b)
    {g : U.Gauge (orthant ι) m K}
    (s : g.view.Scales 1) (x : g.Ready) :
    Watch d g.Y.metal (U.roll.post g.ink.up)
      ((U.stage (orthant ι)).sec m).P.price ((U.stage (orthant ι)).gen m) where
  view := g.look
  display := (v.watch d (x.tails.toGood.withView s) x.chart).display
  frame := x.chart

variable {s : Stamp U} {p : Posted s (orthant ι) m V g}

/-- Use a gauge at the destination. Arrival.snap reads by its Ready.snap,
and evaluation by its Γ and beam. -/
abbrev Arrival.ofGauge
    (v : s.studio.Valid (orthant ι) b)
    (good : s.Good 1) (r : s.Matches) (pin : p.Pin)
    {f : s.studio.Gauge (orthant ι) m K}
    (h : f.view.Scales 1) (x : f.Ready) : Arrival d p :=
  ⟨good, r, pin, (Measure.paid x.tails).pre h, gaugeWatch v h x⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1
