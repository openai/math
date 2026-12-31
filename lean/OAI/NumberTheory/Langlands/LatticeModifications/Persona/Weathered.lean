module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Base
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Sunny

/-!
# Clearance in an actual terrain

Groups the palette conditions we will require at the Era terminal.
In particular the slot-ray light levels for X and Y agree at
`S.clock.totalDim`, and the site has clearance at **the card
itself**, independent of higher thresholds at which one may have
performed episode alignment.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona

open LatticeModifications Lander Author Clearance
open ArithmeticShtukas Latitude Mountain
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V : Vox R p C} {x : Tape P V}
  {b : Album x U}

variable (a : Persona b y)

abbrev layout (o : Thermo a.twin) : Mandate.Layout a.site :=
  ⟨o.X.ray,o.Y.ray,o.card.C⟩

/-- Stationary appointment clearance at a terrain. Year authority
(Mail) independent; no fee, mask, aperture, bid or requests here. -/
structure Weathered (D : Domain S.clock) (o : Thermo a.twin) : Prop where
  ci : U.CI
  playing : a.Playing
  degree : o.d = S.clock.totalDim
  i : o.X.hub = a.site.i
  j : o.Y.hub = a.site.j
  ordered : Ordered D o.card
  sunny : Sunny D (a.layout o)
  /-- Keep rational velocity for use with plot access. -/
  rational : a.site.s.Rational

namespace Weathered

variable {a} {D : Domain S.clock} {o : Thermo a.twin} (h : a.Weathered D o)
include h

lemma clear : a.site.Clear o.card.g :=
  h.ordered.clear h.playing.good h.sunny.blue

lemma good : (a.layout o).Good :=
  h.sunny.good h.ordered h.playing.good rfl

lemma full : (a.layout o).Full D.μ :=
  h.sunny.full h.ordered.domain

lemma ready : o.Ready (fun _ => S.clock.totalDim) := by
  refine ⟨h.playing.twin_good, h.good.pos_x, h.good.pos_y, ?_, ?_,
    h.ordered.g_pos, h.ordered.C_pos,
    h.ordered.wide_rat (h.sunny.red.right.base o.Y.hub)⟩
  · change a.site.X.light _ = _
    rw [Supply.Face.light, h.playing.good.left, Finset.sum_singleton, h.degree]
  · change a.site.Y.light _ = _
    rw [Supply.Face.light, h.playing.good.right, Finset.sum_singleton, h.degree]

end Weathered

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
