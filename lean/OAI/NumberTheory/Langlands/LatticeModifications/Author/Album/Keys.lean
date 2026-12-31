module

public import OAI.NumberTheory.Langlands.LatticeModifications.HatchJacket
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.PrintLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise

/-!
# Using the mailbox

Angle Year Ink horizontal activation; and a short exhibition that
puts the payroll cameras to actual use at all prescribed decks.

Admission takes all OK records; in particular in this exhibition
their existence, deterministic default, and records-compatible
horizontal motion (here with terrain itself fixed) are theorems,
not preparatory assumptions.

No requirement that all horizontal maneuvers go by this exhibition.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.Filter Supply Lander Author
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

  {b : Album x U} {border : Legend.Patch l}

namespace Author.Album

open CategoryTheory.Langlands

variable {y : ℕ → S.QuakeShape} {t : Terrain l y} {d d' : Deck U} {f g g' : Face}

/-- Deterministic raw snapshot from deck and terrain alone.
Thus in particular does not look at which faces to photograph. -/
@[instance_reducible]
def glossy (b : Album x U) (t : Terrain l y) (d : Deck U) : b.Snap where
  y := y
  t := t
  d := d
  m := (P.film.patch (fun _ => t)).button d.tray

variable [LocalCore C] [SemTensor C] [TailTensor C]

namespace Enlisted

variable (h : b.Enlisted border)
include h

theorem glossy_focus (fits : Terrain.Fits f t) (under : d.Under f) :
    (b.glossy t d).InFocus f :=
  ⟨fits, under, Theme.Patch.ok_button under.valid
    ((h.toRange.hearth h.warm fits).can under fun _ _ => (fits.const U).seasonIn _), fun _ => rfl⟩

/-- Raw deck authority: unary wage photo from just palette,
deck placement & coverage, and geometric activity.
All widths/years already selected in advance; no after-the-fact
arithmetic ask in this criterion. -/
theorem glossy_admitted (fits : Terrain.Fits f t) (under : d.Under f)
    (p₀ : (b.glossy t d).Photo) (cov : d.Covers p₀.g)
    (active : p₀.stage.Active border t p₀.j) : p₀.Admitted border :=
  ⟨⟨_, h.glossy_focus fits under, under.covered cov⟩, cov, active⟩

/-- The record compatibility for comparing across these unary
uses horizontally within a terrain comes for free with the default.
Deck enlargement doesn't itself have to preserve coverage:
for comparing unary uses indeed prepare coverage on both ends.

We assume a common face bound `f`: the hypotheses for the larger
deck also bound the smaller by `Deck.Under.subset` (so the terrain
fit on a second face isn't needed here).
-/
theorem glossy_augment (fits : Terrain.Fits f t)
    (under : d'.Under f) (sub : d ⊆ d') (ne : d.Nonempty)
    (face : g ⊆ g') (slots : g.slots = g'.slots) :
    Theme.Records.Augment U g (b.glossy t d).m g' (b.glossy t d').m 1 := by
  have a := h.glossy_focus fits (under.subset sub ne)
  have a' := h.glossy_focus fits under
  have hearth := h.toRange.hearth h.warm fits
  exact a.ok.augments a'.ok under.valid face slots sub
    (Agenda.Agree.refl d _) one_pos (.of_factors (hearth.fueled.mono under.valid sub))

variable [U.CI] {a a' : b.Snap}

theorem visible (p₀ : a.Photo) (hp : p₀.Admitted border) :
    p₀.Visible border (fun _ => S.clock.totalDim) :=
  ⟨hp.session h.toRange, inferInstance, ⟨_, h.age_at hp⟩, rfl⟩

variable [Serre.Available.{0}] [PrintLaw] {p₀ : a.Photo} {p₁ : a'.Photo}

theorem page (hp : p₀.Admitted border) :
    p₀.Page (fun _ => S.clock.totalDim) :=
  (PrintLaw.ink h.folio).page (h.visible _ hp)

/-- Actual horizontal WT activation. Along terrain jogs and record
enlargements (in one CI-qualified album), we can cast horizontal
offers between these unary payoffs. -/
theorem link (hp : p₀.Admitted border) (hp' : p₁.Admitted border)
    {J : S.Jog} {r : ℝ}
    (jog : J.Runs p₀.g a.t a'.t p₀.j) (sub : a.d ⊆ a'.d)
    (rate : Theme.Records.Augment U p₀.g a.m p₁.g a'.m r) :
    p₀.Link p₁ J :=
  (PrintLaw.ink h.folio).link (h.visible _ hp) (h.visible _ hp')
    (h.neighbor hp hp' jog sub rate) rate

end Enlisted
end Author.Album
end OAI.NumberTheory.Langlands.LatticeModifications
