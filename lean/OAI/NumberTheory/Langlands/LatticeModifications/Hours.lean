module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album

/-!
# Prescribing an album

Pure syntax for width-qualified actual years.

Take `b : Album x U`, `r : b.Range`. If you prefer prescribing
hours `v` as raw data, use `Slot.album v`; this also lets one keep
the fleet fixed. Both perspectives are over the exact same
width-qualified cases, `Slot.album (b.hours r)` definitionally
`b`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Supply Lander Author
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

namespace Author

structure Hours (U : UFrame I) where
  W : ℝ
  e : I → ℝ
  ge : 1 ≤ W
  high : ∀ i, W ≤ e i
  deep : Tendsto e U.f atTop

namespace Album

variable (b : Album x U)

structure Range : Prop where
  ge : 1 ≤ b.W
  high : ∀ i, b.W ≤ b.e i
  deep : Tendsto b.e U.f atTop

def hours (r : b.Range) : Hours U := ⟨b.W, b.e, r.ge, r.high, r.deep⟩

end Album

namespace Hours

/-- Hours of any given width with any diverging schedule. -/
def after (W : ℝ) (ge : 1 ≤ W) (e : I → ℝ) (h : Tendsto e U.f atTop) : Hours U where
  W := W
  ge := ge
  e i := max W (e i)
  high _ := le_max_left _ _
  deep := tendsto_atTop_mono (fun _ => le_max_right _ _) h

/-- Hours at any prescribed short width. -/
def byCI (U : UFrame I) [U.CI] (W : ℝ) (ge : 1 ≤ W) : Hours U :=
  after W ge _ (tendsto_natCast_atTop_atTop.comp (UFrame.CI.exists_tendsto U).choose_spec)

end Hours
end Author

namespace Lander.Tape

structure Slot (_x : Tape P D) (_H : Fleet R p) : Prop where
  lit {I : Type} {U : UFrame I} (v : Hours U) : (background P v.W v.e).Lit

namespace Slot

abbrev album (h : x.Slot H) (v : Hours U) : Album x U :=
  ⟨H, v.W, v.e, h.lit v⟩

theorem range (h : x.Slot H) (v : Hours U) : (h.album v).Range :=
  ⟨v.ge, v.high, v.deep⟩

end Slot
end Lander.Tape

namespace Author.Album

variable {b : Album x U}

namespace Snap

/-- Conditions purely on the snapshot: terrain fits the prescribed
face, deck under that face, approved records, and the tray of the
record used for actual sparks matches that of the deck. The last
condition holds definitionally for standard (`flap` defaulted) snaps.
-/
structure InFocus (a : b.Snap) (f : Face) : Prop where
  fits : Terrain.Fits f a.t
  under : a.d.Under f
  ok : (P.film.patch (fun _ => a.t)).OK a.d a.m
  back (i) : (a.shooting.back i).tray = a.d.tray i

variable {a : b.Snap} {f : Face}

theorem InFocus.clear (h : a.InFocus f) (r : b.Range) : a.Clear f where
  fits := h.fits
  booked :=
    ⟨h.under, h.ok, (h.fits.const U).seasonIn _, lt_of_lt_of_le zero_lt_one r.ge,
      r.high, r.deep, h.back⟩

theorem Clear.inFocus (h : a.Clear f) : a.InFocus f :=
  ⟨h.fits, h.booked.under, h.booked.ok, h.booked.back⟩

end Snap

/-- Put the album year into effect in the season of the snapshot. -/
theorem Range.hearth {y} {t : Terrain l y} {f : Face}
    (h : b.Range) (warm : P.Warm (b.H.ore S)) (ht : Terrain.Fits f t) :
    Hearth (b.H.ore S) U f (fun _ => t) (P.actors I) (b.run.views)
      (P.film.patch (fun _ => t)) :=
  warm.hearth (ht.const U).season (.of_forall fun _ => h.ge)

/-- Bare aisle, available even without calendar credentials/coverage.
-/
theorem Range.lights {y} {t : Terrain l y} {f : Face} {d : Deck U}
    (h : b.Range) (warm : P.Warm (b.H.ore S))
    (ht : Terrain.Fits f t) (under : d.Under f) :
    Lights (b.H.ore S) (P.actors I) (b.run.views) d (P.film.patch (fun _ => t)) :=
  (h.hearth warm ht).lights under ((ht.const U).seasonIn d.epoch)

end Author.Album
end OAI.NumberTheory.Langlands.LatticeModifications
