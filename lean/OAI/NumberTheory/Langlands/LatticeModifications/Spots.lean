module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Direct
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionSector
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.LatticeModifications.Hours

/-!
# Where a visible face is under cover at the actual terminal frame

Given fixed terrain, a film can be used on any deck on that frame,
not just its default endpoint.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

namespace Rush.Film

open Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape}
  {K : Ac.{0}} [Tensor K] {s : Script}

/-- A booth will issue wages at these positions. -/
structure Spots (q : Film l K s) (t : Terrain l y) (g : Face)
    (d : Deck frame) (m : (s.theme Index).Records) : Prop where
  roof : ∃ f, t.Fits f ∧ d.Under f
  covers : d.Covers g
  ok : (q.patch fun _ => t).OK d m

variable {q : Film l K s} {t : Terrain l y} {g g' : Face}
  {d : Deck frame} {m : (s.theme Index).Records}

lemma Spots.fits (a : q.Spots t g d m) : t.Fits g :=
  let ⟨_,fit,u⟩ := a.roof
  fit.mono (u.covered a.covers)

lemma Spots.mono (a : q.Spots t g d m) (h : g' ⊆ g) : q.Spots t g' d m :=
  ⟨a.roof, fun b hb => h.trans (a.covers b hb), a.ok⟩


variable {δ : TempoBand frame} {f f' : Face}

lemma spots_station (ng : g.Nonempty) (fit : t.Fits f)
    (st : (((q.patch fun _ => t).sector frame g f).zone δ).Station d f' m) :
    q.Spots t g d m := by
  have c : d.Covers g := by
    intro a ha
    obtain ⟨_,lo,_,eq⟩ := st.small a ha
    rw [← eq]
    exact lo.1
  refine ⟨⟨f, fit, ?_⟩, c, st.works⟩
  refine ⟨st.valid, st.top.imp fun _ h => h.1, fun a ha => ng.mono (c a ha), ?_⟩
  intro a ha
  obtain ⟨_,lo,_,eq⟩ := st.small a ha
  rw [← eq]
  exact lo.2

lemma spots_pad (ng : g.Nonempty) (fit : t.Fits f)
    {i : (s.theme Index).Pad frame}
    (hi : (q.patch fun _ => t).Fits δ g f i) :
    q.Spots t g {i.card} i.data :=
  spots_station ng fit hi


/-- The canonical pad is available over larger palettes as well.
We state this for the widest band. -/
structure Evergreen (q : Film l K s) : Prop where
  pad {y : _} {t : Terrain l y} {g f f' : Face} :
    g.Nonempty → g ⊆ f → f ⊆ f' → t.Fits f' →
    (q.patch fun _ => t).Fits ⊤ g f' (q.pad f t)

lemma Evergreen.spots (h : Evergreen q) (ng : g.Nonempty) (le : g ⊆ f)
    (fit : t.Fits f) :
    q.Spots t g {(q.pad f t).card} (q.pad f t).data :=
  spots_pad ng fit (h.pad ng le le_rfl fit)

end Rush.Film

/-! ## Booth at fixed width, with snapped records -/

open Author Rush Supply Lander

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

variable {y : ℕ → S.QuakeShape} {W : ℝ}

abbrev Rush.boothHours (h : 1 ≤ W) : Hours frame where
  W := W
  e i := max W (pawn i)
  ge := h
  high _ := le_max_left _ _
  deep := (Hours.after W h pawn pawn_top).deep

namespace Lander.Tape.Slot

variable (o : x.Slot H) (h : 1 ≤ W)

/-- Year album, using fiscal width tending to infinity before final tempo. -/
abbrev booth := o.album (boothHours h)

abbrev snap (t : Terrain l y) (d : Deck frame)
    (m : (s.theme Index).Records) : (o.booth h).Snap where
  y := y
  t := t
  d := d
  m := m

abbrev stop (t : Terrain l y) (i : (s.theme Index).Pad frame) :=
  o.snap h t {i.card} i.data

lemma booth_range : (o.booth h).Range :=
  o.range _

lemma focus {t : Terrain l y} {d : Deck frame}
    {m : (s.theme Index).Records} {g : Face} (sp : P.film.Spots t g d m) :
    ∃ f, (o.snap h t d m).InFocus f :=
  let ⟨f, fit,u⟩ := sp.roof
  ⟨f, fit,u,sp.ok,fun _ => rfl⟩

end Lander.Tape.Slot
end OAI.NumberTheory.Langlands.LatticeModifications
