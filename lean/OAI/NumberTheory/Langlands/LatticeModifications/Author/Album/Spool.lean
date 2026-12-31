module

public import OAI.NumberTheory.Langlands.LatticeModifications.HatchJacket

/-!
# Unspooling albums

Fix an admitted year photograph. Take an outer family of
year albums with width growing; take the *same* photo on
each. Looking ahead to the Ward merger, this file sets
notation for that width spool.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album

open Supply Filter Lander Emission
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {border : Legend.Patch l}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {b : Album x U} {a : b.Snap} {p₀ : a.Photo}

/-- Repeat a snapshot across albums. -/
abbrev Snap.reshoot (a : b.Snap) (b' : Album x U) : b'.Snap :=
  ⟨a.y, a.t, a.d, a.m, a.flap⟩

abbrev Snap.Photo.reshoot (p₀ : a.Photo) (b' : Album x U) :
    (a.reshoot b').Photo :=
  ⟨p₀.j, p₀.g, p₀.B, p₀.stage⟩

lemma Snap.Photo.Admitted.reshoot (hp : p₀.Admitted border) (b' : Album x U) :
    (p₀.reshoot b').Admitted border :=
  let ⟨_,h,i⟩ := hp.focus
  ⟨⟨_, ⟨h.fits, h.under, h.ok, h.back⟩, i⟩, hp.covers, hp.active⟩

structure Spool (x : Tape P D) (U : UFrame I) (V : UFrame J) where
  frame : J → Album x U

namespace Spool

open CategoryTheory.Langlands

variable (r : Spool x U V)

abbrev width (j : J) := (r.frame j).W

abbrev widths (i : Σ _ : J, I) := r.width i.1

abbrev years := P.film.years r.widths

abbrev buttons : r.years.Buttons := P.buttons r.widths

abbrev records (_r : Spool x U V) (a : b.Snap) :
    (s.theme (Σ _ : J, I)).Records :=
  fun i => a.m i.2

abbrev split (_r : Spool x U V) :
    (V.bind (fun _ => U)).Reindex (V.bindConst U) :=
  .id _

abbrev grade (_r : Spool x U V) (_ : ℕ) := S.clock.totalDim

abbrev shot (p₀ : a.Photo) (j : J) := p₀.reshoot (r.frame j)

variable [LocalCore C] [SemTensor C] [TailTensor C]

structure Turning (border : Legend.Patch l) : Prop where
  inner : U.CI
  outer : V.CI
  frames : ∀ᶠ j in V.f, (r.frame j).Enlisted border
  wide : Tendsto r.width V.f atTop

variable {H : Fleet R p} (mail : x.Mailbox H border)

abbrev schedule (mail : x.Mailbox H border) (v : J → Hours U) (V : UFrame J) :
    Spool x U V :=
  ⟨fun j => mail.album (v j)⟩

lemma turning_schedule (v : J → Hours U) (u : U.CI) (c : V.CI)
    (hw : Tendsto (fun j => (v j).W) V.f atTop) :
    (schedule mail v V).Turning border :=
  ⟨u,c,.of_forall fun _ => mail.roster _,hw⟩

lemma exists_turning (mail : x.Mailbox H border) (u : U.CI) (c : V.CI)
    {W : J → ℝ} (hw : Tendsto W V.f atTop) (ge : ∀ j, 1 ≤ W j) :
    ∃ r : Spool x U V, r.Turning border ∧ r.width = W :=
  ⟨_, turning_schedule mail (fun j => Hours.byCI U (W j) (ge j)) u c hw, rfl⟩

end Spool
end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album
