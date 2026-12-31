module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Base

/-!
# Pair stance in an actual year

Specializing the binary peak appointment to the actual, **fixed-width**,
**fixed-terrain** stage. This layer contains
only the data pinning which stage. No crown, clearance constants, mask,
roles or requests; the calling layers can vary these.

`Playing` is local readiness – relative to deployments endorsing this
tape, etc. It's a starting point, not a claim of payout!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lander Supply Author Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {b : Album x U}

/-- A horizontal two-slot stance. The wide fiscal widths are on `b`; the
bare years `b.run.years` are at one common nominal width. -/
structure Persona (b : Album x U) (y : ℕ → S.QuakeShape) where
  site : Mandate.Site l y
  stay : site.s.Stays site.t.venue
  d : Deck U
  m : (s.theme I).Records

namespace Persona

variable (a : Persona b y)

abbrev twin : Stereo.Twin := ⟨a.site.s.x, a.site.s.y, a.site.X, a.site.Y⟩

abbrev snap : b.Snap :=
  { y := y, t := a.site.t, d := a.d, m := a.m }

/-- Enough to specialize actual stage licenses. (In particular, for deck
epochs; no further seasonal requirements at fixed terrain.) -/
structure Playing : Prop where
  good : a.site.Good
  w : 1 ≤ b.W
  high (i) : b.W ≤ b.e i
  deep : Tendsto b.e U.f atTop
  ok : (P.film.patch fun _ => a.site.t).OK a.d a.m
  covers : a.d.Covers a.site.F
  under : ∃ f, a.d.Under f ∧ Terrain.Fits f a.site.t

lemma nonempty : a.site.F.Nonempty := ⟨_,a.site.i'.2⟩

namespace Playing
variable {a} (h : a.Playing)
include h

lemma twin_good : a.twin.Good := ⟨h.good.sane.diff,h.good.left,h.good.right⟩

lemma clear : ∃ f, a.snap.Clear f ∧ a.site.F ⊆ f := by
  obtain ⟨f,u,v⟩ := h.under
  refine ⟨f, ⟨v, ?_⟩, u.covered h.covers⟩
  exact {
    under := u
    ok := h.ok
    winter := (v.const U).seasonIn _
    pos := one_pos.trans_le h.w
    high := h.high
    deep := h.deep
    back := fun _ => rfl
  }

lemma age {q} (w : P.Warm q) {g : Face} (n : g.Nonempty) (s : g ⊆ a.site.F) :
    b.run.years.Age U b.run.buttons (fun _ => q.d) a.d g a.m := by
  obtain ⟨f,u,v⟩ := h.under
  have hearth := w.hearth (e := fun _ => b.W) (v.const U).season (.of_forall (fun _ => h.w))
  exact hearth.lights u ((v.const U).seasonIn _) h.ok n (fun _ i => s.trans (h.covers _ i))

lemma age_here {q} (w : P.Warm q) :
    b.run.years.Age U b.run.buttons (fun _ => q.d) a.d a.site.F a.m :=
  h.age w a.nonempty (by exact le_rfl)

end Playing

/-- We fix one shade for each pair of lamps. -/
def muse {B : Bench} (w n : PIT.Lamp B) : w.Shade n :=
  Classical.epsilon PIT.Lamp.Shade.Sound

abbrev shade (i : I) := muse ((b.run.paid a.m).lamp i) (b.run.years i).lamp

lemma shade_sound (h : b.run.Ground) (i : I) : (a.shade i).Sound :=
  Classical.epsilon_spec (h.shade i)

end Persona
end OAI.NumberTheory.Langlands.LatticeModifications
