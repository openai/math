module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Keys
public import OAI.NumberTheory.Langlands.LatticeModifications.Lanes
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Ink.InkDeliver
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Delivers.CarrySquare

/-!
# Flying between given endpoints

Low ABI for arithmetic movement at the palette itself (also used
on the smaller side for comparisons to be followed by a visit to
a *larger* palette). A customer can use this in particular without
having first arranged globally consistent records, nor having touched
the receiving deck to add cards suggested by the source:
we can fly *to it*.

The bare-cost arrow given by the proof follows the actual track
changes; inverse changes throughout only use inverses of cofinal
arrows (so the arrow even is an isomorphism). Books do not enter its
choice; they can be called *for* such a bridge and receive compatible
payments on joint-charge legs.

Use `Author.Album.Enlisted.fly`.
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
  {a a' : b.Snap} {y y' : ℕ → S.QuakeShape}
  {t : Terrain l y} {u : Terrain l y'}
  {f g : Face} {j : ℕ} {J : S.Jog} {r : ℝ}

namespace Author.Album

open DG _root_.CategoryTheory _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

variable {B B' : Forecourt l} {O : B.Stage g} {O' : B'.Stage g}

namespace Snap

abbrev angle (a : b.Snap) (j : ℕ) (O : B.Stage g) : a.Photo :=
  ⟨j, g, B, O⟩

theorem Lane.admitted (h : a.Lane g) (ox : O.Active border a.t j) :
    (a.angle j O).Admitted border :=
  ⟨h.focus, h.covers, ox⟩

private def holds (border : Legend.Patch l) (j : ℕ)
    (O : B.Stage g) (x : Σ y, Terrain l y) : Prop :=
  O.Active border x.2 j

theorem active_congr (e : a.sight = a'.sight) :
    O.Active border a.t j ↔ O.Active border a'.t j :=
  (congrArg (holds border j O) e).to_iff

private theorem runs_congr {z z' : b.Snap}
    (e : a.sight = z.sight) (e' : a'.sight = z'.sight)
    (h : J.Runs g a.t a'.t j) :
    J.Runs g z.t z'.t j := by
  change J.Runs g z.sight.2 z'.sight.2 j
  rw [← e, ← e']
  exact h

variable [Serre.Available.{0}] {c : Seal.Mode}

/-- Bare ticket mode venue. -/
abbrev terminal (a : b.Snap) (g : Face) (c : Seal.Mode) :=
  (b.run.years.stage U).venue c g a.m

/-- Built from the actual bare maps for cofinal deck passes and
inverses thereof. The scalar labels travel along too. -/
inductive Journey (g : Face) (c : Seal.Mode) : (a a' : b.Snap) → ℝ →
    ((a.terminal g c).C ⟶ (a'.terminal g c).C) → Prop where
  | direct {a a' : b.Snap} {r} : Pass g a a' r →
      Journey g c a a' r (b.run.years.next U c g a.m g a'.m)
  | seq {a v a' : b.Snap} {r r' α β} :
      Journey g c a v r α → Journey g c v a' r' β →
      Journey g c a a' (r*r') (α ≫ β)
  | reverse {a a' : b.Snap} {α} :
      Journey g c a a' 1 α → [IsIso α] → Journey g c a' a 1 (inv α)

structure Over (g : Face) (a a' : b.Snap) (c : Seal.Mode) (r : ℝ)
    (ψ : (a.terminal g c).C ⟶ (a'.terminal g c).C) : Prop where
  passport : (a.terminal g c).Passport (a'.terminal g c) (.id g) r ψ
  iso : IsIso ψ
  journey : Journey g c a a' r ψ

/-- Fare passport lifting payments simultaneously for all
available pairs of wage angles here. Each payment comparison of
course uses its own offer credentials: wage-coherence on
**joint quote legs**, in the sense of Delivers. (Tracking
availability of such legs is the separate job of the geometric
side of the weight construction.) -/
structure Bridge (border : Legend.Patch l) (g : Face) (j : ℕ) (J : S.Jog)
    (a a' : b.Snap) (c : Seal.Mode) (r : ℝ)
    (ψ : (a.terminal g c).C ⟶ (a'.terminal g c).C) : Prop extends Over g a a' c r ψ where
  delivers {B B' : Forecourt l} {O : B.Stage g} {O' : B'.Stage g} :
    O.Active border a.t j → O'.Active border a'.t j →
    ((a.angle j O).bounty c).Delivers ((a.angle j O).compare (a'.angle j O') J)
      LinearMap.id ((a'.angle j O').bounty c) ψ r

theorem Over.comp {z : b.Snap} {r' : ℝ} {α β}
    (ha : Over g a a' c r α) (hb : Over g a' z c r' β) :
    Over g a z c (r*r') (α ≫ β) := by
  have := ha.iso
  have := hb.iso
  exact ⟨ha.passport.comp hb.passport, inferInstance, .seq ha.journey hb.journey⟩

private theorem Over.reverse {α} (ha : Over g a a' c 1 α) [IsIso α] :
    Over g a' a c 1 (inv α) :=
  ⟨by simpa only [inv_one] using ha.passport.inv, inferInstance, .reverse ha.journey⟩

end Snap

namespace Enlisted

open CategoryTheory.Langlands

open Snap

variable [Serre.Available.{0}] [U.CI]
  [LocalCore C] [SemTensor C] [TailTensor C] [DayLaw] [PrintLaw] [BookLaw] [SealLaw]
  (h : b.Enlisted border)

include h

private theorem bridge_pass (p : Pass g a a' r)
    (jog : J.Runs g a.t a'.t j) (c : Seal.Mode) :
    Bridge border g j J a a' c r (b.run.years.next U c g a.m g a'.m) := by
  obtain ⟨_, fx, _⟩ := p.source.focus
  obtain ⟨_, fx', _⟩ := p.target.focus
  have ag := h.age fx p.source.nonempty p.source.covers
  have ag' := h.age fx' p.target.nonempty p.target.covers
  have sale := (ag.sale c ag' p.rate).admit
  refine {
    passport := ?_
    iso := ag.incl_iso c ag' p.rate p.deck p.cofinal
    journey := .direct p
    delivers := fun ox oy => ?_ }
  · have here := sale.points.toPassport
    rw [Face.route_self] at here
    exact here
  · have x := p.source.admitted ox
    have y := p.target.admitted oy
    have near := h.neighbor x y jog p.deck p.rate
    have pay := (PrintLaw.ink h.folio).delivers (h.visible _ x) (h.visible _ y)
      near p.rate sale.admits
    rwa [← g.extendTo_self]


open Wall.Ordnance.ChartBook.Bounty

private theorem bridge_track (p : Track g a a') (c : Seal.Mode) (j : ℕ) :
    Bridge border g j .still a a' c 1 (b.run.years.next U c g a.m g a'.m) :=
  h.bridge_pass p.toPass
    (runs_congr (a := a) (z := a) (J := .still) (g := g) (j := j) rfl p.same
      ⟨rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩) c

omit h [U.CI] [LocalCore C] [SemTensor C] [TailTensor C]
  [DayLaw] [PrintLaw] [BookLaw] [SealLaw] in
private theorem rides {c : Seal.Mode} {ψ}
    (p : Bridge border g j .still a a' c 1 ψ)
    (ox : O.Active border a.t j) (oy : O.Active border a'.t j) :
    ((a.angle j O).bounty c).Carries ((a'.angle j O).bounty c) ψ 1 := by
  apply Delivers.carries
  refine Duet.enlarge (p.delivers ox oy) ?_
  rintro _ _ ⟨u, v, ⟨_, eq⟩, rfl, rfl⟩
  exact congrArg _ (eq_of_heq eq)

private theorem along (p : Sidestep g a a') (c : Seal.Mode) (j : ℕ) :
    ∃ ψ, Over g a a' c 1 ψ ∧
      ∀ {B : Forecourt l} {O : B.Stage g},
      O.Active border a.t j →
      ((a.angle j O).bounty c).Carries ((a'.angle j O).bounty c) ψ 1 := by
  obtain ⟨v, w, dx, dy, dz⟩ := p
  have x := h.bridge_track dx c j
  have y := h.bridge_track dy c j
  have z := h.bridge_track dz c j
  have := x.iso
  have := z.iso
  have over := x.toOver.reverse.comp (y.toOver.comp z.toOver.reverse)
  rw [mul_one, mul_one] at over
  refine ⟨_, over, ?_⟩
  intro B O oa
  have ov := (active_congr dx.same).mpr oa
  have ow := (active_congr dy.same).mp ov
  have oa' := (active_congr dz.same).mpr ow
  have s := ((h.page (dx.target.admitted oa)).pays c).toStable
  have w' := ((h.page (dy.target.admitted ow)).pays c).toStable
  have s' := ((h.page (dz.source.admitted oa')).pays c).toStable
  have right := (rides y ov ow).comp ((rides z oa' ow).inv one_ne_zero w') s'
  simpa only [inv_one, mul_one] using ((rides x ov oa).inv one_ne_zero s).comp right s'

theorem bridge (p : Maneuver g a a' r)
    (jog : J.Runs g a.t a'.t j) (c : Seal.Mode) :
    ∃ ψ, Bridge border g j J a a' c r ψ := by
  obtain ⟨v, w, dx, dy, step⟩ := p
  obtain ⟨α, x, carries⟩ := h.along dx c j
  obtain ⟨β, y, carries'⟩ := h.along dy c j
  have z := h.bridge_pass step (runs_congr dx.same dy.same jog) c
  have := y.iso
  have over := x.comp (z.toOver.comp y.reverse)
  rw [mul_one, one_mul] at over
  refine ⟨_, over, ?_⟩
  intro B B' O O' oa oa'
  have ov := (active_congr dx.same).mp oa
  have ow := (active_congr dy.same).mp oa'
  have s := ((h.page (step.target.admitted ow)).pays c).toStable
  exact Delivers.before (carries oa) (carries' oa') (by simp) (by simp) s (z.delivers ov ow)

/-- Horizontal wage bridge. Use on the same palette g; terrain may
change by any crossable jog here. (E.g., each lane may
also carry extra cards or colors;
use smaller covered palette as desired.)

No condition on palettes on either side beyond being the palette g
of interest in both lanes. The condition across-side about the deck
is merely that they have the same final tempo.
-/
theorem fly
    (la : a.Lane g) (la' : a'.Lane g) (tempo : a.lastTempo = a'.lastTempo)
    (cross : P.Crosses U g a.t a'.t r)
    (jog : J.Runs g a.t a'.t j) (c : Seal.Mode) :
    ∃ ψ, Bridge border g j J a a' c r ψ :=
  h.bridge (h.maneuver la la' tempo cross) jog c

end Enlisted
end Author.Album
end OAI.NumberTheory.Langlands.LatticeModifications
