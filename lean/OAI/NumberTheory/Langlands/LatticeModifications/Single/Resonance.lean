module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career
public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Leaf

/-!
# Resonance on an earlier face

Here `Career.Resonates` (cf. `Stereo.Career`) passes to a narrowing
*on the same records*. This is for reading on earlier faces (`pair:exchange`).

Indeed, its clauses about focal stickers or valid buoys restrict:
those tested at the narrower face still count at the original face.
The narrowing (`Leaf`) shrinks the shape but retains all slots, so
conditions like marker slot equalities still work. We can also narrow
the width predicate (`wide`) and only need to preserve `μ` (for
`Audited`) on this narrower domain. Data like the diary and stipend
are unchanged definitionally.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

open Supply PIT Stereo Cuisine.Tide
open scoped Ac

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {shop : g.Shop}
  {I : Type} {W : I → WireSys B.N} {U : UFrame I}
  (K : Career shop U W)

/-- Change the face only (same studio and records). -/
abbrev cut (f : Face) : Career shop U W :=
  { K with f }

variable {f : Face}

private lemma widenFocal (e : Leaf f K.f) {t : Sticker I}
    (h : t.Focal (cut K f).st) : t.Focal K.st where
  toMark := e.mark (m := K.m) (U := U) h.toMark
  plain := h.plain
  forMark := h.forMark.mono fun _ hi => e.for_marker hi
  strip := h.strip
  roleSpare := h.roleSpare
  same := h.same

private lemma widenValid (e : Leaf f K.f) {t : Buoy I B.N.op}
    (h : t.Valid (cut K f).lot) : t.Valid K.lot :=
  ⟨widenFocal K e h.focal, h.holds⟩

private lemma cutRuns (e : Leaf f K.f) (h : K.Runs) : (cut K f).Runs where
  ci := h.ci
  ready := h.ready
  sound := h.sound
  keyed := h.keyed
  pos t a := h.pos t (widenFocal K e a)
  fee t a := h.fee t (widenValid K e a)

variable {K} [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {M : Meeting S W} {wide narrow : Qty → Prop}
  {μ μ' : Qty → ℝ} {k : K.Draft}

/-- Restrict resonance to an earlier face and narrower width predicate,
keeping the very same inlay function. -/
theorem Leaf.resonates (e : Leaf f K.f) (w : K.Resonates M wide μ k)
    (s : ∀ x, narrow x → wide x) (p : ∀ x, narrow x → μ' x = μ x) :
    (cut K f).Resonates M narrow μ' ⟨k.k⟩ where
  runs := cutRuns K e w.runs
  audited t c := by
    rw [p _ c.1]
    exact w.audited t ⟨s _ c.1, widenFocal K e c.2⟩
  collects t c := w.collects t ⟨s _ c.1, widenFocal K e c.2⟩
  voices t d v := w.voices t (s _ d) (widenValid K e v)

end OAI.NumberTheory.Langlands.LatticeModifications.Single
