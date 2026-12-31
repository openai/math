module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.TakeLaw.Take
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Retake.Braid
import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# An enhanced comparison for the repetition step

This strengthens the output of a step toward pairing's acceleration system.
Compare `Illum.Reflex.flashes`, `Illum.Reflex.echoes` and `Echoes.peer`.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Probe Emission Supply PIT Retake

section
variable [Gear.Gels] [RoofLaw]

-- The studio frame for a pencil is linked by lampTrace, and remains so
-- after regauging the film roll (changing its line maps off the live domain).
private lemma linkedStudio {ι σ : Type} [Fintype σ] {d : σ → ℕ}
    {U : Studio ι} {L : Lab ι} {n : Seal.Mode} {Y : Mint U.heart}
    {s : Lab.Stencil σ ι} (P : U.test.Pencil d s) (chart : U.Sightline L n Y)
    (x p) (u : (U.film P).live x p)
    (f : ∀ i, ∀ {x y}, (x ⟶ y) → ((U.film P).obj i x ⟶ (U.film P).obj i y))
    (hf : ∀ i, ∀ {x y} (k : x ⟶ y), (U.film P).live i x → (U.film P).live i y →
      (U.film P).map i k = f i k) :
    Linked Y (U.lamp L n Y P) { (U.film P) with map := f } ((U.stage L).gen n)
      x p u (.studio U L n Y (P.f.obj p)) (chart.iso x (P.f.obj p) u).hom :=
  ⟨regauge (chart.frame P) f hf, _, Gear.Gels.lampTrace L n Y P p,
    congrArg Iso.hom (chart.frame_iso P x p u)⟩

private lemma pierLinked {I : Type} [Serre.Available.{0}] [Db.Law] [DayLaw] [CastLaw]
    {f : Starlight} {U : UFrame I} {F : Face} {m : f.records I} {s c}
    (p : Pier f U F m s c) (a : StarFinder f U F m c) (x t) (u : p.roll.live x t) :
    Linked a.coin (p.lamp a) p.roll (f.bare U F m c).gen x t u
      (a.focus.gaze (p.tr.f.obj t)) (a.ready.step x (p.tr.f.obj t) u).hom := by
  have prep := linkedStudio (U := (f.bare U F m c).fol.studio) p.tr a.ready.chart x t
  have h := prep u p.roll.map
    (fun i {x y} g => p.age.choose_spec.prod.toStocked.cast.map i
      (p := p.tr.f.obj x) (q := p.tr.f.obj y) (p.valid.calibrated.go g))
  exact h
end

variable [Gear.Gels] [CanvasLaw] [CastLaw] [Bare.Hand]

section

variable {I J : Type} {U : UFrame I} {V : UFrame J} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} [Forge.DialLaw] [DayLaw] [BareLaw]
  (r : Reflex f U V) (a : r.A) (b : r.B)
  (c : Currency a.ready.tails b.ready.tails (f.slow r.r))

-- We apply the square at the same line in the two full-price anchors (`Pier`).
-- The tags are snap tags, linked to the anchor frames (compare `Pier.bridge`).
private lemma anchorMatch (t) (u : r.start.roll.live r.left.root t) :
    Match c.pays (a.focus.gaze (r.start.tr.f.obj t)) (.ofMap r.go)
      (b.focus.gaze (r.stop.tr.f.obj t)) r.reel.atSeat.hom
      (a.ready.snap r.left.root (r.start.tr.f.obj t) u).hom
      (b.ready.snap (r.seeds.obj r.left.root) (r.stop.tr.f.obj t) (r.seam.live u)).hom
      (r.seam.iso r.left.root t u).hom := by
  have v := r.start.age.choose_spec.prod.valid
  have w := r.stop.age.choose_spec.prod.valid
  have j := (Scene.Points.iff_at (v.bench _) (w.bench _) (Lab.Route.enters_id _)).mp r.points
  have high : (r.start.roll.post (us (f.slow r.r))).High := fun i => r.start.high i
  have old := pierLinked r.start a r.left.root t u
  have new := (pierLinked r.stop b (r.seeds.obj r.left.root) t (r.seam.live u)).pre
    r.seeds r.left.root
  have result := Retake.square c v.ready r.door r.seam (high.positive _) r.F.window_covers
    ((r.start.shines a).post a.ready.tails.metal c.shows)
    ((r.stop.shines b).comp (fun _ z => j.shows z))
    u old new
  exact result

-- At the two anchor eyes the wires literally repeat. `seam` uses the two
-- `rowIso` maps for its match between rolls. Incorporating them into the tags
-- yields a square with the literal repetition identification on the values.
private lemma anchorTrack {w} (h : r.F.White w) :
    let i := r.start.eye h
    let j := r.stop.eye h
    Track c.pays (a.focus.gaze i.p) (.ofMap r.go) (b.focus.gaze j.p) r.reel.atSeat.hom
      (a.chordate i).tag.hom (b.chordate j).tag.hom := by
  let i := r.start.eye h
  let j := r.stop.eye h
  have m := anchorMatch r a b c (Pier.path r.F r.s w) i.live
  have t := Match.rows (StarFinder.rowIso a.bound _ i.p i.live)
    (StarFinder.rowIso b.bound _ j.p j.live) m rfl
  exact t
end

/-- An enhanced comparison through repetition, with compatibility for
arbitrary songs at the destination. -/
public theorem takeLaw : TakeLaw where
  echo r a b c e l _ i _ h peer := by
    -- Peer the source viewer to the anchor eye, composing with the
    -- comparison that tracks the two anchor eyes.
    obtain ⟨j, g, matchTags⟩ := Track.peer peer (anchorTrack r a b c h)
    refine ⟨g, ?_⟩
    -- The tag match is compatible with arbitrary songs, via `harp_eq`
    -- on the peer and `hears` on the destination chordate.
    let dst := b.chordate (r.stop.eye h)
    have result := on_song r.r e (harp a.sharp l i e)
      (a.chordate (r.start.eye h)) j dst.tag
      (fun t => dst.view.map (r.right.song t)) dst.hears matchTags
    exact result

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
