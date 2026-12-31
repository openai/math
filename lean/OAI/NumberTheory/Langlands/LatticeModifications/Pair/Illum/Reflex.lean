module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Readout
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Stave
import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-! # Repeating an image -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open DG _root_.CategoryTheory Probe
variable {I J : Type} [Serre.Available.{0}]

structure Reflex (f : Starlight) (U : UFrame I) (V : UFrame J) where
  r : V.Reindex U
  F : Face
  m : f.records I
  c : Seal.Mode
  p : (f.years I).Buttons
  s : ℕ → ℕ
  again : (f.years I).Again r p s F m

namespace Reflex
variable {f : Starlight} {U : UFrame I} {V : UFrame J} (r : Reflex f U V)

abbrev n : f.records J := r.m.pull r.r
abbrev left := f.bare U r.F r.m r.c
abbrev right := f.bare V r.F r.n r.c
abbrev A [Db.Law] := StarFinder f U r.F r.m r.c
abbrev B [Db.Law] := StarFinder f V r.F r.n r.c

abbrev go : r.left.venue.C ⟶ r.right.venue.C :=
  (bareDepot f.K r.c).echo (f.years I) r.r r.F r.m
abbrev seeds := ((f.years I).reprise r.r r.F r.m).seeds r.F.plainHead.eff

section
variable [BareLaw]

theorem points : ((f.years I).scene U r.F r.m).Points
    r.c r.right.venue (.id _) (r.right.gen.pre r.seeds) 1 r.go :=
  (BareLaw.valid _ _).replayed r.again

def door : r.left.gen.post r.go.h ≅ r.right.gen.pre r.seeds :=
  r.points.gen.some

@[instance_reducible]
def reel : Matinee r.left.seed r.right.seed where
  play := acFunctor r.go.h
  atSeat := acIso (Graph.Rep.isoAt r.door r.left.root)

lemma plays (s : f.Song I) :
    r.reel.Sends (r.left.song s) (r.right.song (s ∘ r.r)) :=
  r.door.hom.naturality (r.left.note s)

end

variable [Forge.DialLaw]

abbrev start : Pier f U r.F r.m r.s r.c :=
  ⟨_,r.again.src,_,r.again.src.choose_spec.anchor⟩

abbrev stop : Pier f V r.F r.n r.s r.c :=
  ⟨_,r.again.tgt,_,r.again.anchor⟩

def seam [Bare.Hand] :
    (r.stop.roll.pre r.seeds).Match (r.start.roll.post (us (f.slow r.r))) := by
  let h := r.again.src.echoMatch (a := r.start.raw) r.r r.start.valid
  exact h

variable [DayLaw] [CanvasLaw]

variable [CastLaw] [BareLaw] [Db.Law] [Bare.Hand]

lemma flashes (a : r.A) (b : r.B) (t)
    (u : r.start.roll.live r.left.root t) :
    Spots r.reel ((r.start.gaze a t).seq (f.slow r.r)) (r.stop.gaze b t)
      ((f.slow r.r).iso (a.ready.snap _ (r.start.tr.f.obj t) u))
      (b.ready.snap (r.seeds.obj r.left.root) (r.stop.tr.f.obj t) (r.seam.live u))
      (isoA (r.seam.iso _ t u)).symm := by
  obtain ⟨c⟩ := currency b.ready.tails a.ready.tails (r.r.ranked_scales (fun _ => f.W.C))
  have x := (r.start.reads a _ t u).forward c
  have y := (r.stop.reads b _ t (r.seam.live u)).pre r.seeds r.left.root
  have v := r.start.age.choose_spec.prod.valid
  have w := r.stop.age.choose_spec.prod.valid
  have j := (Scene.Points.iff_at (v.bench _) (w.bench _) (Lab.Route.enters_id _)).mp r.points
  have h := read_spots v.ready r.door r.F.window_covers r.seam
    (fun i => r.start.high i)
    ((r.start.shines a).post a.ready.tails.metal c.shows)
    ((r.stop.shines b).comp (fun _ z => j.shows z))
    x y
  exact h

end Reflex

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
