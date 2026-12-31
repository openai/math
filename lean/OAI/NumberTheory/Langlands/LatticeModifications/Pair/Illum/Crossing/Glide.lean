module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Lift
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Screen
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Blip

/-! # Comparing roll reads through basis -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open _root_.CategoryTheory DG
variable {I : Type} [Serre.Available.{0}]
namespace Crossing
variable {f : Starlight} {U : UFrame I} (r : Crossing f U)
variable [DayLaw] [Forge.DialLaw]
open Probe
variable [Bare.Hand] {k : r.Kite} (o : r.Opens k)
variable {w : Qty} (h : r.F.White w)

abbrev glide : IsoA (r.srcEye h).raw (r.tgtEye h).raw :=
  rawIso ((r.slanted o).iso r.left.root (r.line w) (r.srcEye h).live).symm

variable [Lab.BookLaw] [CanvasLaw] [Test.RFLaw] [Db.Law] [CastLaw]

lemma lit (a : r.A) (b : r.B) :
    a.Blip b (r.srcEye h) (r.tgtEye h) r.matinee (r.glide o h) :=
  r.spots a b r.tr r.tr' r.F.window_covers r.high (r.F.window_face r.G)
    (r.align o) (r.line w) (r.srcEye h).live

end Crossing

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
