module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Paddle
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Chase
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Crossing.Glide

/-! # Motion through any same-width eyes -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight}

def Pool (firm : Prop) (f : Starlight) (U : UFrame I) (F : Face) (m : f.records I) (c) :=
  ∀ ⦃i j : (f.bare U F m c).all.Eye⦄ ⦃w δ⦄, Swing w i j δ → Paddles firm w i j δ

namespace Crossing
variable (r : Crossing f U)
variable [DayLaw] [Forge.DialLaw] [Bare.Hand]

def Dip (firm : Prop) :=
  ∃ k : r.Kite, ∃ o : r.Opens k, ∀ (w : Qty) (h : r.F.White w),
    Dives firm w (r.srcEye h) (r.tgtEye h) (r.glide o h)

variable [Lab.BookLaw] [CanvasLaw] [Test.RFLaw] [Db.Law] [CastLaw] [ClearFilmLaw]
variable [Forge.BurstLaw] [OpenWater] [KeystoneLaw] [Upper.Theorem]

lemma steps {firm}
    (left : Pool firm f U r.F r.m r.c)
    (right : Pool firm f U r.G r.n r.c)
    (mid : r.Dip firm) :
    r.Steps firm r.passage := by
  obtain ⟨k,o,t⟩ := mid
  intro a b s u i j w wi wj
  have h : r.F.White w := wi ▸ i.ok.live
  let i' := Objective.Scope.widen s.top i
  let j' := Objective.Scope.widen u.top j
  obtain ⟨α,l⟩ := a.swings r.old (i := i') wi (r.srcW h)
  obtain ⟨β,n⟩ := b.swings r.new (r.tgtW h) (j := j') wj
  have d := (t w h).post (right n)
  refine ⟨a.bundleWire b i' j' (α.trans ((r.glide o h).trans β)),
    ⟨_,r.srcW h,_,_,a.skates (left l),a.up b d,a.bun_seq b i' _ j' ..⟩,?_⟩
  exact a.glows b i' j' (Spots.iff_wheel.mpr <|
    (a.swing l).seq <| (Spots.iff_wheel.mp (r.lit o h a b)).seq ((b.swing n).pre r.matinee))
end Crossing

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
