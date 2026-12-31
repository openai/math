module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Perspective
import OAI.NumberTheory.Langlands.PairSamples
import OAI.NumberTheory.Langlands.DG.Exact

/-! # Level observations -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}


open _root_.CategoryTheory

variable (g : Focus O)

abbrev Focus.picture (p : O.Token) : O.C ⥤ g.gauge.Y.metal.C.triCat :=
  g.gauge.atEye p

lemma Focus.exact (p) : TriCat.Exact (g.picture p) :=
  g.gauge.look.exact.comp (O.fol.studio.test.atPacket _ p).exact

lemma Focus.finite (p) (X) : Set.Finite { j | ¬ IsZeroA (obs (g.Γ p) X j) } := by
  apply (g.ready.tails.zeroth.counts_pre (g.exact p) X).1.subset
  exact fun _ h k => h ((len_faithful _).eq_zero.mp k)

lemma Focus.sure (p x) (h : O.fol.roll.live x p) :
    (g.gauge.Y.metal.price).Icc 0 0 ((g.picture p).obj (O.gen.obj x)) := by
  have w := g.ready.tails.metal.integral.pure_iHeart (g.gauge.ink.lift (O.fol.roll.obj x p))
  let i := (g.ready.step x p h).symm
  let P := g.gauge.Y.metal.price
  exact ⟨fun _ h => P.high_iso (w.1 h) i,P.low_iso w.2 i⟩

variable {g}

theorem Camera.level {e : Spool f U} (k : Camera e g) : k.Level := by
  intro x p h Y
  obtain ⟨w,b⟩ := k.billboard
  let a := g.ready.tails.zeroth
  let P := g.gauge.Y.metal.price
  let s := (b.displays p).some
  let u := g.sure p x h
  let F := b.factor Y
  let i := s.move (O.gen.obj x) Y
  let j : w.action ((g.picture p).obj (O.gen.obj x)) Y ≅
      ((g.picture p).obj (k.showpiece.action (O.gen.obj x) Y)) :=
    ⟨i.hom,i.inv,i.hom_inv,i.inv_hom⟩
  refine ⟨(a.ge_pre (g.exact p)).mpr ?_,(a.low_pre (g.exact p)).mpr ?_⟩
  · exact fun _ hr => P.high_iso (F.high (u.1 hr)) j
  · exact P.low_iso (F.low u.2) j

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
