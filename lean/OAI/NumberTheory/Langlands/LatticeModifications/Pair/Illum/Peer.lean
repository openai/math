module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Focus
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank

/-! # Peer eyes via tester -/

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



abbrev Objective.test (O : Objective (f.years I) U F m) :=
  O.fol.studio.test

open _root_.CategoryTheory
namespace Focus

variable (g : Focus O)
variable {p q : O.Token} (e : O.test.gen.obj p ≅ O.test.gen.obj q)

def distance : g.gauge.atEye p ≅ g.gauge.atEye q :=
  Functor.isoWhiskerLeft _ ((underlying _ _).flip.mapIso e)

def adj : AI (g.Γ p) (g.Γ q) :=
  AI.post (F := acFunctor (g.gauge.atEye p)) (G := acFunctor (g.gauge.atEye q))
    { app := fun X => acIso ((g.distance e).app X)
      natural := fun h => (g.distance e).hom.naturality h }
    g.gauge.Y.H0

lemma observe (u : p ⟶ q) (h : O.test.gen.map u = e.hom) (X) :
    (g.gauge.beam u).app X = ((g.adj e).app X).hom :=
  congrArg (fun w =>
    g.gauge.Y.H0.map (((underlying _ _).obj (g.gauge.look.h.obj X)).map w)) h

lemma pier (h : O.test.Ranked) (hl : O.label p = O.label q) (hw : O.wt p = O.wt q) :
    Nonempty (AI (g.Γ p) (g.Γ q)) :=
  (h.iso hl hw).map (g.adj ·)

end Focus

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
