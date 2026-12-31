module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Seeing
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Level
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Ticket
import OAI.NumberTheory.Langlands.PairSamples
import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BenchEuler

/-! # Venue Hilbert polynomial via viewer lengths -/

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

open _root_.CategoryTheory Probe
variable {g : Focus O} {d : ℕ}


lemma charge_picture (g : Focus O) (p : O.Token) (X : O.C) :
    g.price.val.Z ((g.picture p).obj X) = (g.euler p X : ℂ) := by
  refine (credit g.ready.tails.zeroth _).symm.trans ?_
  exact congrArg Complex.ofReal (finsum_congr fun j => congrArg (_ * ·)
    ((len _).iso (Price.Zeroth.obsPre (g.exact p) _ X j)).symm)

lemma charge [CanvasLaw] (v : Clear g d)
    {a : O.Scope} (i : a.Eye) (X : O.C) :
    MvPolynomial.eval (Lab.rc (Lab.qr (O.label i.p))) (O.venue.P.χ X) =
      (g.euler i.p X : ℂ) := by
  have y : g.gauge.ink.Good 1 :=
    g.ready.tails.toGood.withView v.sharp.scale
  have p := v.valid.priced y
  have : Finite O.ι := v.valid.rich.finite
  let T := O.fol.studio.test
  have eq : O.venue.P.χ X =
      (T.venue g.gauge.ink.metal.price p.feasible).P.χ (g.gauge.look.h.obj X) := by
    apply O.L.ext_on_tube
    intro z hz
    erw [← (v.valid.bench O.c).charge hz, ← p.bench.charge (v.valid.inside hz)]
    exact ((DMap.shows_one.mp ((v.valid.look O.c y).shows hz)).charge X).symm
  have h := p.represents (g.gauge.look.h.obj X) i.p
  rw [show O.fol.studio.test.rank i.p = 1 from i.2,Complex.ofReal_one,one_mul] at h
  rw [eq,← charge_picture]
  exact h.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
