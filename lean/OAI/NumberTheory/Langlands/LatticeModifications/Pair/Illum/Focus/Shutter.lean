module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Focus
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Flared.Tail

/-! # Unprojected frames -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

set_option backward.isDefEq.lazyProjDelta false

open Emission Supply PIT Lab DG
open scoped Ac


variable {I : Type} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {U : UFrame I} {F : Face} {m : f.records I}
  {O : Objective (f.years I) U F m} (g : Focus O)

namespace Focus

/-- Enhanced reading at a token. -/
abbrev eye (p : O.Token) := acFunctor (g.gauge.atEye p)

/-- Raw wire output, active. -/
abbrev exit (x : O.Seed) (p : O.Token) (h : O.fol.roll.live x p) :=
  f.see U (g.full x p h)

/-- Frame before H⁰. -/
abbrev wink (x : O.Seed) (p : O.Token) (h : O.fol.roll.live x p) :
    Mor (g.eye p (O.gen.obj x)) (g.gauge.Y.rise (g.exit x p h)) :=
  (g.ready.step x p h).hom ≫ₐ g.gauge.Y.rise.map (g.l.row x p h)


lemma wink_frame (x p h) :
    g.gauge.Y.H0.map (g.wink x p h) ≫ₐ (g.ready.tails.settle.app _).hom =
      g.frame x p h := by
  erw [wink, AF.map_seq, Mor.seq_assoc]
  erw [g.ready.tails.settle.natural (g.l.row x p h), ← Mor.seq_assoc]
  rfl

end Focus
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

