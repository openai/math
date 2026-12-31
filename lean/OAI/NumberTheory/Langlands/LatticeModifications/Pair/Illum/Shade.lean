module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Focus
public import OAI.NumberTheory.Langlands.Stock.Step.StepInert
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FireSupport
import OAI.NumberTheory.Langlands.Stock.Pull

/-! # Support of raw viewer reading -/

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



abbrev Starlight.Roll (f : Starlight) {I} (U : UFrame I) :=
  Stock.Step U (fun _ => f.W) (fun _ => f.scale)

omit [Serre.Available] [Db.Law] in
lemma Starlight.support (f : Starlight) {X Y : f.B.N} {t} {u : f.B.Arr X Y}
    (h : f.B.s.Supports t u) :
    f.W.stored.Supports t (X := f.t.contract X) (Y := f.t.contract Y) u :=
  fun {m n} a =>
    (f.W.pull_move f.t.contract u m).symm.trans ((h a).trans (f.W.pull_move _ _ n))

namespace Focus
variable (g : Focus O)

lemma shade (R : f.Roll U)
    {x y : O.Seed} {p q} (hp : O.fol.roll.live x p) (hq : O.fol.roll.live y q)
    {u : MX ((f.years I).machine m) (O.fol.box x p) (O.fol.box y q)}
    {t : I → f.T.Region} (quiet : MX.Uses U t u) :
    R.stock.stored.Supports (U.cls t) (X := g.full x p hp) (Y := g.full y q hq)
      (g.l.read hp hq u) :=
  R.supports_map t (g.full x p hp) (g.full y q hq) (fun i => u.fire i (g.l.mask i))
    (quiet.mono fun i h =>
      f.support (((f.years I).machine m).supports_fire i _ (h (g.l.mask i))))

end Focus

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
