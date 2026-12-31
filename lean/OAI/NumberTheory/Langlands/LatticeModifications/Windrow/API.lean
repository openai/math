module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Twine
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Camera
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age

/-! # Action-compatible display at an Era -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open DG Supply Pair.Illum

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law]
    {f : Starlight} {U : UFrame I} {F : Face} {m : f.records I}
    {c : Seal.Mode}
    {b : StarFinder f U F m c}
    {e : Spool f U} (k : Camera e b.focus)
local notation "q" => sign e b.focus
local notation "O" => f.bare U F m c

/-- Compatibility with display, inducing native module comparison on live seeds. -/
def Native (z : Track q) : Prop :=
  let l : Link q (O).fol.studio.test := (q).gauge.look
  ∃ θ : Follows (z.line (O).fol.studio.test) l.rep k.showpiece.action,
    Attested _ _ k.showpiece θ ∧
    ∀ x n, (O).fol.roll.live x n → ∀ a,
      (z.observing l θ n).move ((O).gen.obj x) a = (k.cue.mod n).move ((O).gen.obj x) a

structure Harvest : Prop where
  track : Nonempty (Track q)
  thin (z : Track q) : Thin z.play
  gesture (x a) : Nonempty (Gesture k.cue x a)
  native (z : Track q) : Native k z
  go {T : Test (O).ι} {i : Link q T} (r : Roller i) :
    r.Ready → ∀ z, Pass z r k.showpiece k.cue

class API : Prop where
  field : ∀ {I : Type} [Serre.Available.{0}] [Db.Law]
      {f : Starlight} {U : UFrame I} {F : Face} {m : f.records I} {p s d},
    (f.years I).Age U p s d F m →
      ∀ {c : Seal.Mode} {b : StarFinder f U F m c}
        {e} (k : Camera e b.focus), Harvest k
  ball {I : Type} [Serre.Available.{0}] [Db.Law]
      (f : Starlight) (U : UFrame I) (F : Face) (c : Seal.Mode) : Ball f U F c

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
