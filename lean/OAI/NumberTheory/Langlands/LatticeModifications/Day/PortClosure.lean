module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.PortBasis
import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.PortGeneration
import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.AirClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Physical
import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.BiteClosure
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Gift generation through port bases: deployment

We build `Provision` in the same way as `AlmanacClosure` (this addendum
kept separate to avoid churn on dependencies).
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable [DayKit] (t : Day) (p : Nat.Primes) (hs : t.S.Strong p)
    (e : (t.W.B.prime p).Eval) (l : t.S.Scope p)

include hs

theorem Day.portBasis : Almanac.FineGeneration (t.W.o p e) l := by
  apply Almanac.Provision.fineGeneration
  have rig := t.W.rigorous p
  have sw : (t.W.fleet p).SweepLaw.{0} := t.W.sweep p
  exact {
    f := t.W.fleet p
    rigorous := rig
    has := (t.W.member p e).has
    gears := rfl
    shine := ⟨(t.W.act p e).R.starTensor, (by exact ⟨(t.W.act p e).R.windowTensor⟩)⟩
    wind := Anchor.windLaw hs rig sw l
    bite _ := Link.Patch.awake_real rig sw hs
  }

end OAI.NumberTheory.Langlands.LatticeModifications
