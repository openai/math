module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Pin
import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Bell
import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.AirClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Physical
import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.BiteClosure
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Binary stamps law deployment
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable [DayKit] (t : Day) (p : Nat.Primes) (hs : t.S.Strong p)
    (e : (t.W.B.prime p).Eval) (l : t.S.Scope p)

include hs

private theorem booklet :
    (Almanac.Master (t.W.o p e) l ∧ Almanac.Vera (t.W.o p e) l) ∧
    Almanac.Pinned (t.W.o p e) l ∧ Almanac.PinnedW (t.W.o p e) l ∧
    Almanac.Pins (t.W.o p e) l := by
  suffices Nonempty (Almanac.Provision (t.W.o p e) l) from
    this.elim fun pr => ⟨⟨pr.master, pr.vera⟩, pr.pinned, pr.pinnedW, pr.pins⟩
  have rig := t.W.rigorous p
  have sw : (t.W.fleet p).SweepLaw.{0} := t.W.sweep p
  exact ⟨{
    f := t.W.fleet p
    rigorous := rig
    has := (t.W.member p e).has
    gears := rfl
    shine := ⟨(t.W.act p e).R.starTensor, (by exact ⟨(t.W.act p e).R.windowTensor⟩)⟩
    wind := Anchor.windLaw hs rig sw l
    bite _ := Link.Patch.awake_real rig sw hs
  }⟩

theorem Day.almanac :
    Almanac.Master (t.W.o p e) l ∧ Almanac.Vera (t.W.o p e) l := by
  exact (booklet t p hs e l).1

theorem Day.pin :
    Almanac.Pinned (t.W.o p e) l := by
  exact (booklet t p hs e l).2.1

theorem Day.pinW :
    Almanac.PinnedW (t.W.o p e) l := by
  exact (booklet t p hs e l).2.2.1

theorem Day.pins :
    Almanac.Pins (t.W.o p e) l := by
  exact (booklet t p hs e l).2.2.2

end OAI.NumberTheory.Langlands.LatticeModifications
