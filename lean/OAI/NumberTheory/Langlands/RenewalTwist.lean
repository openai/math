module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.AddShift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.PrimeHorizontal
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-! # Translate a code interval, realize and twist -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor]
variable {G : Type} [Group G]

namespace WireSys.SubRightAct

variable (D : R.wires.SubRightAct (TimeGroup G))
variable (close : Bool) (v : Place R) (c : ℝ) (z : TimeGroup G)

/-- Realize and twist by `c` degree units. -/
abbrev twist : AddMap (D.sub.horiz close).R R :=
  (D.sub.horiz close).realize.toAddMap.seq (v.addShift (c / v.weight))

/-- Translate first, and rescale the twist accordingly. -/
abbrev moved : AddMap (D.sub.horiz close).R R :=
  (D.translate close z).toAddMap.seq (D.twist close v (z.scale * c))

theorem twist_bundle (A : (D.sub.horiz close).R.Bundle) :
    (D.twist close v c).bundle A =
      ((D.sub.horiz close).realize.bundle A).shift v (c / v.weight) := by
  rw [twist, AddMap.seq_bundle, Place.addShift_bundle]

end WireSys.SubRightAct

namespace ArithmeticIntersections.PrimeMotion

variable {P : PrimePlaces R} [TopologicalSpace G] (m : PrimeMotion P G)
variable (close : Bool) (v : Place R) (c : ℝ) (z : TimeGroup G)

abbrev twist : AddMap (m.horiz close).R R := m.D.twist close v c

abbrev moved : AddMap (m.horiz close).R R := m.D.moved close v c z

end ArithmeticIntersections.PrimeMotion

end OAI.NumberTheory.Langlands
