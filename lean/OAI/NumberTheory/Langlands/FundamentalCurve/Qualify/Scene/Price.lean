module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Jet
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad.Wire
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad.Price
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Stair

/-!
# Price after display
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N} {L : ℝ} {t : Tape P L} {v : Sight P D}

variable (s : Scene t C v)

variable {W : R.N} (hw : (R.ofN W).rank = 1)
include hw

include s in
theorem slot_deg (Z : Gate L) : (slot (amp t W C) Z).deg = (slot t Z).deg := by
  let p : Pad (slot t Z) (slot (amp t W C) Z) := ⟨W ⊗ₒ C, IsoA.refl _⟩
  have hp : p.rank = 1 := s.glass_rank hw
  rw [p.degree, hp, mul_one]

theorem exhibit_price (Z : Gate L) {A Y} (h : Member D A Y)
    (ry : (R.ofN A).Rational Y) :
    ∀ᶠ i in s.F,
      (bill (amp t W C) Z Y : EReal) ≤
        ((R.ofN A).tensor (slot (amp t W C) Z)).d (s.exhibit W Z i Y) := by
  let p := Pad.right A W
  have eq : bill (amp t W C) Z Y = bill t Z (p.pad Y : NC (A ⊗ₒ W)) := by
    have hp : p.rank = 1 := hw
    rw [bill, bill, p.rank_pad, p.rd_pad ry, hp, mul_one, mul_one, s.amp_mult hw, s.slot_deg hw]
  rw [eq]
  filter_upwards [s.price Z (p.member h) (p.rational ry)] with i d
  exact d.trans_eq (((Pad.left A W).out t C Z).unpack_degree _).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
