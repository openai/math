module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Seam
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutSquare

/-!
# Binary delta comparison interface

Same principle as DeltaTheory for packet pairs. Additional elementary laws
and raw support/representative API separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Langlands

open Section Langlands.ArithmeticIntersections.Packet

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S : Space}
section

variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]

variable (A : Slots G ι S) (P Q : Post G ι) (F : Bool → MP G ι)

structure StitchLaws : Prop where
  junction : Cut.Junction (delta A P Q)
    ((P.box A).amp (zTab A Q F))
    (delta A (P.cut F) Q)
    (pitch A P Q F)
    (clip A P Q F)
  slot (i) {X : MP G ι} (hx : X.mass < (P.cut F).w i) :
    (stitch A P Q F).image ((P.box A).ampSub (zTab A Q F) (P.slot A i X)) =
      deltaSlot A (P.cut F) Q i X
  slot_right (i) {X : MP G ι} (hx : X.mass < Q.w i) :
    (stitch A P Q F).image ((P.box A).ampSub (zTab A Q F) (P.slot A i X)) =
      deltaSlot A Q (P.cut F) i X

structure ThetaLaws : Prop where
  junction : Cut.Junction (delta A P Q)
    ((P.box A).amp (zTab A Q F))
    ((Q.box A).amp (zTab A P F))
    (pitch A P Q F)
    (pitch A Q P F)
  slot (i X) :
    (theta A P Q F).image ((P.box A).ampSub (zTab A Q F) (P.slot A i X)) =
      (Q.box A).ampSub (zTab A P F) (Q.slot A i X)

structure SeamLaws : Prop where
  rank : (delta A P Q).rk = ZRank.lead 2 (vol (P.w + Q.w))
  slot_comm (i) {X : MP G ι} (hp : X.mass < P.w i) (hq : X.mass < Q.w i) :
    deltaSlot A P Q i X = deltaSlot A Q P i X
  epic_pitch {F : Bool → MP G ι} (hq : weight F = Q.w) :
    (pitch A P Q F).Epic (delta A P Q) ((P.box A).amp (zTab A Q F))
  stitch {F : Bool → MP G ι} (hq : weight F = Q.w) (hp : (P.cut F).Pos) :
    StitchLaws A P Q F
  theta {F : Bool → MP G ι} (hq : weight F = Q.w) (hp : weight F = P.w) :
    ThetaLaws A P Q F

variable {A P Q F}

theorem StitchLaws.iso (h : StitchLaws A P Q F) :
    (stitch A P Q F).Iso ((P.box A).amp (zTab A Q F)) (delta A (P.cut F) Q) :=
  h.junction.iso

theorem ThetaLaws.iso (h : ThetaLaws A P Q F) :
    (theta A P Q F).Iso ((P.box A).amp (zTab A Q F)) ((Q.box A).amp (zTab A P F)) :=
  h.junction.iso

end

class SeamTheory [Zoom] [ZoomGeometry] : Prop where
  seamLaws {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
    [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
    [T2Space G] [SecondCountableTopology G] [Infinite ι]
    {S : Space} {A : Slots G ι S} (h : A.Seams) {P Q : Post G ι}
    (hpq : Apart P Q) (hp : P.Pos) (hq : Q.Pos) : SeamLaws A P Q

end OAI.NumberTheory.Langlands.BlochKato.Square

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
export BlochKato.Square.SeamTheory (seamLaws)
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
