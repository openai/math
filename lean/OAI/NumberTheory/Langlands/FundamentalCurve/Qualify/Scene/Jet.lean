module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.OpenFrame
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad.Unpack

/-!
# Displaying a jet on the amplified tape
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

variable (W : R.N) (Z : Gate L)

def exhibit (i : s.ι) {A : R.N} (Y : NC A) :
    ((R.ofN A).tensor (slot (amp t W C) Z)).Cut :=
  ((Pad.left A W).out t C Z).unpack
    ((s.j i).jet Z ((Pad.right A W).pad Y : NC (A ⊗ₒ W)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
