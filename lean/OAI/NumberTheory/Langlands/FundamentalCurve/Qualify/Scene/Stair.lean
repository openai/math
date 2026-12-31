module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.OpenFrame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic

/-!
# Glass amplifier and scalar readings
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

variable {W : R.N}
omit [R.NeutralTensor] in
theorem tensor_rank (A B : R.Bundle) : (A.tensor B).rank = A.rank * B.rank :=
  R.rank_tensor ..

include s

theorem glass_rank (hw : (R.ofN W).rank = 1) : (glass W C).rank = 1 := by
  change ((R.ofN W).tensor (R.ofN C)).rank = 1
  rw [tensor_rank, hw, s.one, mul_one]

theorem amp_mult (hw : (R.ofN W).rank = 1) : (amp t W C).mult = t.mult := by
  change (glass W C).rank * t.mult = _
  rw [s.glass_rank hw, one_mul]

variable (Z : Gate L) (A : R.N)

theorem seen_stair (f : Profile Unit) :
    s.Seen Z (tick D A (f.pull 1)) (fun _ => (tLeft _).sub (stair t Z f)) :=
  s.seed Z (A := A) (.leaf (.step f))

theorem seen_bot [LengthComplete R.G] : s.Seen Z (tick D A Z.1.profile) (fun _ => ⊥) := by
  have h := s.seen_stair Z A Z.1.profile
  have eq : stair t Z Z.1.profile = ⊥ :=
    ((Tape.Valid.trivial_label Unit t).slot_laws s.valid ..).profile
  rw [eq, AF.sub_bot] at h
  exact h

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
