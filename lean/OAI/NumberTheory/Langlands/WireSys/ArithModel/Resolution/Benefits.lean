module

public import OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution.Graph
public import OAI.NumberTheory.Langlands.ResolutionRegular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong.StrongSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltBonus

/-!
# Constants, convolution and the horizontal slope cuts
-/

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution

public section

open ArithmeticIntersections Arith

variable {close : Bool}

section Constants

variable {R : Arith} [R.NeutralTensor] {U : R.wires.Sub} (H : U.arithModel.Resolution)

theorem constant_full : (H.F.toAF.seq H.R.obj).Full :=
  (show (U.arithModel.F.toAF.seq R.obj).Full from R.full_nObj).of_iso
    H.realize.cAI.symm |>.of_seq H.realize.faithfulC

theorem constant_faithful : (H.F.toAF.seq H.R.obj).Faithful :=
  (show (U.arithModel.F.toAF.seq R.obj).Faithful from R.faithful_nObj).of_iso
    H.realize.cAI.symm |>.of_seq

variable {H}

theorem Good.constant_neutral (h : H.Good close) (W : R.N) :
    (H.bundle W).Neutral :=
  (h.strong.neutral_iff _).mp ((R.neutral_ofN W).of_iso (H.realize.ciso W))

end Constants

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {M : S.ArithModel}
  {H : M.Resolution} (h : H.Good close)
include h

theorem Good.compatible [ReflectionAPI] [M.R.Compatible] :
    H.R.Compatible :=
  letI := h.coherent
  ReflectionAPI.compatible h.strong

/-- Both ambient extremal slope cuts are retained, i.e. pull back
to retained cuts under an interval presentation. -/
theorem Good.pull_slope [M.R.Coherent] {W : C} (A : H.R.Bundle)
    (q : Sq (H.bundle W).gen A.gen) (t : ℝ) :
    pull q ((H.realize.bundle A).hn.ge t) ∈ Set.range M.cut ∧
      pull q ((H.realize.bundle A).hn.gt t) ∈ Set.range M.cut := by
  let := h.coherent
  rw [h.mem_cut_iff, h.mem_cut_iff, h.strong.hn_ge, h.strong.hn_gt]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

end

end OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution
