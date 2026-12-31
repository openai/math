module

public import OAI.NumberTheory.Langlands.RealizesBL
public import OAI.CategoryTheory.Langlands.WindowTensor

/-! Realizing scalar samples for a window model -/

@[expose] public section
namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

universe u

class StarSampleKit : Prop where
  sample [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
      [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
      (e : Eval C) :
      ∃ s : e.Sample, s.good.RealizesBL ∧
        ∃ _ : StarTensor s.D, Nonempty (WindowTensor s.D)

variable [GenericSeed.{u}] [StarSampleKit.{u}]
    {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
    [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]

theorem Eval.exists_star_sample (e : Eval C) :
    ∃ s : e.Sample, s.good.RealizesBL ∧ ∃ _ : StarTensor s.D, Nonempty (WindowTensor s.D) :=
  StarSampleKit.sample e

end OAI.NumberTheory.Langlands
