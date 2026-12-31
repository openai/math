module

public import OAI.NumberTheory.Langlands.LocalExactTensor

/-! Passing to a specified evaluation as an actual scalar local model. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

universe u

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C]

/-- Scalar local model realizing `e`, with exact tensor passage. -/
structure Eval.Sample (e : Eval C) where
  D : Ac.{u}
  [abel : Abel D]
  [depth : TauDepth D]
  [measured : Measured D]
  [core : LocalCore D]
  [sem : SemTensor D]
  [tail : TailTensor D]
  [complete : LengthComplete D]
  [scalar : Subsingleton (Eval D)]
  F : STFun C D
  good : F.LocalTensor
  len_eq (X : C) : len D (F X) = evlen e X

attribute [instance] Eval.Sample.abel Eval.Sample.depth Eval.Sample.measured Eval.Sample.core
  Eval.Sample.sem Eval.Sample.tail Eval.Sample.complete Eval.Sample.scalar

class EvalSampleKit : Prop where
  exists_sample :
    ∀ {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
      [SemTensor C] [TailTensor C], ∀ e : Eval C, Nonempty e.Sample

def Eval.sample [EvalSampleKit.{u}] (e : Eval C) : e.Sample :=
  Classical.choice (EvalSampleKit.exists_sample e)

end OAI.NumberTheory.Langlands
