module

public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.Sample
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Still.Staged
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormalSpec

/-! Still realizing the actual sample of the arithmetic. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.SkySample

open CategoryTheory.Langlands

open ArithmeticIntersections Arith ArithmeticShtukas

variable {R : Arith} [SlopeTensor R] [NeutralTensor R] {v : R.Place} [v.Central]
  [v.canSpec.Good]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  (s : SkySample v C)

def Portrays {S : R.wires.Sub} (r : Still S.sys s.projection) : Prop :=
  ∀ {X} (x : S.sys.pred X), r.genCut x =
    v.canSpec.spGen s.h.toLocalExact (R.ofN X) (S.incl x)

end OAI.NumberTheory.Langlands.LatticeModifications.SkySample
