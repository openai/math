module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.AdmitAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.AdmitCompare
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.AdmitPeel
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.AdmitSmall

/-!
# One-active estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {ι : Type} {rel : ι → ι → Prop}
variable [NeutralTensor R] [Fintype ι] [Nonempty ι]

theorem admitEstimates (p : Bank R rel) : AdmitEstimates p where
  restrict s t a := ⟨a.fst t, a.snd s⟩
  small := (fun s v h => small_admit p s v h)
  compare := Admit.call

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
