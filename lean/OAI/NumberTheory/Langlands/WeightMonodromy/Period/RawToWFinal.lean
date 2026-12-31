module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.RawToW
public import OAI.ArithmeticGeometry.Langlands.FF.Witt
public import OAI.ArithmeticGeometry.Langlands.FF.Estimates
public import OAI.ArithmeticGeometry.Langlands.FF.Divisors
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal.Bridge
import OAI.ArithmeticGeometry.Langlands.Adic.AxClosure

/-!
# Raw-to-W closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands

open FF

theorem rawToW [Theory] [Theta] [WittData] [TLaws] [Estimates] [Divisors] :
    RawToW := by
  have := Adic.axTransportFinal
  exact WReal.rawToW

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
