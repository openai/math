module

public import OAI.NumberTheory.ShaAV.Finiteness
public import OAI.NumberTheory.ShaAV.Statement.Selmer
import OAI.NumberTheory.ShaAV.Selmer.Conclusion
import OAI.NumberTheory.ShaAV.Pow.Points
import OAI.NumberTheory.ShaAV.Analytic.Complex
import OAI.NumberTheory.ShaAV.Disc.Ultra
import OAI.NumberTheory.ShaAV.Inf.ActStandard

/-!
# Finiteness of Tate–Shafarevich groups of abelian varieties over number fields
-/

namespace SAV

/-- Selmer descent and the comparison of Tate modules. -/
public theorem cor10 : Corollary1_10 :=
  @Selmer.conclude mordellWeil afterBaseChange inferInstance

end SAV
