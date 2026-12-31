module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLocalLaws.HaveLocal
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveBoxes.Boxes
import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Assembly
import OAI.NumberTheory.Langlands.QuotientSeparation
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.FromBoxesClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.SlitLawsClosure

/-! Closure target: local law via boxes. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open LocalLaw

public theorem HaveLocalLaws.proved : HaveLocalLaws := by
  let := HaveBoxes.proved
  exact { towerLocalLaws := fun T => Contact.localLaws fromBoxes
            (fun _ h => LieQuotient.exists_kernel_subset h) finiteSlitLaw realSlitLaw }

end OAI.NumberTheory.Langlands.FundamentalCurve
