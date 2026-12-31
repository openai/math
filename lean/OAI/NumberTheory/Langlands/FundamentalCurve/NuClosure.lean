module

public import OAI.NumberTheory.Langlands.FundamentalCurve.NuLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.EnoughLocal
import OAI.NumberTheory.Langlands.FundamentalCurve.Nu.Separate
import OAI.NumberTheory.Langlands.FundamentalCurve.Nu.Arch

/-!
# Recovery: place measures
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace FundamentalCurve

theorem nuLaw [EnoughLocal] {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
    NuLaw T.K := by
  exact ⟨fun ι v => Nu.separate _ ι v,
    fun E v => (Nu.readArtin_eq E v).symm, fun E => Nu.readEuler_eq E Nu.archMoment⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
