module

public import OAI.NumberTheory.Langlands.LMS.HullAPI
import OAI.NumberTheory.Langlands.LMS.Mix.Conclusion

/-!
# Mixed hull extension theorem
-/

namespace OAI.NumberTheory.Langlands.LMS

universe u

public theorem hullTheory : HullTheory.{u} := by
  exact Mix.conclusion

end OAI.NumberTheory.Langlands.LMS
