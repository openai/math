module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.RadioAPI

import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.RadioAPI.Broadcast
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PortClosure

/-!
# Radio API closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


theorem radioAPI : RadioAPI := by
  exact @RadioAPI.from_ports portAPI

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
