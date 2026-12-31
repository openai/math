module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pipeline
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.RawToW
public import OAI.NumberTheory.Langlands.WeightMonodromy.PeriodBounds
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Anchor
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure

/-!
# Closing period estimates from pipeline
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open scoped ArithmeticGeometry.Langlands.FF.Canonical Period.Canonical LocalWD.Canonical
open _root_.OAI.NumberTheory.Langlands.WeightMonodromy.Period

public theorem periodBounds_of_pipeline [RawToW]
    (pipe : Pipeline PeriodInput) : PeriodBounds := by
  have bridge : ∀ P, rawCheck.accepts P → PeriodInput P :=
    fun P h => ⟨RawToW.periods P _ h.1,
      fun e => RawToW.periods P _ (h.2.1 e),h.2.2⟩
  have pipe' : Pipeline rawCheck.accepts :=
    ⟨fun hg h => pipe.powers hg (bridge _ h), fun hg h => pipe.ranks hg (bridge _ h)⟩
  exact derive_bounds localInputs pipe' moorAccess

end OAI.NumberTheory.Langlands.WeightMonodromy
