module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Build.FormulaProof
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Backdrop
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Sound
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
import OAI.NumberTheory.Langlands.Period.Factor.Closure
import OAI.NumberTheory.Langlands.SoundProof

/-! # Charter: local dictionary on the concrete beaker -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Build

set_option autoImplicit false
open scoped Period.Canonical LocalWD.Canonical

public theorem sound (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] (v : FinPlace F) :
    Sound (beaker p) (vista p v) := by
  exact Sound.proof (adequate p) Period.Factor.factor_comparison (LocalWD.Canonical.tower_x _ _)
    (fun h => (LocalWD.Canonical.deligne _ _ h).1)

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Build
