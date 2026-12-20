module

public import OAI.NumberTheory.ShaAV.Descent.Interfaces
public import OAI.NumberTheory.ShaAV.Projectivize.Interface
public import OAI.NumberTheory.ShaAV.Twist.MW
import OAI.NumberTheory.ShaAV.Descent.Model

/-!
# Transfer of Mordell–Weil
-/

public section

set_option autoImplicit false

namespace SAV.Descent

instance [HasProjectiveModel] [TorusKit] [MetricKit] [ReembedKit] : MW where
  fg {k} _ _ A K _ _ _ := by
    obtain ⟨_, ⟨i⟩⟩ := exists_embedding k K
    obtain ⟨X, d, e, he⟩ := model A (base i)
    exact mw_transfer A _ ((ambient A (base i)).module_finite X d e he)

end SAV.Descent
