module

public import OAI.NumberTheory.ShaAV.Descent.Interfaces
public import OAI.NumberTheory.ShaAV.NoBad
public import OAI.NumberTheory.ShaAV.Projectivize.Interface
public import OAI.NumberTheory.ShaAV.Twist.Conclusion
import OAI.NumberTheory.ShaAV.Descent.Model
import OAI.NumberTheory.ShaAV.Descent.Bridge


public section

set_option autoImplicit false

namespace SAV.Descent

instance [HasProjectiveModel] [NoBad] [TorusKit] [MetricKit] [ReembedKit] :
    ShaFinite where
  finite {k} _ _ A K _ _ _ := by
    obtain ⟨_, ⟨i⟩⟩ := exists_embedding k K
    obtain ⟨X, d, e, he⟩ := model A (base i)
    exact finite_of_twists A i
      ((action A i).finite_classes X d e he (NoBad.ok X (ground i) d))

end SAV.Descent
