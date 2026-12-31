module

public import OAI.NumberTheory.Langlands.Tensor.TensorAdelic
public import OAI.NumberTheory.Langlands.Tensor.EuclideanHeight

/-! # Extending comparison along the field tower -/

public section
namespace OAI.NumberTheory.Langlands.Tensor

/-- API assumption; closure theorem `towerAPI`.

Includes stationarity under translations in the Euclidean case. -/
class TowerAPI : Prop where
  adelic : ∀ {X} [PseudoMetricSpace X] [Nonempty X] [SMul ℝ X] {s},
    BasicAdelic X s → Adelic X s ∅
  euclidean : EuclideanBasic → EuclideanAdelic

alias BasicAdelic.adelic := TowerAPI.adelic
alias EuclideanBasic.adelic := TowerAPI.euclidean

end OAI.NumberTheory.Langlands.Tensor
