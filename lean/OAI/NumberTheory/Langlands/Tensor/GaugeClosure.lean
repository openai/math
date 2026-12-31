module

public import OAI.NumberTheory.Langlands.Tensor.GaugeAPI
import OAI.NumberTheory.Langlands.Tensor.Upgrade
import OAI.NumberTheory.Langlands.Tensor.Separation

namespace OAI.NumberTheory.Langlands.Tensor

public theorem upgradeAPI : UpgradeAPI := upgradeProof

public theorem gaugeAPI : GaugeAPI := @gaugeProof upgradeAPI

end OAI.NumberTheory.Langlands.Tensor
