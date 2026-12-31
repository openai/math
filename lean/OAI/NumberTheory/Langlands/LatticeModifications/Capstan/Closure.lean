module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capstan.Port
public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.DiceDefs
public import OAI.NumberTheory.Langlands.Law.Join
import OAI.NumberTheory.Langlands.LatticeModifications.Capstan.Pull
import OAI.NumberTheory.Langlands.Calibration.VibratoClosure

/-! Many-way calibration closure (relative to joining). -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capstan

public theorem earn {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    [TensorMeasured N] [AllLengths N] (join : Law.JoinPrinciple N)
    {d : Desk} {s : d.Script} {k : ℕ} (dice : d.Diced s ((k + 1) * 128) [] k) :
    Earn N d s := by
  have := Calibration.vibratoAPI join
  intro C D _ _ W
  exact earn_of_vibrato (N := N) dice W

end OAI.NumberTheory.Langlands.LatticeModifications.Capstan
