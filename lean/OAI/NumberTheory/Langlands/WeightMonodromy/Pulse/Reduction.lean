module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Mill.Energy
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.PairGear
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.RayGear
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Template
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.FullPrice
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Assemble
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree.Root
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Farm.FarmProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.PeakProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.PassProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Repair
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Ticket

/-!
# Pulse certification from upstream inputs
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open MT Tensor

public theorem reduction
    [Gear] [PairGear] [RayGear] [OpticAPI] [Bose.FreshAPI]
    [Chain.PackingAPI]
    (energy : ∀ M : Mill, M.Energy)
    (mix : ∀ M : Mill, M.Mixture)
    (full : ∀ M : Mill, Chain.FullPrice M.net.dst M.a.p) :
    CertificationAPI :=
  assemble (fun M => (energy M).there) full (fun M => (mix M).toLaw)
    (tickets energy (fun R C => fair R C (mix R.M)))
    (Tree.production Farm.proof Peak.proof) passage

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
