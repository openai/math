module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Chart
public import OAI.NumberTheory.Langlands.Law.Port

/-!
# Admissibility goal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

namespace Deform

open ActionA Wk Kronecker

variable {A H : Ac.{0}} [Tensor A] {T : ActionA H A} {ι : Type}

variable [Abel H] [Measured H] [Abel A] [Measured A]

/-- Local realization goal. -/
def Frame.Admitted [Fintype ι] (c : Frame ι T) : Prop :=
  Law.AdmissiblePort A c.mass c.mass c.rk

end Deform
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
