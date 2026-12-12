module

public import OAI.Yamabe.TorusCap.DiskBundle.Basic
public import OAI.Yamabe.TorusCap.Chambers.Labels

/-!
The axial labels used for the two meridian multiplicities.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Slope

open Yamabe.Monopole Yamabe.TorusCap.Chambers

/-- Logs at which the surgery comparison needs both closed and cut-open counts. -/
def labels : Slope → Set TorusAngles
  | .old => labels₂
  | .new k => labelsNew k

@[simp] theorem labels_old : old.labels = labels₂ := rfl
@[simp] theorem labels_new (k : ℕ) : (new k).labels = labelsNew k := rfl

end Yamabe.TorusCap.Slope

end

end

end OAI
