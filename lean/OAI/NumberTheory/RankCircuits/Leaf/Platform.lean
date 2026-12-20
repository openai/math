/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.Ramp.Size

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Leaf
open NSA Growth ScaleSeq Igneous Ramp

abbrev EPR (_ : EC.Env) := fixed Unit

instance : Nonempty (fixed Unit) := ⟨std ()⟩

instance : Testable (fixed Unit) :=
  ⟨by standardize; infer_instance,0,by standardize; simp⟩

end OAI.NumberTheory.RankCircuits.Leaf
