module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Hub
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Space

/-!
# Linear hub
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Mirror ED

variable {I : Type} {U : UFrame I}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C] [Space C]
variable {D : Ac.{0}} [Abel D] [Tensor D] [Measured D] [Space D]

def Hub.Linear (h : Hub U C D) : Prop :=
  ∀ (X : (pathPlan U C).Seq) (a : K0),
    h.g.map ((pathPlan U C).seqMor X X (fun _ => Space.scalar _ a)) = Space.scalar _ a

lemma Pivot.map_scalar {h : Hub U C D} (hh : h.Linear)
    {X : I → C} {Y : D} (p : Pivot h X Y) (a : K0) :
    p.map p (fun i => Space.scalar (X i) a) = Space.scalar Y a := by
  erw [Pivot.map, hh p.path a, Space.nat, ← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
