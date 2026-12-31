module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Towline.Fast.Claim
public import OAI.NumberTheory.Langlands.PNT.PNTSharpChebotarev
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Result
import OAI.NumberTheory.Langlands.GaloisReciprocity.Towline.Reel
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP.Arithmetic
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.PacketClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Frames
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP.HeightJoint
import OAI.NumberTheory.Langlands.Panel.EvalClosure
import OAI.NumberTheory.Langlands.Panel.PanelBookProof
import OAI.ArithmeticGeometry.Langlands.PairStairClosure
import OAI.ArithmeticGeometry.Langlands.SparseClosure
import OAI.NumberTheory.Langlands.Tile.CrossClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Conditional
import OAI.ArithmeticGeometry.Langlands.WeilHeightClosure

/-!
# Tail conditional assembly
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Towline

open ArithmeticGeometry.Langlands

open Real _root_.Filter _root_.NumberField

open WeightMonodromy LT

attribute [local instance]
  Panel.evalAPI Panel.bookAPI pairStair weilHeightFacts

public theorem pair [PNT.SharpChebotarev] (h : Restr.RestrictionThm) : LT.Height ∧ Fast := by
  obtain ⟨_, hc, cross⟩ := Tile.cross_estimate.{0}
  exact CP.height_of sparsePadding ⟨_, hc.le, cross⟩
    (fun c R k => framesRule c R k) (Incidence.Packets.Height.packet h)
    (CP.towers CP.linearRD) (fun c R _ t finite _ hw =>
      sweep (Propagation.conditional h) (reel c R t finite hw))

public theorem moored [PNT.SharpChebotarev] (hr : Restr.RestrictionThm) : Fast :=
  (pair hr).2

end OAI.NumberTheory.Langlands.GaloisReciprocity.Towline
