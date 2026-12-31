module

public import OAI.NumberTheory.Langlands.Transverse.Echo.StairConclusion
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.TensorOp
import OAI.NumberTheory.Langlands.Transverse.Echo.EchoOp
import OAI.NumberTheory.Langlands.TransverseWeight
import OAI.NumberTheory.Langlands.WireOp
import OAI.NumberTheory.Langlands.WireSys.OfCategory

/-!
# Strong projection on opposite measured categories
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac


variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]

theorem Echo.strong_op [ApproxAPI] [QLinear C] (e : Echo (len C))
    (all_sizes : ∀ t : ℝ, 0 ≤ t → ∃ X : C, len C X = t) :
    Strong (fun X : C.op => len C X.unop) := by
  have : QLinear C.op := by
    refine ⟨fun X n h => ?_⟩
    obtain ⟨f,hf,hf'⟩ := QLinear.isIso_nsmul_aid X.unop n h
    exact ⟨f.op,hf',hf⟩
  apply e.op.strong _ all_sizes
  have hm : (fun X : C.op => len C X.unop) = (WireSys.ofCategory C).op.mass := by
    funext X
    exact (((WireSys.ofCategory C).mass_op X.unop).trans
      (WireSys.mass_ofCategory C X.unop)).symm
  rw [hm]
  exact WireSys.weighting _

end OAI.NumberTheory.Langlands.Transverse
