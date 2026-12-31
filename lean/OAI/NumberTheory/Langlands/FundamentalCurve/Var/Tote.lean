module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Rule.Algebra
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Products with an additional system
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac

variable {N : Ac.{0}} [Tensor N] [Abel N] {X Y Z E F : N}

/-- Attach another system on the right of a rule output. -/
def tote (e : IsoA (X ⊗ₒ Y) Z) (V : Sb Y) (U : Sb (X ⊗ₒ E)) : Sb (Z ⊗ₒ E) :=
  (leanRight e).hom.push (U.tensor V)

namespace tote

open CategoryTheory.Langlands

variable [TensorExact N]
variable (e : IsoA (X ⊗ₒ Y) Z) (V : Sb Y)

theorem low_eq (f : Mor E F) (U W) :
    tote e V (low (X ◁ₐ f) U W) =
    low (Z ◁ₐ f) (tote e V U) (tote e V W) := by
  unfold tote
  rw [low_tensor]
  apply push_low _ _ (leanRight _).hom_monic
  unfold leanRight
  strings

theorem high_eq (f : Mor E F) (U W) :
    tote e V (high (X ◁ₐ f) U W) =
    high (Z ◁ₐ f) (tote e V U) (tote e V W) := by
  unfold tote
  rw [high_tensor]
  apply push_high
  unfold leanRight
  strings

theorem tensor_eq (U : Sb X) (W : Sb E) :
    tote e V (U.tensor W) = (e.hom.push (U.tensor V)).tensor W := by
  unfold tote leanRight
  simp only [IsoA.trans_hom, IsoA.tensor_hom, IsoA.symm_hom, IsoA.refl_hom]
  rw [Mor.seq_push, Mor.seq_push, Mor.seq_push, Sb.assoc_push_tensor,
    Sb.push_tensor, Sb.braid_push_tensor, Mor.aid_push, ← Sb.assoc_push_tensor]
  rw [← Mor.seq_push (tAssoc ..).hom, IsoA.hom_inv, Mor.aid_push, Sb.push_tensor, Mor.aid_push]

theorem wing_eq (U : Sb (X ⊗ₒ E)) (W : Sb F) :
    tote e V (wing U W) = wing (tote e V U) W := by
  unfold wing
  rw [show (tote e V U).tensor W =
      tote (leanRight e) V (U.tensor W) from (tensor_eq (leanRight e) V U W).symm]
  unfold tote
  rw [Rule.tensor_push_r, ← Mor.seq_push, ← Mor.seq_push]
  apply congrArg (fun f => Mor.push f _)
  unfold leanRight
  strings

omit [TensorExact N] in
theorem bot_eq : tote e V (⊥ : Sb (X ⊗ₒ E)) = ⊥ := by simp [tote]

end tote

end OAI.NumberTheory.Langlands.FundamentalCurve.Var

