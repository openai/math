module

public import OAI.NumberTheory.Langlands.WD.StringOp
import OAI.NumberTheory.Langlands.WD.ScaleN
import OAI.NumberTheory.Langlands.WD.CG.CGSum
import OAI.NumberTheory.Langlands.WD.Class

/-!
# Clebsch–Gordan for strings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

theorem tensor_tensor_tensor_comm (A B C D : WD k W) :
    ((A.tensor B).tensor (C.tensor D)).Iso ((A.tensor C).tensor (B.tensor D)) := by
  simp only [← cl_eq_iff, cl_tensor]
  exact mul_mul_mul_comm _ _ _ _

variable (X Y : FRep k W) (hx : X.OpenKer) (hy : Y.OpenKer) (m n : ℕ)

private theorem tensor_term (a : ℕ) :
    ((ofZero X hx).tensor (CG.term k W m n a)).Iso
      (string (X.tateWeil a) (hx.tateWeil _) (m + n - 2 * a)) := by
  unfold CG.term CG.line
  refine (tensor_string_left _ _ _ _ rfl).trans (FRep.Iso.string _ _ _ ?_)
  rw [FRep.tensor_tateWeil, FRep.iso_tateWeil_iff]
  exact X.tensor_one

/-- Tensor product of two strings: one string for each common position. -/
theorem tensor_string_string :
    ((string X hx m).tensor (string Y hy n)).Iso
      (pi fun a : Fin (min m n + 1) => string ((X.tensor Y).tateWeil a.val)
        ((hx.tensor hy).tateWeil _) (m + n - 2 * a.val)) := by
  refine ((string_eq_tensor X hx m).tensor (string_eq_tensor Y hy n)).trans ?_
  refine (tensor_tensor_tensor_comm ..).trans ?_
  rw [tensor_ofZero]
  refine ((Iso.refl _).tensor (CG.cg k W m n)).trans ?_
  refine (tensor_pi ..).trans (Iso.pi fun a => ?_)
  exact tensor_term (X.tensor Y) (hx.tensor hy) m n a.val

end OAI.NumberTheory.Langlands.WD
