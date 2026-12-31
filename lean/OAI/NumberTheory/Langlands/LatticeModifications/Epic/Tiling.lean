module

public import OAI.NumberTheory.Langlands.LatticeModifications.FacetTail
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Bills
import OAI.NumberTheory.Langlands.GenericCylinder
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# Length estimate for a pair of receipts
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic

open CategoryTheory.Langlands
open Filter
open scoped Ac



variable [GenericKit.{0}] {A : Ac.{0}} [Abel A] [TauDepth A] [Measured A]
  [LengthComplete A]

variable [LocalCore A] [SemTensor A] [TailTensor A] [StarTensor A]
  [WindowTensor A] [Subsingleton (Eval A)]
  {B D T : FB A} {w : ℝ}

lemma length_minor_receipt (hw : 0 ≤ w)
    (x : Sb (win w B)) (y : Sb (win w D))
    (K : Sb (gen _ B)) (L : Sb (gen _ D)) :
    rk L * rk (x ⊓ genRed w K) + rk K * rk (y ⊓ genRed w L) - w * rk K * rk L ≤
      rk (facet w (x ⊓ genRed w K) (y ⊓ genRed w L)) := by
  obtain ⟨e⟩ := (evalLaw A).nonempty_of_neZero
  have eq : evlen e = len A := by
    ext X
    rw [← integral_evlen, show (fun d => evlen d X) = (fun _ => evlen e X) from
      funext fun d => congrArg (fun a => evlen a X) (Subsingleton.elim d e)]
    simp
  let x' := x ⊓ genRed w K
  let y' := y ⊓ genRed w L
  have ff := facet_length (x := x') (y := y') hw e hw
    ((killed_win ..).sub _) ((killed_win ..).sub _)
  rw [eq] at ff
  exact (convolution_lower hw inf_le_right inf_le_right).trans ff.ge

lemma gap_pair (hw : 0 ≤ w)
    (K : Sb (gen _ B)) (L : Sb (gen _ D)) (x : Sb (win w B)) (y : Sb (win w D)) :
    gap ((genRed w K).tensor (genRed w L)) (x.tensor y) ≤
      rk L * gap (genRed w K) x + rk K * gap (genRed w L) y := by
  have h := length_minor_receipt hw x y K L
  rw [facet_width hw, inf_comm x, inf_comm y] at h
  have h' := h.trans (rk_mono <| le_inf
    (Sb.tensor_mono inf_le_left inf_le_left) (Sb.tensor_mono inf_le_right inf_le_right))
  have eq : rk ((genRed w K).tensor (genRed w L)) = w * (rk K * rk L) := by
    rw [← genRed_tensor, rk_genRed, max_eq_left hw]
    exact congrArg (w * ·) (Sb.rk_tensor K L)
  rw [gap,gap,gap,eq,rk_genRed,rk_genRed,max_eq_left hw]
  linarith only [h']

end OAI.NumberTheory.Langlands.LatticeModifications.Epic
