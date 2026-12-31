module

public import OAI.NumberTheory.Langlands.LClip
public import OAI.NumberTheory.Langlands.LFormTensor
public import OAI.NumberTheory.Langlands.BLTensorGap
import OAI.CategoryTheory.Langlands.BFGenTensor
import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Tensor Lipschitz bounds
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac ENNReal NNReal
open MeasureTheory BL BF

universe u
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable {A B : FB C}

theorem bGap_tensor_right_le (L : BL A) (M M' : BL B)
    {K : ℝ} (h : ∀ e, evlen e (win 1 A) ≤ K) :
    (len C).bGap (L.tensor M) (L.tensor M') ≤ K * (len C).bGap M M' := by
  rw [← integral_evGap, ← integral_evGap, ← integral_const_mul]
  refine integral_mono (integrable_evlen _) ((integrable_evlen _).const_mul _) (fun e => ?_)
  rw [evGap_tensor_right]
  exact mul_le_mul_of_nonneg_right (h e) (Length.bGap_nonneg ..)

variable [GenericKit.{u}] [LengthComplete C]
variable {P Q : FG C}

theorem BL.toForm_tensor (L : BL A) (M : BL B) :
    (L.tensor M).toForm = L.toForm.tensor M.toForm := by
  obtain ⟨X,a,rfl⟩ := L.exists_chart
  obtain ⟨Y,b,rfl⟩ := M.exists_chart
  rw [tensor_chart,toForm_act,toForm_act,toForm_act,toForm_base,toForm_base,toForm_base,
    LForm.tensor_reframe,LForm.tensor_base]
  have h : bisoGen (btensorIso a b) = (bisoGen a).tensor (bisoGen b) :=
    IsoA.ext (bgen_tensor a.hom b.hom)
  rw [h]

namespace LForm

theorem Chart.put_tensor {L : LForm P} {M : LForm Q}
    (a : L.Chart A) (b : M.Chart B) (T : BL A) (U : BL B) :
    (a.put T).tensor (b.put U) = (a.tensor b).put (T.tensor U) := by
  rw [put,put,put,tensor_reframe,toForm_tensor]
  rfl

theorem tensor_shift_right (L : LForm P) (M : LForm Q) (t : ℝ) :
    L.tensor (M.shift t) = (L.tensor M).shift t := by
  simpa using tensor_shift L M 0 t

theorem egap_tensor_near (L : LForm P) {M N : LForm Q} (hn : Near M N)
    {K : ℝ≥0} (h : ∀ e, genLen e P ≤ K) :
    egap (L.tensor M) (L.tensor N) ≤ K * egap M N := by
  have h' : ∀ e, evlen e (win 1 L.model) ≤ K := fun e => by
    rw [← genLen_gen, (genLen e).iso L.chart.iso]
    exact h _
  obtain ⟨U,rfl⟩ := M.chart.exists_put hn
  let a := L.chart
  let b := M.chart
  have k : egap ((a.put (BL.base _)).tensor (b.put (BL.base _)))
      ((a.put (BL.base _)).tensor (b.put U)) ≤ K * egap (b.put (BL.base _)) (b.put U) := by
    rw [Chart.put_tensor,Chart.put_tensor,Chart.egap_put,Chart.egap_put,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (bGap_tensor_right_le _ _ _ h')
  simpa using k

open Filter Topology

theorem egap_tensor_right (L : LForm P) (M N : LForm Q)
    {K : ℝ≥0} (h : ∀ e, genLen e P ≤ K) :
    egap (L.tensor M) (L.tensor N) ≤ K * egap M N := by
  suffices k : ∀ X : LForm Q, X ≤ M →
      egap (L.tensor M) (L.tensor X) ≤ K * egap M X by
    simpa [tensor_inf] using k (M ⊓ N) inf_le_left
  intro X hx
  apply le_of_tendsto (tendsto_wgap ..)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with d hd
  rw [wgap_eq_egap (tensor_mono le_rfl hx) hd, ← tensor_shift_right, ← tensor_sup]
  let T := ofSb (M.chart.slice hx d)
  have k : Near M (X ⊔ M.shift (-d)) := by
    rw [← M.chart.put_slice hx hd]
    exact M.chart.near_put T
  exact (egap_tensor_near L k h).trans (by rw [← wgap_eq_egap hx hd]; gcongr; exact wgap_le ..)

theorem egap_tensor_left (L L' : LForm P) (M : LForm Q)
    {K : ℝ≥0} (h : ∀ e, genLen e Q ≤ K) :
    egap (L.tensor M) (L'.tensor M) ≤ K * egap L L' := by
  rw [← egap_reframe _ _ (tBraid _ _), tensor_braid,tensor_braid]
  exact egap_tensor_right _ _ _ h

end LForm
end OAI.NumberTheory.Langlands
