module

public import OAI.NumberTheory.Langlands.Portrait.PortraitFace
public import OAI.NumberTheory.Langlands.SingularAPI
public import OAI.NumberTheory.Langlands.Score2.SbScore2
import OAI.NumberTheory.Langlands.LForm.CellConv
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-!
# Tensor of residue images and logs

Residue image of a pair-tensor is exact by clipping to actual portraits.
Log compatibility follows by a threshold lower bound and the convolution law.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

universe u
variable [GenericKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable [SemTensor C] [TailTensor C] [LengthComplete C]
variable {A B : FB C}
variable {P Q : FG C} {L : LForm P} {M : LForm Q}
variable {o x : L.Cell} {p y : M.Cell}

namespace Portrait

theorem monotone_tensor (h : x ≤ o) (k : y ≤ p) :
    x.tensor y ≤ o.tensor p := by
  trans o.tensor y
  · rw [← sup_eq_right]
    apply EBT.Cell.ext
    simp only [EBT.Cell.val_sup, LForm.Cell.val_tensor, ← CForm.sup_tensor]
    rw [sup_eq_right.mpr (EBT.Cell.val_le.mpr h)]
  · rw [← sup_eq_right]
    apply EBT.Cell.ext
    simp only [EBT.Cell.val_sup, LForm.Cell.val_tensor, ← CForm.tensor_sup]
    rw [sup_eq_right.mpr (EBT.Cell.val_le.mpr k)]

omit [LocalCore C] [SemTensor C] [TailTensor C] in
private theorem neg_le (x : L.Cell) : BT.shift x (-1) ≤ x := by
  simpa using shift_mono_right x (show (-1:ℝ) ≤ 0 by norm_num)

private theorem hats (h : x ≤ o) (k : y ≤ p) :
    LForm.Cell.tensor (x ⊔ BT.shift o (-1)) (y ⊔ BT.shift p (-1)) ≤
      x.tensor y ⊔ BT.shift (o.tensor p) (-1) := by
  rw [← EBT.Cell.val_le]
  simp only [EBT.Cell.val_sup, LForm.Cell.val_tensor]
  rw [CForm.sup_tensor, CForm.tensor_sup, CForm.tensor_sup]
  have l : x.tensor (BT.shift p (-1)) ≤ BT.shift (o.tensor p) (-1) := by
    simpa only [LForm.Cell.tensor_shift, zero_add] using monotone_tensor
      (show x ≤ BT.shift o 0 by simpa) (le_refl (BT.shift p (-1)))
  have r (z : M.Cell) (hz : z ≤ p) :
      LForm.Cell.tensor (BT.shift o (-1)) z ≤ BT.shift (o.tensor p) (-1) := by
    simpa only [LForm.Cell.tensor_shift, add_zero] using monotone_tensor
      (le_refl (BT.shift o (-1))) (show z ≤ BT.shift p 0 by simpa)
  exact sup_le (sup_le le_sup_left (le_sup_of_le_right (EBT.Cell.val_le.mpr l)))
    (sup_le (le_sup_of_le_right (EBT.Cell.val_le.mpr (r _ k)))
      (le_sup_of_le_right (EBT.Cell.val_le.mpr (r _ (neg_le _)))))

variable [ResidueKit.{u}] [Subsingleton (Eval C)]
variable (a : Portrait o A) (b : Portrait p B)

theorem image_tensor (h : x ≤ o) (k : y ≤ p) :
    (a.tensor b).resid.image ⟨_,monotone_tensor h k⟩ =
      ((res C).mul A B).hom.push ((a.resid.image ⟨x,h⟩).tensor (b.resid.image ⟨y,k⟩)) := by
  obtain ⟨_,⟨c⟩⟩ := a.exists_hat x h
  obtain ⟨_,⟨d⟩⟩ := b.exists_hat y k
  have hx := sup_le h (neg_le _)
  have hy := sup_le k (neg_le _)
  have ht := monotone_tensor hx hy
  rw [← a.resid_image_hat h hx, ← b.resid_image_hat k hy, a.resid_image c hx, b.resid_image d hy,
    ← res_range_tensor, ← c.inc_tensor d a b hx hy ht, ← resid_image]
  refine le_antisymm ((a.tensor b).resid.mono_image (monotone_tensor le_sup_left le_sup_left)) ?_
  rw [← resid_image_hat (a.tensor b) (monotone_tensor h k)
    (sup_le (monotone_tensor h k) (neg_le _))]
  exact (a.tensor b).resid.mono_image (hats h k)

private theorem ge_rect (x : L.Cell) (y : M.Cell) (s t : ℝ) :
    ((res C).mul A B).hom.push
      (((a.resid.log x).ge s).tensor ((b.resid.log y).ge t)) ≤
      ((a.tensor b).resid.log (x.tensor y)).ge (s+t) := by
  rw [Resid.ge_log, Resid.ge_log, Resid.ge_log, ← image_tensor]
  apply Resid.mono_image
  apply le_inf (monotone_tensor inf_le_left inf_le_left)
  rw [neg_add, ← LForm.Cell.tensor_shift]
  exact monotone_tensor inf_le_right inf_le_right

private theorem law (x : L.Cell) :
    (a.resid.log x).law = displacement o x :=
  Score.law_unique _ ⟨inferInstance, fun t => (a.resid.rk_log x t).symm⟩

theorem ge_tensor [BFSingAPI C] (x : L.Cell) (y : M.Cell) (t : ℝ) :
    ((a.tensor b).resid.log (x.tensor y)).ge t =
      ((res C).mul A B).hom.push (((a.resid.log x).tensor (b.resid.log y)).ge t) := by
  let T := (a.tensor b).resid.log (x.tensor y)
  let U := (Sb.pair _ _).tensor (a.resid.log x).toScore (b.resid.log y).toScore
  let e := (res C).mul A B
  change T.ge t = e.hom.push (U.ge t)
  have law_eq : T.law = U.law := by
    dsimp only [T,U]
    rw [IndepPair.law_tensor, law, law, law, LForm.Cell.displacement_tensor]
    rfl
  symm
  apply eq_of_le_of_rk_ge
  · rw [T.ge_eq t]
    refine le_iInf₂ (fun r hr => (e.hom.push_mono (U.ge_le_gt hr)).trans ?_)
    rw [Mor.push_le_iff]
    unfold U
    rw [IndepPair.gt_tensor]
    refine iSup₂_le fun s u => iSup_le fun h => ?_
    have p := (ge_rect a b x y s u).trans (T.ge_antitone h.le)
    rw [Mor.push_le_iff, Sb.tensor_eq_inf] at p
    exact p
  · have k : rk (e.hom.push (U.ge t)) = rk (U.ge t) :=
      (len (Residue C)).sb_push_monic e.hom_monic _
    rw [k, ← Score.law_real_Ici, ← Score.law_real_Ici, law_eq]

end Portrait
end OAI.NumberTheory.Langlands
