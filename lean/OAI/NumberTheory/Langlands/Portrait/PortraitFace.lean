module

public import OAI.NumberTheory.Langlands.PortraitResid
public import OAI.NumberTheory.Langlands.Velocity
public import OAI.NumberTheory.Langlands.TensorSb

import OAI.CategoryTheory.Langlands.Reduction
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.FBTensorStrict
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# The face map and velocity logs

The face map sends generic cuts to residue cuts, via strict lifts.
Velocity logs are computed by this map.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Portrait

open CategoryTheory.Langlands Geometry.Langlands

open scoped Ac
open Filter

universe u
variable [ResidueKit.{u}] [GenericKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] [LengthComplete C]
variable {A B E D : FB C}
variable {P Q : FG C} {L : LForm P} {M : LForm Q} {o : L.Cell} {p : M.Cell}

variable (a : Portrait o A) (b : Portrait p B)

@[expose] def frame (i : Mor D A) : Mor (gen C D) P := (gen C).map i ≫ₐ a.iso.hom

omit [ResidueKit] [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] in
theorem frame_integral (i : Mor D A) :
    CForm.Integral (Finish.mk (LForm.base D)) o.val (a.frame i) := by
  rw [← a.mk_form, CForm.integral_mk]
  exact ((LForm.baseChart _).integral_iff a.chart _).mpr ⟨i, (Mor.aid_seq _).symm⟩

omit [ResidueKit] [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] in
theorem frame_range_le {i : Mor D A} {j : Mor E A} :
    (a.frame i).range ≤ (a.frame j).range ↔
      ((gen C).map i).range ≤ ((gen C).map j).range := by
  rw [frame, frame, Mor.range_seq, Mor.range_seq]
  exact a.iso.hom_monic.push_le_push

def face (S : Sb P) : Sb (res C A) :=
  let l : CutLift (a.iso.inv.push S) := Classical.ofNonempty
  ((res C).map l.incl).range

theorem face_spec (S : Sb P) :
    ∃ (D : FB C) (i : Mor D A), i.StrictMono ∧ (a.frame i).range = S ∧
      a.face S = ((res C).map i).range := by
  let l : CutLift (a.iso.inv.push S) := Classical.ofNonempty
  refine ⟨_,l.incl,l.mono,?_,rfl⟩
  rw [frame, Mor.range_seq, l.range, ← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]

theorem res_frame_le {i : Mor D A} {j : Mor E A} (hj : j.StrictMono)
    (h : (a.frame i).range ≤ (a.frame j).range) :
    ((res C).map i).range ≤ ((res C).map j).range :=
  res_range_le_of_eventually i j (.of_forall ((hj.gen_range_iff i).mp (a.frame_range_le.mp h)))

theorem res_face_le (i : Mor D A) (S : Sb P) (h : (a.frame i).range ≤ S) :
    ((res C).map i).range ≤ a.face S := by
  obtain ⟨_,j,hj,rfl,k⟩ := a.face_spec S
  exact k.symm ▸ a.res_frame_le hj h

theorem face_mono : Monotone a.face := by
  intro S T h
  obtain ⟨_,i,_,rfl,k⟩ := a.face_spec S
  rw [k]
  exact a.res_face_le i T h

theorem face_frame {i : Mor D A} (hi : i.StrictMono) :
    a.face (a.frame i).range = ((res C).map i).range := by
  refine le_antisymm ?_ (a.res_face_le i _ le_rfl)
  obtain ⟨_,j,_,h,k⟩ := a.face_spec (a.frame i).range
  exact k.symm ▸ a.res_frame_le hi h.le

theorem rk_face (S : Sb P) : rk (a.face S) = rk S := by
  obtain ⟨_,i,hi,rfl,k⟩ := a.face_spec S
  rw [k]
  change (len (Residue C)).rk _ = (len (FG C)).rk _
  rw [Length.rk_monic _ hi.res, frame, Length.rk_monic _ (hi.gen.seq a.iso.hom_monic),
    len_res, len_gen]

open CForm EBT

theorem ge_velocity [VelocityKit.{u}] (F : Score2 (Sb P)) (t : ℝ) :
    (a.resid.log ((L.velocity F).ray o 1)).ge t = a.face (F.ge t) := by
  symm
  refine eq_of_le_of_rk_ge ?_ ?_
  · obtain ⟨_,i,_,h,k⟩ := a.face_spec (F.ge t)
    rw [k, Resid.ge_log]
    apply resid_image_le
    change Integral _ _ (a.frame i)
    rw [Cell.val_inf, integral_inf, Cell.val_shift, L.velocity_ray_val]
    refine ⟨a.frame_integral i, ?_⟩
    have e : F.scale 1 = F := Score2.toScore_injective (Score.scale_one _)
    rw [← integral_eshift t, eshift_add, neg_add_cancel, eshift_zero, e]
    exact ((integral_eshift t).mpr (a.frame_integral i)).to_advance h.le
  · rw [Resid.rk_log, L.velocity_displacement_one, Score.law_real_Ici, rk_face]

omit [GenericKit] [LengthComplete C] in
theorem res_range_tensor (i : Mor D A) (j : Mor E B) :
    ((res C).map (i ⊗ₐ j)).range =
      ((res C).mul A B).hom.push ((((res C).map i).range).tensor ((res C).map j).range) := by
  rw [← ((res C).mul D E).hom_epic.range_seq, ← STFun.mul_nat, Mor.range_seq, Mor.range_tensor]

theorem face_tensor (S : Sb P) (T : Sb Q) :
    (a.tensor b).face (S.tensor T) =
      ((res C).mul A B).hom.push ((a.face S).tensor (b.face T)) := by
  obtain ⟨_,i,hi,rfl,e⟩ := a.face_spec S
  obtain ⟨_,j,hj,rfl,f⟩ := b.face_spec T
  have h : a.frame i ⊗ₐ b.frame j = (a.tensor b).frame (i ⊗ₐ j) := by
    rw [frame, frame, tMap_seq, frame, gen_tensor, tensor_hom]
  have m : (i ⊗ₐ j).StrictMono :=
    wr_seq_wl i j ▸ (hi.tensor_right _).seq (hj.tensor_left _)
  rw [e, f, ← Mor.range_tensor, h, face_frame _ m, res_range_tensor]

variable {f : Mor P Q} {x : L.Cell} {y : M.Cell}

theorem push_face_le (h : Integral o.val p.val f) (S : Sb P) :
    ((res C).map (a.lift b h)).push (a.face S) ≤ b.face (f.push S) := by
  obtain ⟨_,i,_,rfl,k⟩ := a.face_spec S
  rw [k, ← Mor.range_seq, ← AF.map_seq]
  apply res_face_le
  rw [frame, frame, AF.map_seq, Mor.seq_assoc, gen_lift, ← Mor.seq_assoc, Mor.range_seq]

theorem push_image_le (h : Integral o.val p.val f) (k : x ≤ o) (l : y ≤ p)
    (hxy : Integral x.val y.val f) :
    ((res C).map (a.lift b h)).push (a.resid.image ⟨x,k⟩) ≤ b.resid.image ⟨y,l⟩ := by
  obtain ⟨D,⟨c⟩⟩ := a.exists_hat x k
  have k' : x ⊔ BT.shift o (-1) ≤ o :=
    sup_le k (by simpa using shift_mono_right o (show (-1:ℝ) ≤ 0 by norm_num))
  have l' : y ⊔ BT.shift p (-1) ≤ p :=
    sup_le l (by simpa using shift_mono_right p (show (-1:ℝ) ≤ 0 by norm_num))
  rw [← a.resid_image_hat k k', ← b.resid_image_hat l l', a.resid_image c,
    ← Mor.range_seq, ← AF.map_seq]
  apply resid_image_le
  rw [AF.map_seq, Mor.seq_assoc, gen_lift, ← Mor.seq_assoc, gen_inc]
  have hc := c.frame_integral (aid D)
  rw [frame, AF.map_aid, Mor.aid_seq] at hc
  apply hc.seq
  rw [Cell.val_sup, Cell.val_sup, Cell.val_shift, Cell.val_shift, integral_sup]
  exact ⟨hxy.mono le_rfl le_sup_left, ((integral_eshift _).mpr h).mono le_rfl le_sup_right⟩

theorem push_ge_le (h : Integral o.val p.val f) (hxy : Integral x.val y.val f) (t : ℝ) :
    ((res C).map (a.lift b h)).push ((a.resid.log x).ge t) ≤ (b.resid.log y).ge t := by
  rw [Resid.ge_log, Resid.ge_log]
  apply push_image_le
  rw [Cell.val_inf, Cell.val_inf, Cell.val_shift, Cell.val_shift, integral_inf]
  exact ⟨h.mono inf_le_left le_rfl, ((integral_eshift _).mpr hxy).mono inf_le_right le_rfl⟩

theorem ge_bridge (e : IsoA P Q) (h : reframe e o.val = p.val)
    (hxy : reframe e x.val = y.val) (t : ℝ) :
    ((res C).map (a.bridge b e h).hom).push ((a.resid.log x).ge t) = (b.resid.log y).ge t := by
  obtain ⟨u,v⟩ := (reframe_eq e).mp h
  obtain ⟨i,j⟩ := (reframe_eq e).mp hxy
  rw [← (a.lift_eq b u _).mpr (a.gen_bridge b e h)]
  refine le_antisymm (a.push_ge_le b u i t) ?_
  have r : b.lift a v ≫ₐ a.lift b u = aid B := by
    apply gen_faithful
    apply b.iso.hom_isIso.cancel_right.mp
    rw [AF.map_aid, AF.map_seq, Mor.seq_assoc, gen_lift, ← Mor.seq_assoc, gen_lift,
      Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid, Mor.aid_seq]
  have k := ((res C).map (a.lift b u)).push_mono (b.push_ge_le a v j t)
  rwa [← Mor.seq_push, ← AF.map_seq, r, AF.map_aid, Mor.aid_push] at k

end OAI.NumberTheory.Langlands.Portrait
