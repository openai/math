module

public import OAI.NumberTheory.Langlands.Portrait
public import OAI.NumberTheory.Langlands.LocalResidue
public import OAI.NumberTheory.Langlands.Resid
import OAI.NumberTheory.Langlands.Make
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Logarithms in the residue of a portrait

Paper 4, §rates:tangent. If the basepoint o has a portrait A, we have residue
images on the cut lattice of res A. We can thus apply the tangent law at o.

Proof: Use inclusive points clipped within one width of o. They have portraits.
Images in residue send sup to sup, since the same is true in a window;
their prescriptions for log thresholds give the right ranks by a one-sided derivative.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac
open Filter Topology

universe u
variable [ResidueKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
variable {A B E D : FB C}

omit [ResidueKit] [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] [Measured C] in
private theorem desc_range {Z : Ac} [Abel Z] (F : AF (FB C) Z)
    (f : Mor B A) (g : Mor D A) :
    (F.map (bip.desc f g)).range = (F.map f).range ⊔ (F.map g).range := by
  rw [← (F.bipIso _ _).inv_epic.range_seq, F.bipIso_desc, bip.range_desc]

theorem res_range_le_of_eventually (f : Mor B A) (g : Mor D A)
    (h : ∀ᶠ d in 𝓝[>] 0, ((win d).map f).range ≤ ((win d).map g).range) :
    ((res C).map f).range ≤ ((res C).map g).range := by
  have e := desc_range (res C).toAF f g
  have r : (len (Residue C)).rk ((res C).map (bip.desc f g)) =
      (len (Residue C)).rk ((res C).map g) := by
    refine tendsto_nhds_unique ((rk_res (bip.desc f g)).congr' ?_) (rk_res g)
    filter_upwards [h] with d h
    rw [Length.rk, Length.rk, desc_range, sup_eq_right.mpr h]
  apply sup_eq_right.mp
  symm
  apply eq_of_le_of_rk_ge le_sup_right
  rw [← e]
  exact r.le

variable [GenericKit.{u}] [LengthComplete C]
variable {P : FG C} {L : LForm P} {o x y z : L.Cell}

namespace Portrait

open Geometry.Langlands

variable (a : Portrait o A)

def value (b : Portrait x B) (h : x ≤ o) : Sb (res C A) :=
  ((res C).map (b.inc a h)).range

theorem ratio_value (b : Portrait x B) (h : x ≤ o) :
    Tendsto (fun d => gap x (BT.shift o (-d)) / d) (𝓝[>] 0) (𝓝 (rk (a.value b h))) :=
  (rk_res (b.inc a h)).congr' (by
    filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
    rw [rk_inc _ _ _ hd.le])

theorem value_mono (b : Portrait x B) (c : Portrait y D) (h : x ≤ y) (k : y ≤ o) :
    a.value b (h.trans k) ≤ a.value c k := by
  rw [value, ← inc_trans b c a h k, AF.map_seq]
  exact Mor.range_seq_le ..

theorem value_sup (b : Portrait x B) (c : Portrait y D) (e : Portrait z E)
    (h : x ≤ o) (k : y ≤ o) (l : z ≤ o) (m : z = x ⊔ y) :
    a.value e l = a.value b h ⊔ a.value c k := by
  subst z
  refine le_antisymm ?_
    (sup_le (a.value_mono b e le_sup_left l) (a.value_mono c e le_sup_right l))
  rw [value, value, value, ← desc_range]
  refine res_range_le_of_eventually _ _ (.of_forall fun d => ?_)
  rw [desc_range, sup_range b c e a h k]

omit [ResidueKit] [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] in
include a in
theorem exists_hat (x : L.Cell) (h : x ≤ o) :
    ∃ B, Nonempty (Portrait (x ⊔ BT.shift o (-1)) B) := by
  rw [exists_iff]
  let y := x ⊔ BT.shift o (-1)
  have k : y ≤ o := sup_le h (by simpa using shift_mono_right o (show (-1:ℝ) ≤ 0 by norm_num))
  obtain ⟨S,hS⟩ := a.chart.put_interval y.val ((BL.base A).move (-1)) (BL.base A)
    (by
      rw [a.chart.put_move, a.chart.put_base]
      have l : (BT.shift o (-1)).val ≤ y.val := le_sup_right
      rw [EBT.Cell.val_shift, ← a.mk_form] at l
      simpa using l)
    (by rw [a.chart.put_base, a.mk_form]; exact k)
  exact ⟨_,hS⟩

private theorem exists_resid :
    ∃ R : Resid o (Sb (res C A)), ∀ x : L.Cell, ∀ B, ∀ b : Portrait x B, ∀ h : x ≤ o,
      R.image ⟨x,h⟩ = a.value b h := by
  have v : BT.shift o (-1) ≤ o := by simpa using shift_mono_right o
                                      (show (-1:ℝ) ≤ 0 by norm_num)
  choose D d using fun x : Set.Iic o => a.exists_hat x.val x.prop
  let f (x : Set.Iic o) := a.value (d x).some (sup_le x.prop v)
  have hr (x : Set.Iic o) : Tendsto (fun t => gap x.val (BT.shift o (-t)) / t)
      (𝓝[>] 0) (𝓝 (rk (f x))) := by
    refine (a.ratio_value ..).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht
    rw [gap_eq, gap_eq, sup_assoc,
      sup_eq_right.mpr (shift_mono_right o (neg_le_neg ht.le))]
  obtain ⟨R,hR⟩ := Resid.from_ratio f
    (fun x y => value_sup _ _ _ _ _ _ _ (by simp [sup_assoc, sup_left_comm])) hr
    (by rw [LForm.mass_cell, Sb.rk_top, len_res, ← len_gen]; exact ((len (FG C)).iso a.iso).symm)
  refine ⟨R, fun x B b h => ?_⟩
  rw [hR]
  symm
  exact eq_of_le_of_rk_ge (a.value_mono b _ le_sup_left _)
    (tendsto_nhds_unique (hr ⟨x,h⟩) (a.ratio_value b h)).le

def resid : Resid o (Sb (res C A)) := a.exists_resid.choose

theorem resid_image (b : Portrait x B) (h : x ≤ o) :
    a.resid.image ⟨x,h⟩ = ((res C).map (b.inc a h)).range :=
  a.exists_resid.choose_spec x B b h

theorem resid_image_floor (h : BT.shift o (-1) ≤ o) :
    a.resid.image ⟨BT.shift o (-1),h⟩ = ⊥ := by
  rw [a.resid_image (a.shift _)]
  change a.value (a.shift _) h = _
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [rk_bot]
  refine (tendsto_nhds_unique (a.ratio_value (a.shift _) h)
    (tendsto_const_nhds.congr' ?_)).le
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht
  rw [gap_eq, sup_eq_right.mpr (shift_mono_right o (neg_le_neg ht.le))]
  simp

theorem resid_image_hat (h : x ≤ o) (k : x ⊔ BT.shift o (-1) ≤ o) :
    a.resid.image ⟨_,k⟩ = a.resid.image ⟨_,h⟩ := by
  change a.resid.image (⟨x,h⟩ ⊔ ⟨_,le_sup_right.trans k⟩) = _
  rw [Resid.image_sup, a.resid_image_floor, sup_bot_eq]

open CForm

/-- Criterion for mapping into the residue image. -/
theorem resid_image_le {f : Mor B A} (h : x ≤ o)
    (hf : Integral (Finish.mk (LForm.base B)) x.val ((gen C).map f ≫ₐ a.iso.hom)) :
    ((res C).map f).range ≤ a.resid.image ⟨x,h⟩ := by
  have k : x ⊔ BT.shift o (-1) ≤ o :=
    sup_le h (by simpa using shift_mono_right o (show (-1:ℝ) ≤ 0 by norm_num))
  obtain ⟨D,⟨b⟩⟩ := a.exists_hat x h
  rw [← a.resid_image_hat h k, a.resid_image b k]
  have t : x.val ≤ (x ⊔ BT.shift o (-1)).val := le_sup_left
  let g := (base B).lift b (hf.mono le_rfl t)
  have e : f = g ≫ₐ b.inc a k := by
    apply gen_faithful
    apply a.iso.hom_isIso.cancel_right.mp
    rw [AF.map_seq, Mor.seq_assoc, gen_inc, gen_lift]
    simp [base]
  rw [e, AF.map_seq]
  exact Mor.range_seq_le ..

end Portrait
end OAI.NumberTheory.Langlands
