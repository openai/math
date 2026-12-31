module

public import OAI.NumberTheory.Langlands.MeterTensor
public import OAI.NumberTheory.Langlands.Sb.SbPair
public import OAI.NumberTheory.Langlands.AF.Scales.ScalesScore
public import OAI.NumberTheory.Langlands.Meter.Proj
import OAI.NumberTheory.Langlands.Meter.Read

/-!
# Operations on subobject meters

Naming convenience: `m.via e` pushes a meter along an iso `e`, and `m.spaceTensor n`
makes the external joint meter. For real targets `m.tensorAdd n` is the latter followed
by real addition (independent sum).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Meter
open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {X Y Z : C}
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
variable (m : Meter (Sb X) S) (n : Meter (Sb Y) T)

/-- Transport along an iso. -/
abbrev via (e : IsoA X Y) : Meter (Sb Y) S := m.push e.rankHom

@[simp] theorem via_refl : m.via (.refl X) = m :=
  ext fun _ _ => Mor.aid_push _

theorem via_trans (e : IsoA X Y) (g : IsoA Y Z) :
    m.via (e.trans g) = (m.via e).via g :=
  ext fun _ _ => e.trans_sub g _

@[simp] theorem via_via_symm (e : IsoA X Y) : (m.via e).via e.symm = m := by
  rw [← via_trans]; simp

@[simp] theorem via_symm_via (e : IsoA Y X) : (m.via e.symm).via e = m := by
  rw [← via_trans]; simp

theorem measure_via (e : IsoA X Y) : (m.via e).measure = m.measure := by
  simp [via, measure_push]

variable [Tensor C] [TensorMeasured C]

/-- External joint existence condition. Automatic under completeness and standard Borel. -/
abbrev BoxJoint : Prop := (m.onLeft (Sb.pair X Y)).Joint (n.onRight (Sb.pair X Y))

/-- External joint. Unspecified when not joint. -/
abbrev spaceTensor : Meter (Sb (X ⊗ₒ Y)) (S × T) :=
  m.tensor n (Sb.pair X Y)

variable (m : Meter (Sb X) ℝ) (n : Meter (Sb Y) ℝ)

/-- Independent external sum. Unspecified when not joint. -/
def tensorAdd : Meter (Sb (X ⊗ₒ Y)) ℝ :=
  (m.spaceTensor n).map (fun p => p.1 + p.2) (measurable_fst.add measurable_snd)

theorem measure_tensorAdd (h : m.BoxJoint n) :
    (m.tensorAdd n).measure =
      (m.measure.prod n.measure).map (fun p => p.1 + p.2) := by
  rw [tensorAdd, measure_map, spaceTensor, measure_tensor h]

end OAI.NumberTheory.Langlands.Meter

/-! ## Additive functors on projectors -/

namespace OAI.NumberTheory.Langlands.Meter
open scoped Ac

variable {C D : Ac} [Abel C] [Abel D] {X Y : C} {S : Type*} [MeasurableSpace S]

theorem proj_of_sub [Ranked (Sb X)] (F : AF C D)
    [Ranked (Sb (F X))] (m : Meter (Sb X) S) (n : Meter (Sb (F X)) S)
    (h : ∀ a, F.sub (m.cell a) ≤ n.cell a) (a) :
    n.proj a = F.map (m.proj a) := by
  by_cases ha : MeasurableSet a
  · have hr (a) : (F.map (m.proj a)).range ≤ n.cell a := by
      refine le_trans ?_ (h a)
      rw [← (m.cell a).lift_incl _ (m.proj_range a).le, AF.map_seq]
      exact Mor.range_seq_le _ _
    refine n.proj_eq_of_range ha _ (hr _) ?_
    rw [← F.map_aid, ← F.map_sub, ← m.proj_compl ha]
    exact hr _
  simp [proj_not_meas _ ha]

variable [Measured C] [Measured D] (m : Meter (Sb X) S)

theorem proj_push {F : AF C D} {r} (s : F.Scales r) (a) :
    (m.push (s.rankHom X)).proj a = F.map (m.proj a) :=
  proj_of_sub F m _ (fun _ => le_rfl) a

theorem proj_push_iso (e : IsoA X Y) (a) :
    (m.push e.rankHom).proj a = e.inv ≫ₐ m.proj a ≫ₐ e.hom := by
  by_cases ha : MeasurableSet a
  · have h (a) : e.hom.Sends (m.cell a) ((m.push e.rankHom).cell a) :=
      fun x hx => ⟨x, hx, rfl⟩
    rw [m.proj_natural _ ha (h _) (h _), ← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]
  simp [proj_not_meas _ ha]

end OAI.NumberTheory.Langlands.Meter

/-! ## Cylinder projectors -/

namespace OAI.NumberTheory.Langlands.Meter
open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C] {X Y : C}
  {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  (m : Meter (Sb X) S) (n : Meter (Sb Y) T)

theorem proj_onLeft (Y : C) (a) :
    (m.onLeft (Sb.pair X Y)).proj a = m.proj a ▷ₐ Y :=
  proj_of_sub (tRight Y) m _ (fun _ => le_rfl) a

theorem proj_onRight (X : C) (b) :
    (n.onRight (Sb.pair X Y)).proj b = X ◁ₐ n.proj b :=
  proj_of_sub (tLeft X) n _ (fun _ => le_rfl) b

variable {m n}

theorem proj_tensor (h : (m.onLeft (Sb.pair X Y)).Joint (n.onRight (Sb.pair X Y)))
    {a b} (ha : MeasurableSet a) (hb : MeasurableSet b) :
    (m.tensor n (Sb.pair X Y)).proj (a ×ˢ b) = m.proj a ⊗ₐ n.proj b := by
  rw [tensor, h.proj_prod ha hb, proj_onLeft, proj_onRight, ← tMap_seq]
  simp

end OAI.NumberTheory.Langlands.Meter

/-! ## Push and external products -/

namespace OAI.NumberTheory.Langlands.Meter
open scoped Ac

variable {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D] {X Y X' Y' : C} {r : ℝ}
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
variable (m : Meter (Sb X) S) (n : Meter (Sb Y) T)

theorem via_eq_iff_proj (e : IsoA X Y) (q : Meter (Sb Y) S) :
    m.via e = q ↔ ∀ a, m.proj a ≫ₐ e.hom = e.hom ≫ₐ q.proj a := by
  constructor
  · rintro rfl a
    rw [via, proj_push_iso, IsoA.hom_inv_seq]
  · intro h
    ext a
    rw [← proj_range, ← proj_range, via, proj_push_iso, h, IsoA.inv_hom_seq]

theorem push_via {F : AF C D} (h : F.Scales r) (e : IsoA X Y) :
    (m.via e).push (h.rankHom Y) = (m.push (h.rankHom X)).via (F.iso e) :=
  ext fun _ _ => h.exact.sub_push e.hom _

variable [Tensor C] [TensorMeasured C]

section Iso

variable (e : IsoA X X') (f : IsoA Y Y')

theorem via_onLeft :
    (m.onLeft (Sb.pair X Y)).via (e.tensor f) =
      (m.via e).onLeft (Sb.pair X' Y') := by
  rw [via_eq_iff_proj]
  intro a
  rw [proj_onLeft, proj_onLeft]
  change _ ≫ₐ (e.hom ⊗ₐ f.hom) = (e.hom ⊗ₐ f.hom) ≫ₐ _
  rw [via, proj_push_iso, ← tMap_seq, ← tMap_seq, IsoA.hom_inv_seq,
    Mor.aid_seq, Mor.seq_aid]

theorem via_onRight :
    (n.onRight (Sb.pair X Y)).via (e.tensor f) =
      (n.via f).onRight (Sb.pair X' Y') := by
  rw [via_eq_iff_proj]
  intro a
  rw [proj_onRight, proj_onRight]
  change _ ≫ₐ (e.hom ⊗ₐ f.hom) = (e.hom ⊗ₐ f.hom) ≫ₐ _
  rw [via, proj_push_iso, ← tMap_seq, ← tMap_seq, IsoA.hom_inv_seq,
    Mor.aid_seq, Mor.seq_aid]

variable {m n}

theorem BoxJoint.via (h : m.BoxJoint n) :
    (m.via e).BoxJoint (n.via f) := by
  rw [BoxJoint, ← via_onLeft _ e f, ← via_onRight _ e f]
  exact Joint.push _ h

theorem via_spaceTensor (h : m.BoxJoint n) :
    (m.spaceTensor n).via (e.tensor f) = (m.via e).spaceTensor (n.via f) := by
  conv_rhs =>
    rw [spaceTensor, tensor, ← via_onLeft _ e f, ← via_onRight _ e f]
  exact h.push_prod _

theorem via_tensorAdd {m : Meter (Sb X) ℝ} {n : Meter (Sb Y) ℝ} (h : m.BoxJoint n) :
    (m.tensorAdd n).via (e.tensor f) = (m.via e).tensorAdd (n.via f) := by
  rw [via, tensorAdd, tensorAdd, push_map, ← via_spaceTensor _ _ h]

end Iso

variable [Tensor D] [TensorMeasured D]
variable (F : TFun C D) (s : F.toAF.Scales r)

theorem push_onLeft :
    (m.onLeft (Sb.pair X Y)).push (s.rankHom _) =
      ((m.push (s.rankHom _)).onLeft (Sb.pair (F X) (F Y))).via (F.mul X Y) := by
  symm
  rw [via_eq_iff_proj]
  intro a
  rw [proj_onLeft, proj_push, proj_push, proj_onLeft]
  simpa only [AF.map_aid] using F.mul_nat (m.proj a) (aid Y)

theorem push_onRight :
    (n.onRight (Sb.pair X Y)).push (s.rankHom _) =
      ((n.push (s.rankHom _)).onRight (Sb.pair (F X) (F Y))).via (F.mul X Y) := by
  symm
  rw [via_eq_iff_proj]
  intro a
  rw [proj_onRight, proj_push, proj_push, proj_onRight]
  simpa only [AF.map_aid] using F.mul_nat (aid X) (n.proj a)

variable {m n}

theorem BoxJoint.push (h : m.BoxJoint n) :
    (m.push (s.rankHom _)).BoxJoint (n.push (s.rankHom _)) := by
  have g := Joint.push (s.rankHom _) h
  rw [push_onLeft, push_onRight] at g
  have := g.push (F.mul X Y).symm.rankHom
  simpa only [via_via_symm] using this

theorem push_spaceTensor (h : m.BoxJoint n) :
    (m.spaceTensor n).push (s.rankHom _) =
      ((m.push (s.rankHom _)).spaceTensor (n.push (s.rankHom _))).via (F.mul X Y) := by
  rw [spaceTensor, tensor, h.push_prod, push_onLeft, push_onRight]
  exact ((h.push F s).push_prod _).symm

theorem push_tensorAdd {m : Meter (Sb X) ℝ} {n : Meter (Sb Y) ℝ} (h : m.BoxJoint n) :
    (m.tensorAdd n).push (s.rankHom _) =
      ((m.push (s.rankHom _)).tensorAdd (n.push (s.rankHom _))).via (F.mul X Y) := by
  rw [tensorAdd, tensorAdd, via, push_map, push_map, push_spaceTensor F s h]

end OAI.NumberTheory.Langlands.Meter
