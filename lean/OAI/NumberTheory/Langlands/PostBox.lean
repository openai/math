module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Seam
public import OAI.NumberTheory.Langlands.BlochKato.Square.Post.PostNames
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize

/-!
# Post box and slot API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}

abbrev Packets (G ι : Type) [TopologicalSpace G] [MeasurableSpace G] :=
  Bool → MP G ι

namespace Post

variable (P : Post G ι) (A : Slots G ι S)

@[simp] theorem bare_box : (P.box A).Bare :=
  (A.bare_obj _).tensor (A.bare_obj _)

theorem box_eq (i) :
    P.box A = A.obj (P.get i) ⊗ᵥ A.obj (P.get (!i)) := by
  cases i
  · rfl
  · exact Ivl.tensor_comm ..

@[simp] theorem hi_cut (F) : ((P.cut F).box A).hi = (P.box A).hi := rfl

@[simp] theorem slot_zero (i) : P.slot A i 0 = (P.box A).lo := by
  rw [slot,cyl,Slots.slot_zero,Ivl.cyl_lo,P.box_eq A i]

@[simp] theorem kernel_zero : P.kernel A 0 = (P.box A).lo := by
  rw [kernel,cut_zero]

theorem kernel_cut (F G) :
    (P.cut F).kernel A G = P.kernel A (F + G) := by
  rw [kernel,cut_cut]; rfl

@[simp] theorem cyl_lo (i) : P.cyl A i (A.obj (P.get i)).lo = (P.box A).lo := by
  rw [cyl,Ivl.cyl_lo,P.box_eq A i]

@[simp] theorem cyl_hi (i) : P.cyl A i (A.obj (P.get i)).hi = (P.box A).hi := by
  rw [cyl,Ivl.cyl_hi,P.box_eq A i]

theorem has_cyl {i x} (hx : (A.obj (P.get i)).Has x) :
    (P.box A).Has (P.cyl A i x) := by
  rw [P.box_eq A i]; exact hx.cyl _

theorem cyl_mono (i) : Monotone (P.cyl A i) := Ivl.cyl_mono ..

theorem kernel_eq (F i) : P.kernel A F =
    (A.obj (P.get i)).corect (A.obj (P.get (!i)))
      (A.slot (P.get i) (F i)) (A.slot (P.get (!i)) (F (!i))) := by
  rw [kernel,(P.cut F).box_eq A i]; rfl

end Post

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

@[simp] theorem weight_zero : weight (0 : Packets G ι) = 0 := by
  funext i
  exact MP.mass_zero

theorem weight_add (F K : Packets G ι) :
    weight (F + K) = weight F + weight K :=
  funext fun _ => MP.mass_add ..

theorem weight_nonneg (F : Packets G ι) : 0 ≤ weight F :=
  fun _ => MP.mass_nonneg _

theorem weight_mono : Monotone (weight (G := G) (ι := ι)) :=
  fun _ _ h i => MP.mass_le_mass (h i)

namespace Post

open Langlands

variable (P : Post G ι)

theorem w_cut (F) : (P.cut F).w = P.w - weight F :=
  funext fun _ => Chart.width_cut ..

theorem w_cut_le (F) : (P.cut F).w ≤ P.w :=
  (P.w_cut F).le.trans (sub_le_self _ (weight_nonneg _))

variable {A : Slots G ι S} (h : A.Seams)
include h

theorem has_slot (i X) : (P.box A).Has (P.slot A i X) :=
  P.has_cyl _ (h.mds.has_slot ..)

theorem kernel_sup_eq (F) :
    P.kernel A F = P.slot A false (F false) ⊔ P.slot A true (F true) := by
  rw [P.kernel_eq A _ false]
  exact Ivl.corect_eq (h.mds.has_slot ..) (h.mds.has_slot ..)

theorem has_kernel (F) : (P.box A).Has (P.kernel A F) := by
  rw [P.kernel_sup_eq h]; exact (P.has_slot h ..).sup (P.has_slot h ..)

theorem kernel_single (i X) : P.kernel A (Pi.single i X) = P.slot A i X := by
  rw [kernel_sup_eq P h]
  cases i
  · simpa using sup_eq_left.mpr (P.has_slot h false X).1
  · simpa using sup_eq_right.mpr (P.has_slot h true X).1

theorem slot_mono (i) : Monotone (P.slot A i) :=
  fun _ _ h' => P.cyl_mono _ _ (h.mds.slot_mono _ h')

theorem kernel_mono : Monotone (P.kernel A) := by
  intro _ _ h'
  rw [P.kernel_sup_eq h, P.kernel_sup_eq h]
  exact sup_le_sup (P.slot_mono h _ (h' _)) (P.slot_mono h _ (h' _))

theorem slot_full {i X} (hx : P.w i ≤ X.mass) :
    P.slot A i X = (P.box A).hi := by
  rw [slot,(h.mds.slot_full _).mpr hx,cyl_hi]

theorem smul_box (g : Sym) : g • P.box A = (g • P).box A := by
  rw [box, Slots.box, Ivl.smul_tensor, h.mobile.smul_obj, h.mobile.smul_obj]
  rfl

theorem smul_kernel (g : Sym) (F) : g • P.kernel A F = (g • P).kernel A F :=
  congrArg Ivl.lo ((P.cut F).smul_box h g)

theorem smul_slot (g : Sym) (i X) : g • P.slot A i X = (g • P).slot A i X := by
  rw [← P.kernel_single h, smul_kernel P h, kernel_single _ h]

theorem supports_box : Supports P.wires (P.box A) :=
  P.supports.map (box · A) (fun g => (P.smul_box h g).symm)

theorem supports_slot (i X) : Supports P.wires (P.slot A i X) :=
  P.supports.map (slot · A i X) (fun g => (P.smul_slot h g ..).symm)

theorem supports_kernel (F) : Supports P.wires (P.kernel A F) :=
  P.supports.map (kernel · A F) (fun g => (P.smul_kernel h g ..).symm)

theorem apart_objs (i) :
    Apart (A.obj (P.get (!i))) (A.obj (P.get i)) :=
  h.mobile.apart_obj (h.mobile.apart_obj (Chart.apart_iff.mpr (P.wire_ne i))).symm

theorem apart_obj_slot (i X) :
    Apart (A.obj (P.get (!i))) (A.slot (P.get i) X) :=
  h.mobile.apart_slot (h.mobile.apart_obj (Chart.apart_iff.mpr (P.wire_ne i))).symm _

theorem rk_box : (P.box A).rk = vol P.w := by
  rw [P.box_eq _ false, Ivl.rk_tensor (A.bare_obj _) (P.apart_objs h _),
    h.mds.rk_obj, h.mds.rk_obj]
  rfl

theorem size_slot (i X) :
    (P.box A).size (P.slot A i X) =
      min (max (P.w i) 0) X.mass * max (P.w (!i)) 0 := by
  rw [P.box_eq _ i, slot, cyl,
    Ivl.size_cyl (h.mds.has_slot ..) (A.bare_obj _) (P.apart_objs h _) (P.apart_obj_slot h ..),
    h.mds.size_slot,h.mds.rk_obj]
  rfl

theorem quot_kernel (F) :
    (P.box A).quot (P.kernel A F) = (P.cut F).box A :=
  Ivl.ext (P.has_kernel h F).quot_lo rfl

theorem cost_kernel (F) :
    (P.box A).rk - (P.box A).size (P.kernel A F) = vol (P.w - weight F) := by
  rw [← (P.has_kernel h F).rk_quot, quot_kernel P h, rk_box _ h, w_cut]

theorem slot_sup (i X Y) :
    P.slot A i (X ⊔ Y) = P.slot A i X ⊔ P.slot A i Y := by
  rw [slot, h.mds.slot_sup]
  exact Ivl.cyl_sup _ (A.bare_obj _) (P.apart_obj_slot h ..) (P.apart_obj_slot h ..)

theorem kernel_sup (F K) :
    P.kernel A (F ⊔ K) = P.kernel A F ⊔ P.kernel A K := by
  simp only [kernel_sup_eq P h, Pi.sup_apply, slot_sup P h]
  ac_rfl

end Post

end OAI.NumberTheory.Langlands.BlochKato.Square

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Apart

open BlochKato.Square

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable {α : Type*} [MulAction Sym α] {x : α} {P : Post G ι}
variable (d : Apart x P)
include d

theorem getP (i) : Apart x (P.get i) :=
  d.map (Post.get · i) fun _ => rfl

theorem cutP (F) : Apart x (P.cut F) :=
  d.map (Post.cut · F) fun _ => rfl

theorem swapP : Apart x P.swap :=
  d.map Post.swap fun _ => rfl

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {A : Slots G ι S} (h : A.Seams)
include h

theorem boxP : Apart x (P.box A) :=
  d.map (Post.box · A) fun _ => (P.smul_box h _).symm

theorem slotP (i X) : Apart x (P.slot A i X) :=
  d.map (Post.slot · A i X) fun _ => (P.smul_slot h ..).symm

theorem kernelP (F) : Apart x (P.kernel A F) :=
  d.map (Post.kernel · A F) fun _ => (P.smul_kernel h ..).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Apart
