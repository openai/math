module

public import OAI.NumberTheory.Langlands.RackCellTransfer
public import OAI.NumberTheory.Langlands.Rack.Panel
import OAI.NumberTheory.Langlands.HasBound.Bounded
import OAI.NumberTheory.Langlands.GenericCylinder

/-!
# Passing panel tests in cells
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac NNReal
open LForm

universe u v
variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  {P Q R : FG C} {L : LForm P} {M : LForm Q} {A B : Row (FB C)}

namespace Rack.Panel

open Geometry.Langlands

variable [FBComplement C] [LMS.CompletionTheory.{u}]
  {Ω : Type v} {J : JensenTest Ω} {p : Panel J (FB.system C)} {i : Side}
  {x : Ω → Cell L} {y : Ω → Cell M}
  {u : Ω → FB.system C A} {v : Ω → FB.system C B}

/-- Performing in cells (one sign). -/
structure CellRun (p : Panel J (FB.system C)) (i : Side) (x : Ω → Cell L) : Prop where
  bounded : HasBound x
  le : i.LE (x J.center) (p.T.cell L x)

/-- Same after padding by a polar test. -/
structure CellFace (p : Panel J (FB.system C)) (i : Side) (x : Ω → Cell L) : Prop where
  run : p.CellRun i x
  pad {B : Row (FB C)} {v : Ω → FB.system C B} (h : p.Test {i} v) :
    p.CellRun i (fun t => Cell.tensor (x t) (B.asCell (v t)))

theorem CellRun.move (hx : p.CellRun i x) (e : IsoA P Q)
    (h : ∀ t, CForm.reframe e (x t).val = (y t).val) : p.CellRun i y where
  bounded := by
    have s : EBT.Same (Finish.mk (L.reframe e)) (Finish.mk M) :=
      (Cell.reframe e (x J.center)).same.symm.trans (by rw [Cell.val_reframe, h]; exact (y _).same)
    rw [show y = fun t => EBT.Cell.rebase s (Cell.reframe e (x t)) from
      funext fun _ => EBT.Cell.ext (h _).symm]
    exact (hx.bounded.afterLip (Cell.isometry_reframe e).lipschitzWith).afterLip
      (EBT.Cell.isometry_rebase s).lipschitzWith
  le := by
    cases i <;>
      simp only [Side.pos_LE, Side.neg_LE] <;>
      rw [← EBT.Cell.val_le, ← h, ← p.T.reframe_val_cell e hx.bounded h,
        CForm.reframe_le_reframe, EBT.Cell.val_le] <;> exact hx.le

theorem cellRun_asCell :
    p.CellRun i (fun t => A.asCell (u t)) ↔ Performs p.T {i} u := by
  let a := baseCoord A
  rw [show (fun t => A.asCell (u t)) = (fun t => a.place (u t)) from
    funext fun _ => (place_baseCoord ..).symm]
  have le (r s : FB.system C A) : i.LE (a.place r) (a.place s) ↔ i.LE r s := by cases i <;> simp
  constructor
  · intro h
    have b : HasBound u := by simpa using h.bounded.afterLip a.lip_symm_place
    refine ⟨b, fun j hj => ?_⟩
    rw [show j = i from hj, ← le, ← p.T.cell_place a b]
    exact h.le
  · intro h
    refine ⟨h.bounded.afterLip a.lip_place, ?_⟩
    rw [p.T.cell_place a h.bounded, le]
    exact h.le i rfl

theorem CellRun.rebase {N : LForm P} (hx : p.CellRun i x) {z : Ω → Cell N}
    (h : ∀ t, (x t).val = (z t).val) : p.CellRun i z :=
  hx.move (.refl _) fun t => (CForm.reframe_refl _).trans (h t)

theorem cellFace_asCell :
    p.CellFace i (fun t => A.asCell (u t)) ↔ p.Face {i} u := by
  constructor
  · intro h
    exact p.face (cellRun_asCell.mp h.run).bounded (fun _ _ hv =>
      cellRun_asCell.mp ((h.pad hv).rebase fun _ => (Row.val_asCell_mul ..).symm))
  · intro h
    exact ⟨cellRun_asCell.mpr h.performs, fun hv =>
      (cellRun_asCell.mpr (h.check hv)).rebase fun _ => Row.val_asCell_mul ..⟩

theorem CellFace.move (hx : p.CellFace i x) (e : IsoA P Q)
    (h : ∀ t, CForm.reframe e (x t).val = (y t).val) : p.CellFace i y where
  run := hx.run.move e h
  pad hv := (hx.pad hv).move (e.tensor (.refl _)) fun t => by
    rw [Cell.val_tensor, Cell.val_tensor, ← CForm.tensor_reframe, CForm.reframe_refl, h]

theorem cellFace_coord (a : L.Coord A) :
    p.CellFace i (fun t => a.place (u t)) ↔ p.Face {i} u := by
  rw [← cellFace_asCell]
  exact ⟨fun h => h.move a.iso.symm fun t => CForm.reframe_symm ..,
    fun h => h.move a.iso fun _ => rfl⟩

theorem cellFace_iff (a : L.Coord A) :
    p.CellFace i x ↔ p.Face {i} (fun t => a.place.symm (x t)) := by
  simp [← cellFace_coord a]

theorem CellRun.project {f : Mor P Q} (hx : p.CellRun .pos x) (hf : f.Epic) :
    p.CellRun .pos (fun t => Cell.project hf (x t)) :=
  ⟨hx.bounded.afterLip (Cell.lip_project hf),
    (Cell.mono_project hf hx.le).trans (p.T.le_cell_project hf hx.bounded)⟩

theorem CellRun.restrict {f : Mor Q P} (hx : p.CellRun .neg x) (hf : f.Monic) :
    p.CellRun .neg (fun t => Cell.restrict hf (x t)) :=
  ⟨hx.bounded.afterLip (Cell.lip_restrict hf),
    (p.T.cell_restrict_le hf hx.bounded).trans (Cell.mono_restrict hf hx.le)⟩

theorem CellFace.project {f : Mor P Q} (hx : p.CellFace .pos x) (hf : f.Epic) :
    p.CellFace .pos (fun t => Cell.project hf (x t)) where
  run := hx.run.project hf
  pad hv := ((hx.pad hv).project ((tRight_exact _).map_epic hf)).rebase
    (fun _ => (CForm.project_tensor ..).symm)

theorem CellFace.restrict {f : Mor Q P} (hx : p.CellFace .neg x) (hf : f.Monic) :
    p.CellFace .neg (fun t => Cell.restrict hf (x t)) where
  run := hx.run.restrict hf
  pad hv := ((hx.pad hv).restrict ((tRight_exact _).map_monic hf)).rebase
    (fun _ => (CForm.restrict_tensor ..).symm)

theorem CellRun.sum (hx : p.CellRun i x) (hy : p.CellRun i y) :
    p.CellRun i (fun t => Cell.sum (x t) (y t)) where
  bounded := (hx.bounded.prodMk hy.bounded).afterLip Cell.lip_sum
  le := by
    rw [p.T.cell_sum hx.bounded hy.bounded]
    cases i <;> exact CForm.mono_sum hx.le hy.le

theorem CellFace.sum (hx : p.CellFace i x) (hy : p.CellFace i y) :
    p.CellFace i (fun t => Cell.sum (x t) (y t)) where
  run := hx.run.sum hy.run
  pad hv := ((hx.pad hv).sum (hy.pad hv)).move _ (fun _ => CForm.reframe_sum_tensor ..)

namespace CellFace

theorem snd (h : p.CellFace i (fun t => Cell.sum (x t) (y t))) : p.CellFace i y := by
  cases i with
  | pos =>
    exact (h.project (bip.short_inl _ _).epic).move (.refl _) fun _ => by
      rw [CForm.reframe_refl, Cell.val_project, Cell.val_sum, CForm.eject_snd]
  | neg =>
    exact (h.restrict (bip.short_inr _ _).monic).move (.refl _) fun _ => by
      rw [CForm.reframe_refl, Cell.val_restrict, Cell.val_sum, CForm.eject_inr]

theorem const (z : Cell L) : p.CellFace i (fun _ => z) := by
  obtain ⟨_, M, _, ⟨a⟩⟩ := L.slot
  apply snd (x := fun _ => (0 : Cell M))
  exact (cellFace_iff a).mpr (p.face_of_mem (p.full.closed.const _))

private theorem braid (h : p.CellFace i (fun t => Cell.tensor (x t) (y t))) :
    p.CellFace i (fun t => Cell.tensor (y t) (x t)) :=
  h.move _ (fun _ => CForm.tensor_braid ..)

private theorem peel {N : LForm R} {z : Ω → Cell N}
    (h : p.CellFace i (fun t => Cell.tensor (Cell.sum (x t) (y t)) (z t))) :
    p.CellFace i (fun t => Cell.tensor (y t) (z t)) := by
  apply snd (x := fun t => Cell.tensor (x t) (z t))
  refine h.move ((tRight R).bipIso P Q) fun _ => ?_
  rw [Cell.val_tensor, Cell.val_sum, ← CForm.reframe_sum_tensor]
  exact CForm.reframe_symm ((tRight R).bipIso P Q).symm _

private theorem pair (a : L.Coord A) (b : M.Coord B)
    (hx : p.CellFace i x) (hy : p.CellFace i y) :
    p.CellFace i (fun t => Cell.tensor (x t) (y t)) := by
  rw [cellFace_iff a] at hx
  rw [cellFace_iff b] at hy
  exact (cellFace_asCell.mpr (hx.mul hy)).move (a.iso.tensor b.iso) fun t => by
    erw [Cell.val_tensor, Row.val_asCell_mul, ← CForm.tensor_reframe,
      ← a.val_place, ← b.val_place]
    simp

theorem tensor (hx : p.CellFace i x) (hy : p.CellFace i y) :
    p.CellFace i (fun t => Cell.tensor (x t) (y t)) := by
  obtain ⟨_, _, _, ⟨a⟩⟩ := L.slot
  obtain ⟨_, _, _, ⟨b⟩⟩ := M.slot
  exact (pair b a ((const 0).sum hy) ((const 0).sum hx)).peel.braid.peel

end CellFace

theorem cellFace_thin (thin : ¬0 < len (FG C) P) : p.CellFace i x := by
  have := L.cell_subsingleton thin
  rw [show x = fun _ => 0 from Subsingleton.elim ..]
  exact .const _

end Rack.Panel
end OAI.NumberTheory.Langlands
