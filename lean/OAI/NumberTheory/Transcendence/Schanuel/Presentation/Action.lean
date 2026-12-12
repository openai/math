module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellAction
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellProduct
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Coherence
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixAction
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellGeometry

/-!
# Wiring the thermal cells

Combine the action of matrix isomorphisms with literal tensor products.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Filter Circuit ShiftedLattice

namespace MatrixIso

variable {ι : Type} {W : Env ι} {A B C D : ThermalReg W.thermalScale}
variable [Sound] [HasInterchange]

private def iso (g : A ⇝ B) : Cell W A ≃o Cell W B where
  toFun := g.enter
  invFun := (invG g).enter
  left_inv x := Cell.ext (act_inv g x.val)
  right_inv x := Cell.ext (act_inv' g x.val)
  map_rel_iff' := act_le_act_iff g _ _

private lemma enter_par (g : A ⇝ C) (h : B ⇝ D) (x : Cell W A) (y : Cell W B) :
    (g ⨷ h).enter (x.tensor y) = (g.enter x).tensor (h.enter y) := by
  apply eq_of_le_of_vol
  · obtain ⟨p,hp,ex⟩ := x.small
    obtain ⟨q,hq,ey⟩ := y.small
    have f := (hp.rescale (Pace.fits_of_eq g.bulk_eq)).push _ _ g.surj
    have k := (hq.rescale (Pace.fits_of_eq h.bulk_eq)).push _ _ h.surj
    rw [← Cell.val_le, enter_val, Cell.tensor_val hp hq ex ey, act, ← Rep.rescale_lat,
      Cell.tensor_val f k]
    · apply Lat.push_le.mpr
      apply Rep.Lit.lat_arrow
      exact (Rep.lit_push (p.rescale (Pace.fits_of_eq g.bulk_eq)) _ _ g.surj).prod
        (Rep.lit_push (q.rescale (Pace.fits_of_eq h.bulk_eq)) _ _ h.surj)
    · rw [Rep.push_lat, Rep.rescale_lat, ex, enter_val]; rfl
    · rw [Rep.push_lat, Rep.rescale_lat, ey, enter_val]; rfl
  · simp only [vol_enter, Cell.vol_tensor, le_refl]

local instance : Wires (Cell W) where
  vac := cellO W unitR
  run := enter
  pack := Cell.tensor
  run_id x := Cell.ext (act_id x.val)
  run_seq g h x := Cell.ext (act_seq g h x.val)
  run_inv g := (iso g).left_inv
  run_inv' g := (iso g).right_inv
  run_par := enter_par
  run_swap x y := Cell.ext (Cell.push_swap x y _ _)
  run_assoc x y z := Cell.ext (Cell.push_assoc x y z _ _)
  run_left x := Cell.ext (Cell.push_left x _ _)
  run_right x := Cell.ext (Cell.push_right x _ _)

local instance : LatticeAction (Cell W) where
  vol_run := vol_enter
  run_sup g := (iso g).map_sup
  run_inf g := (iso g).map_inf
  run_shift g x r := Cell.ext (act_shift g x.val r)
  vol_pack := Cell.vol_tensor
  sup_pack := Cell.sup_tensor
  inf_pack := Cell.inf_tensor
  shift_pack x s y := Cell.shift_tensor x y s

private lemma has : ∃ _ : Wires (Cell W), CellActionLaws W := by
  have span : SpanLaw (Cell W) := fun d g h k r s t hm x =>
    act_span d g h k r s t hm x.val
  have orig : OriginLaw (Cell W) (cellO W) := fun d r h =>
    act_origin_le d r h
  have pair (A B : ThermalReg W.thermalScale) : cellO W (A ◇ B) = cellO W A ⊠ cellO W B :=
    (Cell.cellO_tensor_cellO W A B).symm
  exact ⟨inferInstance,
    { market := inferInstance
      vacuum := rfl
      base_pair := pair
      balanced := balanced (Cell W) (cellO W) span orig pair
      span := span
      origin := orig
      run_val := enter_val
      pack_val := Cell.tensor_val' }⟩

end MatrixIso

public theorem HasCellAction.of_estimates [HasInterchange] : HasCellAction where
  exists_wired _ := MatrixIso.has
