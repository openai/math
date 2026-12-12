module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.PushPull

/-!
# Direct sum of cells
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice Matrix

variable {ι : Type}

abbrev ThermalReg.combine {w : ThermalScale ι} (X Y : ThermalReg w) : ThermalReg w :=
  (X.toReg.sum Y).post w

section

variable {w : ThermalScale ι} {X Y Z : Reg ι}

lemma BoundedSurj.cols {M : Mats Z.toFrame X} {N : Mats Z.toFrame Y} {r : ℝ}
    (h : BoundedSurj w X Z M r) (k : BoundedSurj w Y Z N r) :
    BoundedSurj w (X.sum Y) Z (fun i => fromCols (M i) (N i)) r := by
  obtain ⟨R,e,H⟩ := h.has_right
  refine ⟨h.peer.sums k.peer, h.fare.fromCols k.fare, (fun i => fromRows (R i) 0),
    ?_, H.fromRows .zero⟩
  intro i
  rw [fromCols_mul_fromRows, e, Matrix.mul_zero, add_zero]

end

variable [Sound] {W : Env ι} {X Y Z : ThermalReg W.thermalScale}
    {x x' : Cell W X} {y y' : Cell W Y} {z z' : Cell W Z}

lemma Sends.origin_zero (p : ComparableDims W.thermalScale X Y) {M : Mats Y.toFrame X} (h : Fare W M 0) :
    Sends (cellO W X) (cellO W Y) M := by simpa using origin p h

namespace Cell

private lemma origin_sum (p : ComparableDims W.thermalScale X Y) :
    ((cellO W X).plate p.left.fits).sum ((cellO W Y).plate p.right.fits) =
      (cellO W (X.combine Y)).val := by
  have l : ComparableDims W.thermalScale X (X.combine Y) := p.left
  have r : ComparableDims W.thermalScale Y (X.combine Y) := p.right
  apply le_antisymm
  · exact Lat.sum_le.mpr ⟨(Sends.origin_zero l (Fare.one.fromRows .zero)).arrow,
      (Sends.origin_zero r (Fare.zero.fromRows .one)).arrow⟩
  · exact Lat.le_sum.mpr ⟨(Sends.origin_zero l.symm (Fare.one.fromCols .zero)).arrow',
      (Sends.origin_zero r.symm (Fare.zero.fromCols .one)).arrow'⟩

def plus (x : Cell W X) (y : Cell W Y) (p : ComparableDims W.thermalScale X Y) : Cell W (X.combine Y) where
  point := {
    val := (x.plate p.left.fits).sum (y.plate p.right.fits)
    same := by
      rw [← val_cellO, ← origin_sum p]
      exact Lat.same_sum (Lat.same_rescale x.same _) (Lat.same_rescale y.same _) }
  small := (x.small_plate p.left.fits).sum (y.small_plate p.right.fits)

lemma plus_plate (x : Cell W X) (y : Cell W Y) (p : ComparableDims W.thermalScale X Y)
    {d} (s : W.Fits (X.combine Y).bulk d) :
    (x.plus y p).plate s =
      (x.plate (p.left.fits.trans s)).sum (y.plate (p.right.fits.trans s)) := by
  change ((x.plate _).sum (y.plate _)).rescale s = _
  rw [Lat.rescale_sum, rescale_plate, rescale_plate]

lemma plus_val (x : Cell W X) (y : Cell W Y) (p : ComparableDims W.thermalScale X Y) :
    (x.plus y p).val = (x.plate p.left.fits).sum (y.plate p.right.fits) := rfl

lemma plus_origin (p : ComparableDims W.thermalScale X Y) :
    (cellO W X).plus (cellO W Y) p = cellO W (X.combine Y) :=
  Cell.ext (origin_sum p)

lemma plus_mono (p : ComparableDims W.thermalScale X Y) (h : x ≤ x') (k : y ≤ y') :
    x.plus y p ≤ x'.plus y' p :=
  Lat.sum_mono (plate_mono h _) (plate_mono k _)

lemma plus_shift (x : Cell W X) (y : Cell W Y) (p : ComparableDims W.thermalScale X Y) (s : ℝ) :
    shift (x.plus y p) s = (shift x s).plus (shift y s) p := by
  apply Cell.ext
  rw [val_shift, plus_val, plus_val, Lat.shift_sum, plate_shift, plate_shift]

lemma vol_plus (x : Cell W X) (y : Cell W Y) (p : ComparableDims W.thermalScale X Y) :
    vol (x.plus y p) = vol x * W.ratio X.bulk (X.combine Y).bulk +
      vol y * W.ratio Y.bulk (X.combine Y).bulk := by
  rw [← liftH_inj (H := OAI.Analysis.RealGerm W.U), liftH_vol, plus_val, Lat.vol_sum, map_add,
    vol_plate, vol_plate]

end Cell

variable {M : Mats Z.toFrame X} {N : Mats Z.toFrame Y}

lemma sends_cols {p : ComparableDims W.thermalScale X Y} :
    Sends (x.plus y p) z (fun i => fromCols (M i) (N i)) ↔ Sends x z M ∧ Sends y z N := by
  constructor
  · intro h
    have a := h.plate (W.fits_refl Z.bulk)
    rw [Cell.plate_self, Cell.plus_plate, Lat.arrow_cols] at a
    exact ⟨⟨p.left.trans h.peer, a.1⟩, ⟨p.right.trans h.peer, a.2⟩⟩
  · rintro ⟨h,k⟩
    refine ⟨h.peer.sums k.peer, ?_⟩
    change ((x.plus y p).plate _).Arrow _ _
    rw [Cell.plus_plate, Lat.arrow_cols]
    exact ⟨h.arrow, k.arrow⟩

lemma Pushes.cols (h : Pushes x z M) (k : Pushes y z' N) :
    Pushes (x.plus y (h.peer.trans k.peer.symm)) (z ⊔ z') (fun i => fromCols (M i) (N i)) := by
  have hs (i) : Surj (fromCols (M i) (N i)) := by
    obtain ⟨R,e⟩ := (h.surj i).right
    apply Surj.of_right (N := fromRows R 0)
    rw [fromCols_mul_fromRows, e, Matrix.mul_zero, add_zero]
  refine ⟨h.peer.sums k.peer, hs, ?_⟩
  change ((x.plus y _).plate _).push _ _ _ = _
  rw [Cell.plus_plate, Cell.val_sup, ← h.push, ← k.push]
  apply eq_of_forall_ge_iff
  intro l
  rw [Lat.push_le, Lat.arrow_cols, sup_le_iff, Lat.push_le, Lat.push_le]
  rfl
