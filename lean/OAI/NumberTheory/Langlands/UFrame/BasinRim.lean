module
public import OAI.NumberTheory.Langlands.UFrame.BasinOre
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-! Stability under moving and whiskering raw sails. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.UFrame
open scoped Ac

variable [Serre.Available.{0}] {I : Type} (U : UFrame I) (P : I → Cloud) [Brew]
  (w : ℝ) (X Y Z : (U.brew P).N)

abbrev shaftMove (m : ∀ i, (P i).S.Move) (f : U.Shaft P X Y) : U.Shaft P X Y :=
  fun i ↦ (P i).R.stored.move (m i) (f i)

abbrev shaftLeft (f : U.Shaft P X Y) : U.Shaft P (Z ⊗ₒ X) (Z ⊗ₒ Y) :=
  fun i ↦ (P i).R.active.wl (U.pass P i Z) (f i)

theorem bmat_left (f : U.Shaft P X Y) :
    U.bmat P _ _ (U.shaftLeft P X Y Z f) =
      (U.brew P).R.active.wl Z (U.bmat P _ _ f) := by
  unfold shaftLeft Active.wl
  erw [← U.bmat_wire, ← U.bmat_wire, ← U.bmat_wr, ← U.bmat_seq, ← U.bmat_seq]
  rfl

theorem shaft_iso (f : U.Shaft P X Y) (h : (U.bmat P X Y f).IsIso) :
    (U.shaft P w X Y f).IsIso := by
  obtain ⟨v, s, t⟩ := h
  refine ⟨(U.brew P).W.paneCoeff _ v, ?_, ?_⟩
  · rw [shaft, ← Wires.paneCoeff_seq, s, Wires.paneCoeff_aid]
  · rw [shaft, ← Wires.paneCoeff_seq, t, Wires.paneCoeff_aid]

variable (m : ∀ i, (P i).S.Move)

theorem shaft_move_eq (f g : U.Shaft P X Y)
    (h : U.shaft P w X Y f = U.shaft P w X Y g) :
    U.shaft P w X Y (U.shaftMove P X Y m f) =
      U.shaft P w X Y (U.shaftMove P X Y m g) := by
  change (U.brew P).W.coeff _ w = (U.brew P).W.coeff _ w
  unfold shaftMove
  rw [U.bmat_move, U.bmat_move, (U.brew P).R.coeff_move, (U.brew P).R.coeff_move]
  exact congrArg ((U.brew P).R.storedAt w |>.move (U.cls m)) h

theorem shaft_move_iso (f : U.Shaft P X Y)
    (h : (U.shaft P w X Y f).IsIso) :
    (U.shaft P w X Y (U.shaftMove P X Y m f)).IsIso := by
  change ((U.brew P).W.coeff (U.bmat P X Y f) w).IsIso at h
  change ((U.brew P).W.coeff _ w).IsIso
  unfold shaftMove
  rw [U.bmat_move, (U.brew P).R.coeff_move]
  exact ((U.brew P).R.storedAt w |>.moveIso (U.cls m) h.iso).hom_isIso


theorem shaft_left_eq (f g : U.Shaft P X Y)
    (h : U.shaft P w X Y f = U.shaft P w X Y g) :
    U.shaft P w (Z ⊗ₒ X) (Z ⊗ₒ Y) (U.shaftLeft P X Y Z f) =
      U.shaft P w _ _ (U.shaftLeft P X Y Z g) := by
  change (U.brew P).W.coeff _ w = (U.brew P).W.coeff _ w
  rw [U.bmat_left, U.bmat_left, (U.brew P).R.coeff_wl, (U.brew P).R.coeff_wl]
  exact congrArg ((U.brew P).R.activeAt w |>.wl Z) h

theorem shaft_left_iso (f : U.Shaft P X Y)
    (h : (U.shaft P w X Y f).IsIso) :
    (U.shaft P w (Z ⊗ₒ X) (Z ⊗ₒ Y) (U.shaftLeft P X Y Z f)).IsIso := by
  change ((U.brew P).W.coeff (U.bmat P X Y f) w).IsIso at h
  change ((U.brew P).W.coeff _ w).IsIso
  rw [U.bmat_left, (U.brew P).R.coeff_wl]
  exact ((U.brew P).R.activeAt w |>.wlIso Z h.iso).hom_isIso

end OAI.NumberTheory.Langlands.UFrame
