/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module

public import OAI.NumberTheory.RankCircuits.Flags.VolView

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj

open Growth NSA Arena
open scoped Classical

set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Regularized probability, finest view. -/
abbrev unitView (V : C.Obj) : C.View G := V.volView G le_rfl

@[legal] theorem legal_unitView : Legal (@unitView G κ C) := by unfold unitView; legal

variable (V)

theorem carrier_unitView : V.unitView.carrier = V := rfl
theorem unit_unitView : V.unitView.unit = V.volumeUnit := rfl

theorem read_unitView (x) : V.unitView.read x = x / V.volumeUnit := by
  rw [Chart.read, Chart.rel, V.unit_unitView]
  rw [Scale.res_val]

theorem mass_unitView : V.unitView.mass = V.dim / V.volumeUnit := by
  rw [Arena.Obj.mass_eq, V.read_unitView]

theorem mass_unitView_le : V.unitView.mass ≤ 1 := by
  rw [V.mass_unitView]
  exact (div_le_one V.volumeUnit_pos).mpr V.dim_le_volumeUnit

namespace Flag

variable {V} (X Y : V.Flag)
variable {a : ℝˢ}


abbrev finePt := V.fine.project X X.fits_same

@[legal] theorem legal_finePt : Legal (@finePt G κ C) := by unfold finePt; legal

@[trop_unfold] abbrev d := X.finePt.d Y.finePt
@[cash_rule] theorem d_def : X.d Y = X.finePt.d Y.finePt := rfl
@[legal] theorem legal_d : Legal (@d G κ C) := by unfold d; legal

@[trop_unfold] abbrev owe := X.finePt.owe Y.finePt
@[cash_rule] theorem owe_def (a) : X.owe Y a = X.finePt.owe Y.finePt a := rfl
@[legal] theorem legal_owe : Legal (@owe G κ C) := by unfold owe; legal

@[trop_unfold] abbrev tail := X.finePt.tail Y.finePt
@[cash_rule] theorem tail_def (a) : X.tail Y a = X.finePt.tail Y.finePt a := rfl
@[legal] theorem legal_tail : Legal (@tail G κ C) := by unfold tail; legal

@[trop_unfold] abbrev norm := X.finePt.norm
@[cash_rule] theorem norm_def : X.norm = X.finePt.norm := rfl
@[legal] theorem legal_norm : Legal (@norm G κ C) := by unfold norm; legal

@[simp] theorem finePt_zero : (0 : V.Flag).finePt = 0 := V.fine.project_zero

theorem finePt_const (m : G.Mod a) : (V.const a m).finePt = V.fine.const (G.res a) :=
  V.fine.project_const m

theorem finePt_inf : (X ⊓ Y).finePt = X.finePt ⊓ Y.finePt :=
  V.fine.project_inf X.fits_same Y.fits_same

theorem finePt_sup : (X ⊔ Y).finePt = X.finePt ⊔ Y.finePt :=
  V.fine.project_sup X.fits_same Y.fits_same

theorem finePt_add : (X + Y).finePt = X.finePt + Y.finePt :=
  V.fine.project_add X.fits_same Y.fits_same


theorem finePt_scale (m : G.Mod a) :
    (X.scale a m).finePt = G.res a • X.finePt :=
  V.fine.project_scale X.fits_same m

theorem finePt_shift (m : G.Mod a) :
    (X.shift a m).finePt = X.finePt.shift (G.res a) :=
  V.fine.project_shift X.fits_same m

theorem finePt_seg (m : G.Mod a) :
    (X.seg Y a).finePt = X.finePt.seg Y.finePt (G.res a) :=
  V.fine.project_seg X.fits_same Y.fits_same m

theorem finePt_clip (m : G.Mod a) (n : 0 ≤ a) :
    (X.clip a m).finePt = X.finePt.clip (G.res a) :=
  V.fine.project_clip X.fits_same m n

theorem finePt_mono : Monotone (@finePt G κ C V) :=
  fun _ _ => V.fine.project_mono

theorem box.finePt {X : V.Flag} (h : X.box a) (m : G.Mod a) :
    X.finePt.box (G.res a) :=
  V.fine.box_project m h

abbrev unitPt := V.unitView.project X X.fits_same

@[legal] theorem legal_unitPt : Legal (@unitPt G κ C) := by unfold unitPt; legal

@[trop_unfold] abbrev nd := X.unitPt.d Y.unitPt
@[cash_rule] theorem nd_def : X.nd Y = X.unitPt.d Y.unitPt := rfl
@[legal] theorem legal_nd : Legal (@nd G κ C) := by unfold nd; legal

@[trop_unfold] abbrev nd₁ := X.unitPt.d₁ Y.unitPt
@[cash_rule] theorem nd₁_def : X.nd₁ Y = X.unitPt.d₁ Y.unitPt := rfl
@[legal] theorem legal_nd₁ : Legal (@nd₁ G κ C) := by unfold nd₁; legal

@[trop_unfold] abbrev npair := X.unitPt.pair Y.unitPt
@[cash_rule] theorem npair_def : X.npair Y = X.unitPt.pair Y.unitPt := rfl
@[legal] theorem legal_npair : Legal (@npair G κ C) := by unfold npair; legal

@[trop_unfold] abbrev nowe := X.unitPt.owe Y.unitPt
@[cash_rule] theorem nowe_def (a) : X.nowe Y a = X.unitPt.owe Y.unitPt a := rfl
@[legal] theorem legal_nowe : Legal (@nowe G κ C) := by unfold nowe; legal

@[trop_unfold] abbrev ntail := X.unitPt.tail Y.unitPt
@[cash_rule] theorem ntail_def (a) : X.ntail Y a = X.unitPt.tail Y.unitPt a := rfl
@[legal] theorem legal_ntail : Legal (@ntail G κ C) := by unfold ntail; legal

@[trop_unfold] abbrev nnorm := X.unitPt.norm
@[cash_rule] theorem nnorm_def : X.nnorm = X.unitPt.norm := rfl
@[legal] theorem legal_nnorm : Legal (@nnorm G κ C) := by unfold nnorm; legal

@[trop_unfold] abbrev ntr := X.unitPt.tr
@[cash_rule] theorem ntr_def : X.ntr = X.unitPt.tr := rfl
@[legal] theorem legal_ntr : Legal (@ntr G κ C) := by unfold ntr; legal

@[simp] theorem unitPt_zero : (0 : V.Flag).unitPt = 0 := V.unitView.project_zero

theorem unitPt_const (m : G.Mod a) : (V.const a m).unitPt = V.unitView.const (G.res a) :=
  V.unitView.project_const m

theorem unitPt_inf : (X ⊓ Y).unitPt = X.unitPt ⊓ Y.unitPt :=
  V.unitView.project_inf X.fits_same Y.fits_same

theorem unitPt_sup : (X ⊔ Y).unitPt = X.unitPt ⊔ Y.unitPt :=
  V.unitView.project_sup X.fits_same Y.fits_same

theorem unitPt_add : (X + Y).unitPt = X.unitPt + Y.unitPt :=
  V.unitView.project_add X.fits_same Y.fits_same


theorem unitPt_scale (m : G.Mod a) :
    (X.scale a m).unitPt = G.res a • X.unitPt :=
  V.unitView.project_scale X.fits_same m

theorem unitPt_shift (m : G.Mod a) :
    (X.shift a m).unitPt = X.unitPt.shift (G.res a) :=
  V.unitView.project_shift X.fits_same m

theorem unitPt_seg (m : G.Mod a) :
    (X.seg Y a).unitPt = X.unitPt.seg Y.unitPt (G.res a) :=
  V.unitView.project_seg X.fits_same Y.fits_same m

theorem unitPt_clip (m : G.Mod a) (n : 0 ≤ a) :
    (X.clip a m).unitPt = X.unitPt.clip (G.res a) :=
  V.unitView.project_clip X.fits_same m n

theorem unitPt_mono : Monotone (@unitPt G κ C V) :=
  fun _ _ => V.unitView.project_mono

theorem box.unitPt {X : V.Flag} (h : X.box a) (m : G.Mod a) :
    X.unitPt.box (G.res a) :=
  V.unitView.box_project m h

theorem tr_finePt : X.finePt.tr = X.tr := by
  rw [finePt, Arena.Obj.tr_project, V.read_fine]
theorem pair_finePt : X.finePt.pair Y.finePt = X.pair Y := by
  rw [finePt, finePt, Arena.Obj.pair_project, V.read_fine]
theorem d₁_finePt : X.finePt.d₁ Y.finePt = X.d₁ Y := by
  rw [finePt, finePt, Arena.Obj.d₁_project, V.read_fine]

theorem d_sq_pair : (X.d Y)^2 = X.pair X + Y.pair Y - 2 * X.pair Y := by
  rw [d, Pt.d_sq_pair, pair_finePt, pair_finePt, pair_finePt]

theorem owe_zero : X.owe Y 0 = X.over Y := by
  rw [owe, finePt, finePt, Arena.Obj.owe_zero_project, V.read_fine]
theorem owe_eq (m : G.Mod a) : X.owe Y (G.res a) = (X.shift a m).over Y := by
  rw [← owe_zero, owe, owe, finePt_shift, Pt.owe_shift, zero_add]
theorem owe_eq_val (x : G.R) : X.owe Y x = (X.shift x x.mod).over Y := by
  simpa only [Scale.res_val] using X.owe_eq Y x.mod
theorem tail_eq_val (x : G.R) : X.tail Y x = (X.shift x x.mod ⊔ Y).d Y := by
  rw [d, finePt_sup, finePt_shift, Scale.res_val]
  rfl
theorem d_zero : X.d 0 = X.norm := by rw [d, finePt_zero]; rfl

theorem ntr_eq : X.ntr = X.tr / V.volumeUnit := by
  rw [ntr, unitPt, Arena.Obj.tr_project, V.read_unitView]
theorem npair_eq : X.npair Y = X.pair Y / V.volumeUnit := by
  rw [npair, unitPt, unitPt, Arena.Obj.pair_project, V.read_unitView]
theorem nd₁_eq : X.nd₁ Y = X.d₁ Y / V.volumeUnit := by
  rw [nd₁, unitPt, unitPt, Arena.Obj.d₁_project, V.read_unitView]
theorem nd_sq : (X.nd Y)^2 = (X.d Y)^2 / V.volumeUnit := by
  cash only [X.d_sq_pair Y, X.unitPt.d_sq_pair Y.unitPt, X.npair_eq X, Y.npair_eq Y, X.npair_eq Y]
theorem nowe_zero : X.nowe Y 0 = X.over Y / V.volumeUnit := by
  rw [nowe, unitPt, unitPt, Arena.Obj.owe_zero_project, V.read_unitView]
theorem nowe_eq (x : G.R) : X.nowe Y x = X.owe Y x / V.volumeUnit := by
  rw [owe_eq_val, ← nowe_zero, nowe, nowe, unitPt_shift, Pt.owe_shift, zero_add, Scale.res_val]
theorem ntail_sq (x : G.R) : (X.ntail Y x)^2 = (X.tail Y x)^2 / V.volumeUnit := by
  rw [tail_eq_val, ←nd_sq, nd, unitPt_sup, unitPt_shift, Scale.res_val]
  rfl
theorem nd_zero : X.nd 0 = X.nnorm := by rw [nd, unitPt_zero]; rfl
theorem nnorm_sq : X.nnorm^2 = X.norm^2 / V.volumeUnit := by
  rw [← nd_zero, nd_sq, d_zero]

end Flag

end OAI.NumberTheory.RankCircuits.HX.Obj
