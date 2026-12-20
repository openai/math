/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Breeze.Unit
public import OAI.NumberTheory.RankCircuits.Freeze.Turntable
public import OAI.NumberTheory.RankCircuits.MW.Breeze.Notice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Breeze
open NSA Growth ScaleSeq HX HX.Obj Square Igneous Freeze

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Assembly VF
open scoped Square.CastFees
variable [PlaceAPI] [SQ.Passage]

namespace Hi
variable {z : Archive} (C : Course z)


abbrev seat (z : Archive) : Stage z.main where
  k := z.vf
  s := hiSlot
  u := hiSlot.nu / hiSlot.mu
  r := QS 5000
  gaps := by trop
  good := by trop
  unit := by trop
  thin := by trop

theorem fee (z : Archive) (F : (z.main.X hiSlot).Flag) :
    (seat z).invoice F = highCost z F := invoice_mu (S:=seat z) rfl F

abbrev rod : Rotor (booth C.radio) (seat z) where
  b := QS 2200
  η := C.eta
  below := by trop
  price := by trop
  grid := by trop

theorem cap : (rod C).Cap amplitude := by unfold Rotor.Cap; trop

abbrev album : Kiwi (rod C) where
  c := C.base
  j := 1
  ρ := 1
  dvd := C.admits_base.1
  nn := zero_le_one
  peg := by
    have e : C.eta * labelCost z.E C.level C.base = hiSlot.a := by
      rw [Course.eta,Course.base,labelCost_hor, Slot.a, hiSlot_eq.1]
      field_simp [(levelPrice_pos z.E C.level hor).ne']
    change HasSt (C.eta * labelCost z.E C.level C.base * _ * _) _
    rw [e,show ((1 : ℤˢ) : ℝˢ) = 1 by standardize; norm_cast,one_pow,mul_one]
    exact slot_ratio (seat z)

abbrev chart := (album C).fruit


theorem mark_play :
    (booth C.radio).play hiSlot (chart C).mark =
      z.main.pilot hiSlot (z.main.vert (C.beltMat C.base)) := by
  have e : (album C).j • C.radio.y = C.y := by
    change (1 : ℤˢ) • C.y = C.y
    standardize; exact one_smul ..
  refine (album C).mark_play.trans ?_
  rw [e,Torch.cold,plain,C.radio.branch_uniform,C.belt_radio]
  rfl

theorem project_mark {F x} (p : z.High.Projects F x) :
    z.High.Projects (((booth C.radio).play hiSlot (chart C).mark).move F) (C.brand x) := by
  rw [mark_play]
  exact p.act _
