/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Mode
public import OAI.NumberTheory.RankCircuits.Rectangle.Sheets
public import OAI.NumberTheory.RankCircuits.Lens.Radial

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096

/-- Internal flight predicates. -/
@[internal] def Params.Passports (z : Params) : NSA.Obj :=
  ★[k := z.k, L := z.L](Stamp → (p : Nat.Primes) → Gauge → Gauge →
    (FinEmb k.K p → (k.K ≃ₐ[ℚ] k.K) → Matrix L L k.K) → Prop)

variable {plain : Bool}

/-- Operations given sections. See `Plates` abbreviations below. -/
structure Printing (z : Sheets plain) where

  /- Vertical section maps -/
  vx (x y : ℝˢ) (A : z.mat) : z.V x ⟶ₕ z.V y
  vy (p : HPrime) (x y : ℝˢ) (A : z.mat) : z.Vy x p ⟶ₕ z.Vy y p
  vy₂ (p : HPrime) (x y : ℝˢ) (A : z.mat) : z.V₂ x p ⟶ₕ z.V₂ y p

  /- Cold slot -/
  ev (s : Slot) (x : ℝˢ) : z.V x ⟶ₕ z.X s
  br (s : Slot) (A : z.branch) : z.X s ⟶ₕ z.X s
  res (s t : Slot) : z.X s ⟶ₕ z.X t
  rad (s : Slot) : RadialView (z.X s)

  /- Hot slot -/
  Y (s : Slot) (p : HPrime) (m : Mode) : z.H.Obj
  ey (s : Slot) (p : HPrime) (x : ℝˢ) : z.Vy x p ⟶ₕ Y s p .canon
  resY (s t : Slot) (p : HPrime) (m : Mode) : Y s p m ⟶ₕ Y t p m
  radY (s : Slot) (p : HPrime) (m : Mode) : RadialView (Y s p m)

  permit : z.Passports
  fly (s : Slot) (p : HPrime) (m n : Mode) (A : z.localMat p) : Y s p m ⟶ₕ Y s p n
  cost (s : Slot) (p : HPrime) (m : Mode) : z.G.R

  /- Mounting -/
  Y₂ (s : Slot) (p : HPrime) : z.H.Obj
  ey₂ (s : Slot) (p : HPrime) (x : ℝˢ) : z.V₂ x p ⟶ₕ Y₂ s p
  ver₂ (s : Slot) (p : HPrime) (A : z.mat) : Y₂ s p ⟶ₕ Y₂ s p
  res₂ (s t : Slot) (p : HPrime) : Y₂ s p ⟶ₕ Y₂ t p
  tray (s : Slot) (p : HPrime) (q : ℕˢ) (m : Mode) : (Y₂ s p).Sub
  pour (s : Slot) (p : HPrime) (q : ℕˢ) (m : Mode) : (tray s p q m).obj ⟶ₕ Y s p m

  /- Lens -/
  Lens (s t : Slot) (p : HPrime) : z.H.Obj
  lo (s t : Slot) (p : HPrime) : Y s p .canon ⟶ₕ Lens s t p
  hi (s t : Slot) (p : HPrime) : Y t p .canon ⟶ₕ Lens s t p
  focus (s t s' t' : Slot) (p : HPrime) : Lens s t p ⟶ₕ Lens s' t' p
  beam (s t : Slot) (p : HPrime) (A B : z.localMat p) : Lens s t p ⟶ₕ Lens s t p

  /- Digit projections -/
  cut (p : HPrime) (x b : ℝˢ) : z.Vy x p ⟶ₕ z.Vy b p
  /-- Arc starting at frequency a (not log), as radial prefix -/
  arc (p : HPrime) (x a : ℝˢ) : RadialView (z.Vy x p)

  /- All operations legal on unrestricted arguments -/
  legal_vx : Legal vx
  legal_vy : Legal vy
  legal_vy₂ : Legal vy₂
  legal_ev : Legal ev
  legal_br : Legal br
  legal_res : Legal res
  legal_rad : Legal rad
  legal_Y : Legal Y
  legal_ey : Legal ey
  legal_resY : Legal resY
  legal_radY : Legal radY
  legal_fly : Legal fly
  legal_cost : Legal cost
  legal_Y₂ : Legal Y₂
  legal_ey₂ : Legal ey₂
  legal_ver₂ : Legal ver₂
  legal_res₂ : Legal res₂
  legal_tray : Legal tray
  legal_pour : Legal pour
  legal_Lens : Legal Lens
  legal_lo : Legal lo
  legal_hi : Legal hi
  legal_focus : Legal focus
  legal_beam : Legal beam
  legal_cut : Legal cut
  legal_arc : Legal arc

attribute [legal]
  Printing.legal_vx
  Printing.legal_vy
  Printing.legal_vy₂
  Printing.legal_ev
  Printing.legal_br
  Printing.legal_res
  Printing.legal_rad
  Printing.legal_Y
  Printing.legal_ey
  Printing.legal_resY
  Printing.legal_radY
  Printing.legal_fly
  Printing.legal_cost
  Printing.legal_Y₂
  Printing.legal_ey₂
  Printing.legal_ver₂
  Printing.legal_res₂
  Printing.legal_tray
  Printing.legal_pour
  Printing.legal_Lens
  Printing.legal_lo
  Printing.legal_hi
  Printing.legal_focus
  Printing.legal_beam
  Printing.legal_cut
  Printing.legal_arc

/-- Full arithmetic operations; intended semantics on validity domains,
formalized in separate `Pages`. -/
structure Plates (plain : Bool) extends Sheets plain where
  printing : Printing toSheets

namespace Plates
variable (z : Plates plain)

/-- Vertical cold section map. -/
abbrev vx := z.printing.vx

/-- Vertical hot section map (middle). -/
abbrev vy := z.printing.vy

/-- Vertical hot section map (double). -/
abbrev vy₂ := z.printing.vy₂

/-- Section evaluation at cold slot. -/
abbrev ev := z.printing.ev

/-- Cold branch action. -/
abbrev br := z.printing.br

/-- Slot restriction. -/
abbrev res := z.printing.res

/-- Radial projectors. -/
abbrev rad := z.printing.rad

/-- Single-bar hot slot, indexed also by local lattice mode. -/
abbrev Y := z.printing.Y

/-- Evaluate hot middle section at canonical slot. -/
abbrev ey : ∀ (s : Slot) (p : HPrime) (x : ℝˢ),
    z.Vy x p ⟶ₕ z.Y s p .canon :=
  z.printing.ey

/-- Single-bar restriction. -/
abbrev resY : ∀ (s t : Slot) (p : HPrime) (m : Mode),
    z.Y s p m ⟶ₕ z.Y t p m :=
  z.printing.resY

/-- Single-bar radial projectors. -/
abbrev radY : ∀ (s : Slot) (p : HPrime) (m : Mode),
    RadialView (z.Y s p m) :=
  z.printing.radY

/-- Which local flights to allow (`Flies`). -/
abbrev permit := z.printing.permit

set_option linter.unusedVariables false in
/-- Single-bar local action; can change mode. -/
abbrev fly : ∀ (s : Slot) (p : HPrime) (m n : Mode) (A : z.localMat p),
    z.Y s p m ⟶ₕ z.Y s p n :=
  z.printing.fly

/-- Lattice cost, measuring enlargement (and hence length deficiency of
change-of-model maps under inclusion). -/
abbrev cost := z.printing.cost

/-- Double-bar hot slot. -/
abbrev Y₂ := z.printing.Y₂

/-- Evaluate double section. -/
abbrev ey₂ : ∀ (s : Slot) (p : HPrime) (x : ℝˢ),
    z.V₂ x p ⟶ₕ z.Y₂ s p :=
  z.printing.ey₂

set_option linter.unusedVariables false in
/-- Double-bar vertical action. -/
abbrev ver₂ : ∀ (s : Slot) (p : HPrime) (A : z.mat),
    z.Y₂ s p ⟶ₕ z.Y₂ s p :=
  z.printing.ver₂

/-- Double-bar restriction. -/
abbrev res₂ : ∀ (s t : Slot) (p : HPrime),
    z.Y₂ s p ⟶ₕ z.Y₂ t p :=
  z.printing.res₂

set_option linter.unusedVariables false in
/-- Subobject presenting single-bar slot, also depending on a shift exponent. -/
abbrev tray : ∀ (s : Slot) (p : HPrime) (q : ℕˢ) (m : Mode),
    (z.Y₂ s p).Sub :=
  z.printing.tray

/-- Presentation map. -/
abbrev pour : ∀ (s : Slot) (p : HPrime) (q : ℕˢ) (m : Mode),
    (z.tray s p q m).obj ⟶ₕ z.Y s p m :=
  z.printing.pour

/-- Gluing object for two aligned hot slots. -/
abbrev Lens := z.printing.Lens

/-- Projection to lens from low-frequency slot. -/
abbrev lo : ∀ (s t : Slot) (p : HPrime),
    z.Y s p .canon ⟶ₕ z.Lens s t p :=
  z.printing.lo

/-- Projection to lens from high-frequency slot. -/
abbrev hi : ∀ (s t : Slot) (p : HPrime),
    z.Y t p .canon ⟶ₕ z.Lens s t p :=
  z.printing.hi

/-- Lens restriction. -/
abbrev focus : ∀ (s t s' t' : Slot) (p : HPrime),
    z.Lens s t p ⟶ₕ z.Lens s' t' p :=
  z.printing.focus

set_option linter.unusedVariables false in
/-- Action by compatible pair of locals. -/
abbrev beam : ∀ (s t : Slot) (p : HPrime) (A B : z.localMat p),
    z.Lens s t p ⟶ₕ z.Lens s t p :=
  z.printing.beam

/-- Hot section prefix. -/
abbrev cut := z.printing.cut

/-- Radial projectors at a chosen starting frequency. -/
abbrev arc := z.printing.arc

@[legal] theorem legal_vx : Legal z.vx := z.printing.legal_vx
@[legal] theorem legal_vy : Legal z.vy := z.printing.legal_vy
@[legal] theorem legal_vy₂ : Legal z.vy₂ := z.printing.legal_vy₂
@[legal] theorem legal_ev : Legal z.ev := z.printing.legal_ev
@[legal] theorem legal_br : Legal z.br := z.printing.legal_br
@[legal] theorem legal_res : Legal z.res := z.printing.legal_res
@[legal] theorem legal_rad : Legal z.rad := z.printing.legal_rad
@[legal] theorem legal_Y : Legal z.Y := z.printing.legal_Y
@[legal] theorem legal_ey : Legal z.ey := z.printing.legal_ey
@[legal] theorem legal_resY : Legal z.resY := z.printing.legal_resY
@[legal] theorem legal_radY : Legal z.radY := z.printing.legal_radY
@[legal] theorem legal_fly : Legal z.fly := z.printing.legal_fly
@[legal] theorem legal_cost : Legal z.cost := z.printing.legal_cost
@[legal] theorem legal_Y₂ : Legal z.Y₂ := z.printing.legal_Y₂
@[legal] theorem legal_ey₂ : Legal z.ey₂ := z.printing.legal_ey₂
@[legal] theorem legal_ver₂ : Legal z.ver₂ := z.printing.legal_ver₂
@[legal] theorem legal_res₂ : Legal z.res₂ := z.printing.legal_res₂
@[legal] theorem legal_tray : Legal z.tray := z.printing.legal_tray
@[legal] theorem legal_pour : Legal z.pour := z.printing.legal_pour
@[legal] theorem legal_Lens : Legal z.Lens := z.printing.legal_Lens
@[legal] theorem legal_lo : Legal z.lo := z.printing.legal_lo
@[legal] theorem legal_hi : Legal z.hi := z.printing.legal_hi
@[legal] theorem legal_focus : Legal z.focus := z.printing.legal_focus
@[legal] theorem legal_beam : Legal z.beam := z.printing.legal_beam
@[legal] theorem legal_cut : Legal z.cut := z.printing.legal_cut
@[legal] theorem legal_arc : Legal z.arc := z.printing.legal_arc

/-- Flight criterion. -/
@[internal] def Flies (s : Slot) (p : HPrime) (m n : Mode) (A : z.localMat p) : Prop :=
  ★[P := z.permit](P s p m n A)

end Plates
end OAI.NumberTheory.RankCircuits.Square
