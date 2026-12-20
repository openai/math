module
public import OAI.NumberTheory.ShaFiniteness.Initial.RiseRange
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC
public import OAI.NumberTheory.RankCircuits.Square.STA.Slot

/-!
# Realified world before rebinding
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)

structure Port extends Play where
  W : WC d.wt
  [sound : W.Sound]
  rc : RCPortal venue W

attribute [instance] Port.sound

namespace Port

variable (u : Port)
variable {X : u.z.C.Obj} {Y : HPrime → u.z.H.Obj}

/-- Prop asserting a bundle link, with prescribed cold and hot links. -/
def Wired (a : u.z.curve.Bundle X Y) (A : u.W.Bundle)
    (l : u.rc.cold.Link X A.obj) (k : ∀ v, (u.rc.hot v).Link (Y (std v.1)) (A.loc v)) : Prop :=
  ∃ r : u.rc.Link a A, r.cold = l ∧ r.hot = k

variable {u}

def Wired.link {a : u.z.curve.Bundle X Y} {A l k}
    (h : u.Wired a A l k) : u.rc.Link a A where
  cold := l
  hot := k
  fits := by obtain ⟨r,-⟩ := h; exact r.fits
  base := by obtain ⟨r,rfl,rfl⟩ := h; exact r.base
  red := by obtain ⟨r,rfl,rfl⟩ := h; exact r.red
  matchCoat := by obtain ⟨r,rfl,rfl⟩ := h; exact r.matchCoat

end Port

/-- A width-independent shape, equipped with links at all widths in both modes. -/
structure Tile (u : Port) (s : Stamp) extends toFace : u.W.Face where
  coat (w : ℝ) : u.W.Coat toFace
  enf : toFace.Bases
  near : ∀ᶠ v in cofinite, enf v = base v
  le_enf (v) : base v ≤ enf v
  ram (v) : (enf v).down (s.ram u.d v.1) ≤ base v
  fee_id (w w') : (coat w).bundle.Fee (coat w').bundle obj.id (max (w-w') 0 * s.nu)
  cold : u.rc.cold.Link (u.z.X (lip s)) obj
  hot (v) : (u.rc.hot v).Link (u.z.Y (lip s) (std v.1) .canon) (loc v)
  deep (v) : (u.rc.hot v).Link (u.z.Y (lip s) (std v.1) .sep) (loc v)
  changeY (v) :
    (hot v).map (deep v) (u.z.changeY (lip s) (std v.1) .canon .sep) = (loc v).id
  can_wire (w) : u.Wired (u.z.slot (lip s) (std w) .canon) (coat w).bundle cold hot
  sep_wire (w) : u.Wired (u.z.slot (lip s) (std w) .sep)
    ((coat w).bundle.modify enf near) cold deep

namespace Tile
variable {u : Port} {s : Stamp} (t : Tile u s)

abbrev can (w) := (t.coat w).bundle
abbrev sep (w) := (t.can w).modify t.enf t.near

def link (w) : u.rc.Link (u.z.slot (lip s) (std w) .canon) (t.can w) :=
  (t.can_wire w).link

def sepLink (w) : u.rc.Link (u.z.slot (lip s) (std w) .sep) (t.sep w) :=
  (t.sep_wire w).link

end Tile

structure World extends Port where
  tile (s : Stamp) : Tile toPort s

end OAI.NumberTheory.ShaFiniteness.Init
