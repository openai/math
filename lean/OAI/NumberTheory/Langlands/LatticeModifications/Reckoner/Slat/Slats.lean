module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Fire
public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Spool
public import OAI.NumberTheory.Langlands.LatticeModifications.SpinFresh.Bright

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

namespace Slat

open CategoryTheory.Langlands
open scoped Ac
open SpinFresh
set_option autoImplicit false

variable [GenericKit.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

variable {Y : FB C} (v : Spigot Y)

/-- Use physical batteries, taking windows literally. -/
def drum (w : ℝ) : Spigot (store Y w) where
  carrier := store v.carrier w
  val := liftMap ((win w).map v.val)

/-- Use generic fiber literally. -/
def spindle : Spigot (gen C Y) where
  carrier := gen C v.carrier
  val := (gen C).map v.val

/-- Full meaning of fresh on physical battery. -/
structure Pulses : Prop where
  window (w : ℝ) : 0 < w → Spins (pulley C w).semi rank (len _) (drum v w)
  q (w : ℝ) : QLinear (Depths.Win C w)
  qgen : QLinear (FG C)
  generic : Spins (ActionA.regular _).semi (len (FG C)) (len _) (spindle v)
  open_drum (w : ℝ) : 0 < w → Fire.Open rank (drum v w)
  open_spindle : Fire.Open (len (FG C)) (spindle v)

variable (C) in
omit [GenericKit] [LengthComplete C] in
theorem drum_law (w : ℝ) (hw : 0 < w) : (pulley C w).semi.RotorSpec rank (len _) :=
  (pulley_spec C hw).semi

variable (C) in
theorem spindle_law :
    (ActionA.regular (FG C)).semi.RotorSpec (len (FG C)) (len _) :=
  (spool_spec C).semi

end Slat
end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
