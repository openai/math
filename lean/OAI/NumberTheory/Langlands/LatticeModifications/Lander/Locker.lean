module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holder
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitted

/-!
# Year lockers

A Locker houses a gear and the shelf of cuts for use on the paid side.
A payment option constructs a Holder going to a paid lamp (we keep the
gear and shelf fixed across all such options).

A Window for an armor selects
* the bare view at each width,
* a Locker for each width,
* a payment option for each pair of widths: the desired short width and
  the gear width.

Data here are raw; even nonpositive widths may be queried.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander

open CategoryTheory.Langlands
open Mirror PIT

structure Locker (B : Bench) where
  C : Ac.{0}
  [abel : Abel C]
  [measured : Measured C]
  [tauDepth : TauDepth C]
  [semTensor : SemTensor C]
  [profileTensor : ProfileTensor C]
  g : Gadget B.N C
  shelf : Shelf g.c

attribute [instance] Locker.abel Locker.measured Locker.tauDepth Locker.semTensor Locker.profileTensor

namespace Locker

variable {B : Bench} (x : Locker B)

abbrev gear : Gear where
  N := B.N
  C := x.C
  g := x.g

abbrev c := x.g.c

structure Pay where
  lamp : Lamp B
  width : ℝ
  pos : 0 < width
  alpha : ℝ → Scalar lamp.C
  showCut {X : B.N} : x.c.Cut X → lamp.Cut X

variable {x}

@[instance_reducible]
def Pay.holder (y : x.Pay) : Holder y.lamp where
  C := x.C
  g := x.g
  width := y.width
  pos := y.pos
  alpha := y.alpha
  shelf := x.shelf
  showCut := y.showCut

end Locker

structure Window (a : Armor) where
  view : ℝ → a.View
  locker : ℝ → Locker a.B
  pay (d e : ℝ) : (locker e).Pay

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
