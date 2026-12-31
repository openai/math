module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Locker
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Cast
public import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.ShadeDefs

/-!
# Short slits at the window

`Notch` relates a slit in a bare view to an annual slit on all
longer fiscal views. It is required to be compatible, to price on
wires by the width ratio, and to be well-aligned through any shade.
These are requirements on the user of a short slit, not on the
station or its agenda.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lander.Window

open PIT

variable {a : Armor} (w : Window a) (d W : ℝ)

structure Notch (r : Scalar (a.lamp (w.view W)).C) : Prop where
  compatible : (a.lamp (w.view W)).Compatible r
  reads (X : a.B.N) :
    let v := (a.lamp (w.view W)).eval X
    rk (r.app v).range = (d/W) * len _ v
  aligned (e : ℝ) : W ≤ e →
    ∀ S : (w.pay W e).lamp.Shade (a.lamp (w.view W)), S.Sound →
    ∀ X, S.Reduces (X := X)
      (((w.pay W e).alpha (W-d)).app _).range
      (r.app _).range

variable {I : Type} [Serre.Available.{0}] (U : UFrame I)

def slits :
    Set (Scalar (Heart.step U (fun _ => (a.lamp (w.view W)).H)).C) :=
  {t | ∃ d ∈ Set.Icc 1 W, ∃ r, w.Notch d W r ∧
    Stamen.beamCast U _ (fun _ => r) = t}

end OAI.NumberTheory.Langlands.LatticeModifications.Lander.Window
