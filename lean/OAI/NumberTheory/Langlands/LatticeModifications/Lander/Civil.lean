module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Locker
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.ShadeDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Temperature

/-!
# Civil windows

The bare view is read at every positive width. This is compatible
with measuring by a gear at an arbitrary larger width:

* bare is the narrow side of a shade,
* the wide lamp measures through that Holder,
* scalars at all depths are available, including as passive
  endomorphisms on the unit.

Only the salable cuts need participate in the comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lander

open scoped Ac

set_option autoImplicit false

namespace Locker.Pay

open PIT

variable {B : Bench} {x : Locker B}

structure Civil (y : x.Pay) (d e : ℝ) (bare : Lamp B) : Prop where
  valid : y.holder.Valid
  width : y.width = d
  good : y.lamp.Good
  fit : Nonempty y.lamp.eye.Fitted
  backlit : y.lamp.eye.Backlit
  unit : y.lamp.unit = 1
  factor : y.lamp.factor = e / d
  tau : y.alpha d = y.lamp.τ
  inner : y.lamp.Inner (y.alpha (e - d))
  zero {s} : s ≤ 0 → ∀ X, (y.alpha s).app X = aid _
  add {s t} : 0 ≤ s → 0 ≤ t → ∀ X,
    (y.alpha (s+t)).app X = (y.alpha s).app X ≫ₐ (y.alpha t).app X
  kill (X) : (y.alpha e).app X = 0
  shade : ∃ S : y.lamp.Shade bare, S.Sound

end Locker.Pay

namespace Window

variable {a : Armor} (w : Window a)

structure Civil : Prop where
  civil {d e} : 0 < d → d ≤ e → (w.pay d e).Civil d e (a.lamp (w.view d))
  width {e} : 0 < e → (w.locker e).c.W = e
  rank (e X) : (w.locker e).c.rank X = a.B.rank X
  stock (e) : Custodian.Stock (g := (w.locker e).gear) (w.locker e).shelf
  sal (e) {X Y} {U : (w.locker e).c.Cut X} {V : (w.locker e).c.Cut Y} :
    (w.locker e).shelf.sal U → (w.locker e).shelf.sal V →
    (w.locker e).shelf.sal ((w.locker e).g.rect U V)
  tick (t : ℝ) : ∃ f : Mor (tUnit a.B.N) (tUnit a.B.N),
    ∀ d e, (w.pay d e).lamp.eval.map f =
      ((w.pay d e).alpha t).app ((w.pay d e).lamp.eval (tUnit a.B.N))

/-- For the actual models even cuts off the shelf need to be
available. -/
def Clear : Prop := ∀ e {X} (U : (w.locker e).c.Cut X), (w.locker e).shelf.sal U

end Window

end OAI.NumberTheory.Langlands.LatticeModifications.Lander
