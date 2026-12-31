module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Locker
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Round
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Temperature

/-!
# General windows

Here every width provides a gear corresponding to the bare view *at
that width*, and we can post through any Era of such widths.

For convenience even dummy widths (nonpositive) correspond: for
instance one can reuse the data at width one.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander
open Mirror

namespace Locker

variable {B : Bench} (x : Locker B)

structure Ready : Prop where
  on : x.gear.On
  rank (X : B.N) : x.c.rank X = B.rank X
  stock : Custodian.Stock (g := x.gear) x.shelf

def DockLink (s : Socket B) : Prop :=
  ∃ i : x.c.port.Emb s.port,
    ∀ {X} (p : Sb (s.eye.eval X)), s.ctrl.Supports ⊥ p → ∃ q, i.sb q = p

end Locker

namespace Window

variable {a : Armor} (w : Window a)

structure General : Prop where
  ready (e) : (w.locker e).Ready
  width {e} : 0 < e → (w.locker e).c.W = e
  dock (e) : (w.locker e).DockLink (a.socket (w.view e))
  loom {I : Type} (U : UFrame I) (e : I → ℝ) :
    Saturated U (fun i => (w.locker (e i)).gear)

end Window

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
