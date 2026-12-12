module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Tail
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Basic

/-!
# Tail bounds in thermal systems and state spaces

Interface add-on: symmetric tail fee with circuit and W laws, plus
uniform tail control on GHZ steps (polynomial control suffices).
In engines, quantitative displacement bound for doors near identity
at an exponential scale corresponding to a strike.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel
open CAT
open scoped unitInterval

open Circuit Presentation Filter
open scoped Matrix.Norms.L2Operator

namespace ThermalSystem

variable {ι : Type} {w : ThermalScale ι}

class Buffered (E : ThermalSystem w) where
  [tail : ∀ X, Tail (E X)]
  [wTail : ∀ X, WTail (E X)]
  [massTail : MassTail E.state]
  tailNorm_ghz {X} (hw : ThermalReg.Warm X) {b t b' t' : ℝ} (h : b ≤ t) (h' : b' ≤ t') (s : ℝ) :
    s * tailNorm (E.ghz X b t) (E.ghz X b' t') s ≤
      100 * dist (E.ghz X b t) (E.ghz X b' t') ^ 2
  dist_run_close {X : ThermalReg w} (d : X ⇝ X) {s : ℝ} (hs : 0 < s)
    (h : ∀ᶠ i in w.U, ‖d.mat i - 1‖ ≤ Real.exp (-3 * s / w.temp i)) (x : E X) :
    dist (run d x) x ≤ 2 * tailNorm (E.cold X) x s

attribute [implicit_reducible] Buffered.tail
attribute [instance] Buffered.tail Buffered.wTail Buffered.massTail

end ThermalSystem

namespace Broadcast

class Buffered (B : Broadcast) where
  [tail : ∀ X, Tail (B X)]
  [wTail : ∀ X, WTail (B X)]
  [massTail : MassTail B.S]
  tailNorm_ghz (X : Type) [Alphabet X] {b t b' t' : ℝ} (h : b ≤ t) (h' : b' ≤ t') (s : ℝ) :
    s * tailNorm (B.ghz X b t) (B.ghz X b' t') s ≤
      100 * dist (B.ghz X b t) (B.ghz X b' t') ^ 2

attribute [implicit_reducible] Buffered.tail
attribute [instance] Buffered.tail Buffered.wTail Buffered.massTail

end Broadcast

namespace StateSpace

class Buffered (A : StateSpace) where
  [tail : ∀ X, Tail (A X)]
  [wTail : ∀ X, WTail (A X)]
  [massTail : MassTail A.S]
  tailNorm_anchor (X : Type) [Alphabet X] (b t s : ℝ) :
    s * tailNorm (A.anchor X b) (A.anchor X t) s ≤
      100 * dist (A.anchor X b) (A.anchor X t) ^ 2

attribute [implicit_reducible] Buffered.tail
attribute [instance] Buffered.tail Buffered.wTail Buffered.massTail

end StateSpace

end OAI.NumberTheory.Transcendence.Schanuel
