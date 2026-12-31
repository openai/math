module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Spicy
public import OAI.NumberTheory.Langlands.LatticeModifications.Brine

/-!
Geometric supplier for unary menu.

A finite *flight* of ordinary wells around a wing's footprint.
At each literal inner point, some well is at cap.
Conversely a point rewarded strictly beyond the outer threshold
can reach the outer target by a slide.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dispatch

open Wall
attribute [local instance 2000] Rise.sceneSMul

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {q : Nat.Primes}
  {l : S.Scope q}

abbrev Water (g : Rise l Unit) (z : g.Tags) :=
  Well (l.setting Unit) (g.scene g.base z)

namespace Water

variable {g : Rise l Unit} {z : g.Tags}

def reward (W : Water g z) (x : (g.solo z).Pair) : ℝ :=
  W.height (fun _ => x.string false) (fun _ => x.label)

structure Tall (w : Wing (g.solo z)) (a : ℝ) (W : Water g z) : Prop where
  valid : W.Valid
  unit : W.w = .const 1
  high : a < W.cap
  reach x : a < reward W x → ∃ y ∈ w.tube a, Bay.Slide _ x y

end Water

structure Fountain (l : S.Scope q) : Prop where
  flight {g : Rise l Unit} {z : g.Tags} (w : Wing (g.solo z))
      {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    ∃ L : Finset (Water g z), (∀ W ∈ L, Water.Tall w a W) ∧
      ∀ x ∈ w.tube b, ∃ W ∈ L, Water.reward W x = W.cap

end OAI.NumberTheory.Langlands.LatticeModifications.Dispatch
