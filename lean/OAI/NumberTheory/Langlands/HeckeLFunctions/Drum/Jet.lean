module

public import OAI.NumberTheory.Langlands.ELength
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Capacity

/-!
# An exact jets functor, with evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open ArithmeticIntersections Arith
open scoped Ac ENNReal

/-- Sections (middle), jets (high), evaluation. -/
structure Drum (C V : Ac) where
  mid : AF C V
  high : AF C V
  num : AT mid high

namespace Drum

variable {R : Arith} {V : Ac} [Abel V] (D : Drum R.C V)

/-- Jet of a cut (for rational cuts). -/
def jet (W : R.Bundle) (p : W.Cut) : Sb (D.high W.obj) :=
  D.high.sub (W.sat p)

structure Law (ℓ : Length V ℝ≥0∞) (m : ℝ) : Prop where
  faithful : ℓ.Faithful
  exact : D.high.Exact
  length Y : ℓ (D.high Y) = ENNReal.ofReal (m * R.rk Y)
  mid Y : ℓ (D.mid Y) = ENNReal.ofReal (R.capacity 0 Y)

/-- Criterion for evaluation followed by the jet of the rational arrow e.
Whenever two arrows agree via e, we observe the corresponding equation. -/
def Evaluation (L W : R.Bundle) (e : Mor L.gen W.gen)
    (a : Mor (D.mid L.obj) (D.high W.obj)) : Prop :=
  ∀ (X : R.Bundle) (i : Mor L.obj X.obj) (j : Mor W.obj X.obj),
    L.map X i = e ≫ₐ W.map X j →
      a ≫ₐ D.high.map j = D.num.app L.obj ≫ₐ D.high.map i

/-- Comparison along functors. -/
structure Bridge {C V C' V' : Ac} (D : Drum C V) (D' : Drum C' V')
    (f : AF C C') (g : AF V V') where
  mid : AI (D.mid.seq g) (f.seq D'.mid)
  high : AI (D.high.seq g) (f.seq D'.high)
  num X :
    g.map (D.num.app X) ≫ₐ (high.app X).hom = (mid.app X).hom ≫ₐ D'.num.app (f X)

end Drum

end OAI.NumberTheory.Langlands.HeckeLFunctions
