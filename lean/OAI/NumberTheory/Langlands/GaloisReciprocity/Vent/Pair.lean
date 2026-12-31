module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Thermal

/-!
# Paired physical heat
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vent

open BlochKato Cal Probability.Langlands.Cov _root_.Matrix EN Filter
open scoped RealInnerProductSpace

variable {m n : Type} [Fintype m] [Fintype n]

/-- The stage physical assertions we need about the probe. -/
structure Pair {R : Type} [CommRing R] [Finite R]
    (G : Geo finiteKit) (A : Matrix n m R) (B : Matrix m n R)
    (t : Tone (Lab.ofFinite (m → R))) (b : ℝ) : Prop where
  onA : On A
  intoB : Into B
  hot (a) : 0 ≤ a → Beam G (heat Port.std A a) t (a*b)
  cold (a) : 0 ≤ a → Beam G (cool Port.std B a) t (a*b)
  cost : dist (t.state G) 0 = b * Real.sqrt 2
  bound (i j) : |t i j| ≤ b

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vent
