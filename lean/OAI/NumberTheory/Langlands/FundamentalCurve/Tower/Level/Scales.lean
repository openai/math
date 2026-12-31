module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Sweep
public import OAI.NumberTheory.Langlands.FundamentalCurve.Length

/-!
# Scaling and exhaustion theorem statements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Topology
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)


/-- Entire loss of X on the named places. -/
def On (V : Finset (Option Nat.Primes)) (X : L.H.C) : Prop :=
  L.H.deg X = ∑ v ∈ V, L.compactLength v X

namespace Sweep

variable {L} (s : L.Sweep)

/-- Paper 2 fc:disp:scaling. `A.domain C f` is the image of the graph
projection to A. Thus its quotient is the pole loss. We give the
statements directly on this quotient object. -/
structure Scales : Prop where
  compact (v X) [IsTorsion X] :
    L.compactLength v (s.jet.c X) = s.factor * L.compactLength v X
  transverse (X) [IsTorsion X] : L.transverse (s.jet.c X) = s.factor * L.transverse X
  rat {A C : L.H.Bundle} {f} (hf : A.Rat C f) :
    (s.jet.bundle A).Rat (s.jet.bundle C) (s.jet.g.map f)
  compact_pole {A C : L.H.Bundle} {f} (hf : A.Rat C f) (v) :
    L.compactLength v ((s.jet.bundle A).domain (s.jet.bundle C) (s.jet.g.map f)).quot =
      s.factor * L.compactLength v (A.domain C f).quot
  transverse_pole {A C : L.H.Bundle} {f} (hf : A.Rat C f) :
    L.transverse ((s.jet.bundle A).domain (s.jet.bundle C) (s.jet.g.map f)).quot =
      s.factor * L.transverse (A.domain C f).quot
  /-- In particular, fc:disp:exhaust, even without the thinness
  or inverse pole bounds. -/
  exhaust {V} (u : L.H.Isogeny) (hu : L.On V u.loss) :
    L.On V (s.jet.isogeny u).loss

  pure {u : L.H.Isogeny} : L.Pure u → L.Pure (s.jet.isogeny u)

end Sweep

structure Displacement (D : Set L.Sweep) : Prop extends L.Displaces D where
  scales s : s ∈ D → s.Scales
  guards : L.Guards D

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
