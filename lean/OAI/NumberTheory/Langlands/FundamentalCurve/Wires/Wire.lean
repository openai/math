module

public import OAI.NumberTheory.Langlands.FundamentalCurve.KEnd
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Scores

/-!
# Normalized meter on wires
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires

open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
  (W : Wires A k)

instance [W.Laws] : KAction W.scalar where
  one := W.scalar_one
  mul := W.scalar_mul
  add := W.scalar_add
  nat := W.scalar_nat

instance [W.Laws] : KTensor W.scalar where
  left := W.scalar_whisker

abbrev End (X : W.C) := KEnd W.scalar X

variable [KAction W.scalar]

/-- Meter on wire endomorphisms, using normalized height. -/
noncomputable def meter (X : W.C) : Meter k (W.End X) where
  rat x := W.score.rat (KEnd.hom x)
  height x := W.score.height (KEnd.hom x) / W.size X

variable {X : W.C}

lemma meter_rat (x : W.End X) :
    (W.meter X).rat x ↔ W.score.rat (KEnd.hom x) := Iff.rfl

lemma meter_height (x : W.End X) :
    (W.meter X).height x = W.score.height (KEnd.hom x) / W.size X := rfl
