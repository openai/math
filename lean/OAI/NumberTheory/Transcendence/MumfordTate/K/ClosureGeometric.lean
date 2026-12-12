module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.ClosureDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tate


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.K.Closure

open Matrix Groups

/-- `thm:K-closure`. Includes comparison/origin statements. -/
def ClosureTheorem : Prop := CategoryResult HGeometric

/-- The example Q(m) attaining the bound. -/
def tate (m : ℕ) : HSys Unit := hTate.linePow m

structure TateResult (m : ℕ) : Prop where
  geometric : HGeometric (tate m)
  group : (tate m).group = ⊤
  exponent (t : ℂˣ) : gl1 (mu (tate m) t) = t ^ (-(m : ℤ))
  period : gl1 (tate m).P = tatePeriodUnit ^ m
  frame : Nonempty (Root.Frame (tate m).group)
  index (F : Root.Frame (tate m).group) :
    Nat.card (F.Bound (mu (tate m))) = m
  ring : A (tate m) = Algebra.adjoin qbar {tatePeriod ^ m, (tatePeriod ^ m)⁻¹}
  field : comparisonField (tate m) = IntermediateField.adjoin qbar {tatePeriod ^ m}
  ring_closure : B HGeometric (tate m) = Algebra.adjoin qbar {tatePeriod, tatePeriod⁻¹}
  field_closure : E HGeometric (tate m) = IntermediateField.adjoin qbar {tatePeriod}
  degree : (comparisonField (tate m)).relfinrank (E HGeometric (tate m)) = m
  cover : RealizesCover HGeometric (tate m) hTate
  map (g : hTate.group) : (cover.generated.proj g).val = g.val ^ m

/-- Tate example for every positive index. -/
def TateExample : Prop := ∀ m : ℕ, 0 < m → TateResult m

end OAI.NumberTheory.Transcendence.MumfordTate.K.Closure
