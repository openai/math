module

public import OAI.NumberTheory.Langlands.ParamFamily.IsInduction.InductionDefs
public import OAI.NumberTheory.Langlands.EulerData.IsInduction.InductionDefs

/-!
# Interface: global Euler data induction criterion
-/

public section

namespace OAI.NumberTheory.Langlands.ParamFamily

class InductionTheory : Prop where
  isInduction_euler
      {F : Type} [Field F] [NumberField F] {W : FinPlace F → Type}
      [∀ v, Group (W v)] [∀ v, TopologicalSpace (W v)]
      [∀ v, WeilDegree (W v)] [∀ v, UpperRam (W v)]
      {E : Type} [Field E] [NumberField E] {W' : FinPlace E → Type}
      [∀ v, Group (W' v)] [∀ v, TopologicalSpace (W' v)]
      [∀ v, WeilDegree (W' v)] [∀ v, UpperRam (W' v)]
      {P : ParamFamily F W} {f : F →+* E} {Q : ParamFamily E W'} (hi : P.IsInduction f Q)
      (hP : P.CompatibleDim) (hQ : Q.CompatibleDim)
      (hu : P.AlmostUnramified) (hu' : Q.AlmostUnramified)
      (hq : ∀ v, WeilDegree.q (W v) = v.q)
      (hq' : ∀ v, WeilDegree.q (W' v) = v.q) :
    P.euler.IsInduction f Q.euler

export InductionTheory (isInduction_euler)

end OAI.NumberTheory.Langlands.ParamFamily
