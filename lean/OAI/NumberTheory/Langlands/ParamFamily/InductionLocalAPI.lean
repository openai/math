module

public import OAI.NumberTheory.Langlands.ParamFamily.IsInduction.InductionDefs

/-!
# Induction formulas place by place
-/

public section

open scoped Classical

namespace OAI.NumberTheory.Langlands.ParamFamily

open Langlands

class InductionLocalAPI : Prop where
  euler_poly
      {F : Type} [Field F] [NumberField F] {W : FinPlace F → Type}
      [∀ v, Group (W v)] [∀ v, TopologicalSpace (W v)]
      [∀ v, WeilDegree (W v)] [∀ v, UpperRam (W v)]
      {E : Type} [Field E] [NumberField E] {W' : FinPlace E → Type}
      [∀ v, Group (W' v)] [∀ v, TopologicalSpace (W' v)]
      [∀ v, WeilDegree (W' v)] [∀ v, UpperRam (W' v)]
      {P : ParamFamily F W} {f : F →+* E} {Q : ParamFamily E W'} (hi : P.IsInduction f Q)
      (hq : ∀ v, WeilDegree.q (W v) = v.q)
      (hq' : ∀ v, WeilDegree.q (W' v) = v.q)
      (v : FinPlace F) :
    (P.finite v).euler = ∏ w ∈ v.over f,
      (Q.finite w).euler.comp (Polynomial.X ^ resDegree v.Comp w.Comp)

  artin
      {F : Type} [Field F] [NumberField F] {W : FinPlace F → Type}
      [∀ v, Group (W v)] [∀ v, TopologicalSpace (W v)]
      [∀ v, WeilDegree (W v)] [∀ v, UpperRam (W v)]
      {E : Type} [Field E] [NumberField E] {W' : FinPlace E → Type}
      [∀ v, Group (W' v)] [∀ v, TopologicalSpace (W' v)]
      [∀ v, WeilDegree (W' v)] [∀ v, UpperRam (W' v)]
      {P : ParamFamily F W} {f : F →+* E} {Q : ParamFamily E W'} (hi : P.IsInduction f Q)
      (hP : P.CompatibleDim) (hQ : Q.CompatibleDim)
      (hdim : P.dim = f.degree * Q.dim)
      (v : FinPlace F) :
    (P.finite v).artin =
      (∑ w ∈ v.over f, (resDegree v.Comp w.Comp : ℝ) * diffExp v.Comp w.Comp) * Q.dim +
      ∑ w ∈ v.over f, resDegree v.Comp w.Comp * (Q.finite w).artin

alias IsInduction.euler_poly := InductionLocalAPI.euler_poly
alias IsInduction.artin := InductionLocalAPI.artin

end OAI.NumberTheory.Langlands.ParamFamily
