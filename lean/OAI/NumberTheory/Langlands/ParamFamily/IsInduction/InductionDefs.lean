module

public import OAI.NumberTheory.Langlands.Param.IndFinite.IndFiniteDefs
public import OAI.NumberTheory.Langlands.ParamFamily.Euler
public import OAI.NumberTheory.Langlands.PlacesRestrict
public import OAI.NumberTheory.Langlands.LocalWeil.LocalMap

/-!
# Induction pattern for parameter families
-/

@[expose] public section

open NumberField
open scoped Classical

namespace OAI.NumberTheory.Langlands.ParamFamily

open Langlands

variable {F : Type} [Field F] [NumberField F] {W : FinPlace F → Type*}
  [∀ v, Group (W v)] [∀ v, TopologicalSpace (W v)]
  [∀ v, WeilDegree (W v)] [∀ v, UpperRam (W v)]
variable {E : Type} [Field E] [NumberField E] {W' : FinPlace E → Type*}
  [∀ v, Group (W' v)] [∀ v, TopologicalSpace (W' v)]
  [∀ v, WeilDegree (W' v)] [∀ v, UpperRam (W' v)]

/-- Pattern for global induction of Euler data. Local maps need not actually lie
over the given field extension. -/
structure IsInduction (P : ParamFamily F W) (f : F →+* E) (Q : ParamFamily E W') : Prop where
  finite (v : FinPlace F) :
    ∃ i : ∀ w : {w : FinPlace E // w.restrict f = v}, W' w.val →ₜ* W v,
      (∀ w, Param.IndFinite v.Comp w.val.Comp (i w)) ∧
      P.finite v = ∑ w, (Q.finite w.val).ind ((i w).prodMap (.id SU2))
  infinite (v : InfinitePlace F) :
    ∃ (b : ∀ w : {w : InfinitePlace E // w.comap f = v}, ClosureHom v.Comp w.val.Comp)
      (hb : ∀ w, Continuous (b w).base),
      P.infinite v = ∑ w, (Q.infinite w.val).ind (LocalWeil.map (b w) (hb w))

end OAI.NumberTheory.Langlands.ParamFamily
