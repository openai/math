module

public import OAI.NumberTheory.Langlands.Params
public import OAI.NumberTheory.Langlands.ParamFamily.Basic

/-! Additivity of local parameters. -/

public section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

namespace Isobar

variable {F : Type} [Field F] [NumberField F]

@[simp] lemma params_zero : params (0 : Isobar F) = 0 := by
  ext <;> simp [params]

@[simp] lemma params_add (I J : Isobar F) : (I + J).params = I.params + J.params := by
  ext <;> simp [params]

lemma params_singleton (p : TotalCusp F) : params {p} = p.cusp.params := params_of p.cusp

@[simp] lemma params_cons (p : TotalCusp F) (I : Isobar F) :
    params (p ::ₘ I) = p.cusp.params + I.params := by
  rw [← Multiset.singleton_add, params_add, params_singleton]

end Isobar
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
