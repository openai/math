module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.FunBase
public import OAI.NumberTheory.Langlands.FinPlace.RelativeOf
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs

/-! P6 fun:tensor-power (also at zeroth power, i.e. dimensions). -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

open Extensions

open LocalMaps

def TensorPower : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    (f : F →+* E) (B : Isobar E) (v : FinPlace F),
    v.UnramOf f → (∀ w : FinFiber f v, B.Unramified w.val) →
    (B.ti f).Unramified v ∧
    ∀ a : ℕ, ((B.ti f).satake v).powerSum a =
      ∏ w : FinFiber f v,
        let d := (w.val.inertiaDegOf f).gcd a
        (B.satake w.val).powerSum (a / d) ^ d

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun
