module

public import OAI.NumberTheory.Langlands.ActionA.Internal
public import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict

/-!
# Coefficient change properties

`TFun.External`: external realization of the extension category over the
base category.

`TFun.HC`: horizontal coefficient comparison property. Any compatible law
over the base on a diagram with action by the extension category determines
a compatible law over the extension category.
This is tailored to the actual use of the horizontal comparison assumption
in Paper 4.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.TFun

open Law ActionA

variable {A K : Ac.{0}} [Tensor A] [Abel A] [Measured A]
  [Tensor K] [Abel K] [Measured K]

/-- External realization of the extension over the base. -/
def External (j : TFun A K) : Prop :=
  Realizable (observe (AF.id K) j.toAF)

theorem external_iff (j : TFun A K) :
    j.External ↔ ((regular K).restrict j).IsRealizable := Iff.rfl

/-- Horizontal coefficient comparison property. -/
def HC (j : TFun A K) : Prop :=
  ∀ ⦃C : Ac.{0}⦄ ⦃S : ActionA C K⦄ ⦃L : TLaw C A⦄, Compatible (S.restrict j) L →
    Compatible S (internal S L.rk)

end OAI.NumberTheory.Langlands.TFun
