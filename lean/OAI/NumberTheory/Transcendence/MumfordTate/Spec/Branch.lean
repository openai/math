module

public import OAI.NumberTheory.Transcendence.Curves.Basic

@[expose] public section

open Filter Topology OAI.NumberTheory.Transcendence.Curves

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

/-- A local property of an assignment of values on the universal cover. -/
def Branchwise {E : Type*} [TopologicalSpace E] {U : Set E} {a : U} {Z : Type*}
    (f : (x : U) → πpath a x → Z) (P : (E → Z) → E → Prop) : Prop :=
  ∀ (x : U) (γ : πpath a x), ∃ (F : E → Z) (V : Set U), V ∈ 𝓝 x ∧ P F x.val ∧
    ∀ (y : U) (q : Path x y), Set.range q ⊆ V → f y (γ.trans (.mk q)) = F y.val

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
