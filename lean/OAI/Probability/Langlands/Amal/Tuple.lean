module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-!
# Operator tuples
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

/-- An object with distinguished endomorphisms. -/
structure Tuple (Λ : Type) (C : Ac.{0}) where
  obj : C
  op : Λ → Mor obj obj

namespace Tuple

variable {Λ : Type} {C D : Ac.{0}}

def map (x : Tuple Λ C) (F : AF C D) : Tuple Λ D :=
  ⟨F x.obj, fun l => F.map (x.op l)⟩

def right [Tensor C] (x : Tuple Λ C) (S : C) : Tuple Λ C :=
  x.map (tRight S)

def word (x : Tuple Λ C) : List Λ → Mor x.obj x.obj
 | [] => aid _
 | l :: w => x.op l ≫ₐ word x w

/-- A tuple morphism lies over the given arrow. -/
def Inter (x y : Tuple Λ C) (f : Mor x.obj y.obj) : Prop :=
  ∀ l, x.op l ≫ₐ f = f ≫ₐ y.op l

def Same (x y : Tuple Λ C) : Prop :=
  ∃ i : IsoA x.obj y.obj, x.Inter y i.hom

end Tuple

end OAI.Probability.Langlands.Amal
