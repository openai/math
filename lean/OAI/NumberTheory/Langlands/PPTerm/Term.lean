module

public import OAI.NumberTheory.Langlands.PPDefs

@[expose] public section

universe u v

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac.{u}}

/-- Finite positive primitive expressions. Variables are sorted, with arbitrary
variable sets at each wire. -/
inductive PPTerm (V : C → Type v) : C → Type (max u v)
  | var {X} (x : V X) : PPTerm V X
  | top {X} : PPTerm V X
  | bot {X} : PPTerm V X
  | sup {X} (s t : PPTerm V X) : PPTerm V X
  | inf {X} (s t : PPTerm V X) : PPTerm V X
  | map {X Y} (f : Mor X Y) (t : PPTerm V X) : PPTerm V Y
  | pre {X Y} (f : Mor X Y) (t : PPTerm V Y) : PPTerm V X

namespace PPTerm

variable {V : C → Type v} {X : C} {S : RawPP C}

/-- Evaluate with a variable assignment. -/
@[simp]
def eval (e : ∀ {X}, V X → S.pred X) {X : C} : PPTerm V X → S.pred X
  | var x => e x
  | top => ⊤
  | bot => ⊥
  | sup s t => eval e s ⊔ eval e t
  | inf s t => eval e s ⊓ eval e t
  | map f t => S.map f (eval e t)
  | pre f t => S.pre f (eval e t)

end PPTerm

end OAI.NumberTheory.Langlands
