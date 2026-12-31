module

public import OAI.NumberTheory.Langlands.PPDefs

@[expose] public section

universe u

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac.{u}}

namespace RawPP

/-- Predicate subsystem over a fixed context category. -/
structure Closed (S : RawPP C) where
  mem : ∀ {X}, S.pred X → Prop
  top {X} : mem (⊤ : S.pred X)
  bot {X} : mem (⊥ : S.pred X)
  sup {X} {p q : S.pred X} : mem p → mem q → mem (p ⊔ q)
  inf {X} {p q : S.pred X} : mem p → mem q → mem (p ⊓ q)
  map {X Y} (f : Mor X Y) {p} : mem p → mem (S.map f p)
  pre {X Y} (f : Mor X Y) {q} : mem q → mem (S.pre f q)

end RawPP

end OAI.NumberTheory.Langlands
