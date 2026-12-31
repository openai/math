module

public import OAI.NumberTheory.Langlands.PPDefs
public import Mathlib.Basic.Real.Basic

@[expose] public section

universe u

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac.{u}}

namespace RawPP

/-- A signed additive length on predicates. The axiom is additivity for kernel/image
on any input predicate and wire morphism. Using biproducts one also gets additivity on
intervals and relational operations, and a modular valuation on each lattice. -/
structure Length (S : RawPP C) (G : Type := ℝ) [AddCommGroup G] where
  val : ∀ {X}, S.pred X → G
  bot {X} : val (⊥ : S.pred X) = 0
  add {X Y} (f : Mor X Y) (p : S.pred X) :
    val p = val (p ⊓ S.pre f ⊥) + val (S.map f p)

namespace Length

variable {S : RawPP C} {G : Type} [AddCommGroup G]

instance : CoeFun (S.Length G) (fun _ => {X : C} → S.pred X → G) :=
  ⟨fun L => @L.val⟩

attribute [simp] bot

/-- Monotone length. -/
def Mono [LE G] (L : S.Length G) : Prop :=
  ∀ ⦃X⦄ ⦃p q : S.pred X⦄, p ≤ q → L p ≤ L q

/-- Strictly increasing length. Positivity on individual non-bottom predicates is
not necessarily enough; every strict interval needs positive length. -/
def Strict [LT G] (L : S.Length G) : Prop :=
  ∀ ⦃X⦄ ⦃p q : S.pred X⦄, p < q → L p < L q

/-- Directed gap. -/
def gap (L : S.Length G) {X} (p q : S.pred X) : G := L p - L (p ⊓ q)

def dist (L : S.Length G) {X} (p q : S.pred X) : G := L (p ⊔ q) - L (p ⊓ q)

end Length
end RawPP

/-- A system equipped with a chosen strictly increasing length.

This wrapper marks a preferred rank for typeclass APIs. When using the default ranking
on predicates, avoid mixing different lengths on definitionally equal types, and
keep the system bundled (construct systems via definitions rather than abbrevs).
-/
structure RankPP (C : Ac.{u}) (G : Type := ℝ) [AddCommGroup G] [PartialOrder G] extends PP C where
  len : toRawPP.Length G
  strict : len.Strict

instance {G : Type} [AddCommGroup G] [PartialOrder G] : CoeOut (RankPP C G) (PP C) := ⟨RankPP.toPP⟩

end OAI.NumberTheory.Langlands
