module

public import OAI.NumberTheory.Langlands.Ac

/-!
# Splitting in an additive category

* `f.Idem`: idempotent (`X ⟶ X`).
* `f.Regular`: von Neumann regular; admits a generalized inverse.
* `f.SplitMono`, `f.SplitEpi`: admits a retraction or section respectively.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands
namespace Mor

open scoped Ac

variable {C : Ac} {X Y : C}

/-- Idempotent. -/
def Idem (e : Mor X X) : Prop := e ≫ₐ e = e

/-- A regular morphism, i.e. one admitting a generalized inverse. -/
def Regular (f : Mor X Y) : Prop := ∃ g, f ≫ₐ g ≫ₐ f = f

/-- Existence of a retraction. -/
def SplitMono (f : Mor X Y) : Prop := ∃ g, f ≫ₐ g = aid X

/-- Existence of a section. -/
def SplitEpi (f : Mor X Y) : Prop := ∃ g, g ≫ₐ f = aid Y

end Mor
end OAI.NumberTheory.Langlands

