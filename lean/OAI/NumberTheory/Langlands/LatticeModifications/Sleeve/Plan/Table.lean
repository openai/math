module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Preview
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Tag
import OAI.NumberTheory.Langlands.LatticeModifications.Ops

/-!
# Tags and shares at a preview row
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Tag Cuisine
variable {I : Type} {M : Machine I} [Serre.Available.{0}]
    {s : PIT.Station I} {v : Viewer M} {Z : Type} [GeneralizedBooleanAlgebra Z]

namespace Plan

variable (p : Plan s v Z) (i : ℕ) (z : Z)

@[instance_reducible]
def tag (x : Qty) (A : Batch M.N) : Tag (bowl s.U v.lamp).C Z :=
  ⟨meal s.U v.lamp A, (p.total i z x A).obj, (p.total i z x A).β⟩

def move (x y : Qty) {A B} (f : Tape M A B) : Move (p.tag i z x A) (p.tag i z y B) :=
  ⟨mealMap s.U v.lamp f,p.actMap i z x y f⟩

def cut (a : Bool) (x : Qty) (u : ℚ) (A : Batch M.N) : Share (p.tag i z x A) :=
  ⟨p.epic a x u A,p.spot i z a x u A⟩

variable [LengthComplete (bowl s.U v.lamp).C]

lemma paid {x y : Qty} {A B} {μ ν} {f : Tape M A B}
    (α : Assembly z ((p.recipe i).k x A) μ (p.total i z x A).β)
    (β : Assembly z ((p.recipe i).k y B) ν (p.total i z y B).β)
    (sends : ∀ a, (mealMap s.U v.lamp f).push ((p.recipe i).k x A a) ≤ (p.recipe i).k y B a) :
    (p.move i z x y f).Paid :=
  α.comm β sends

lemma spans (a x u A) : (p.cut i z a x u A).Spans := by
  let S := p.cut i z a x u A
  let t := Set.range fun b => ((p.tag i z x A).β b).push S.v
  have q : IsLUB t S.x :=
    Classical.epsilon_spec (p := IsLUB t) ⟨_,isLUB_sSup t⟩
  refine ⟨fun b => q.1 ⟨b,rfl⟩, fun h => q.2 ?_⟩
  rintro _ ⟨b,rfl⟩
  exact h b
