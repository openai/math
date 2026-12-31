module

public import OAI.NumberTheory.Langlands.Mark.Circuit

/-!
# Symmetric circuit action on nominal objects
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Mark

open ArithmeticIntersections.Packet

/-- Compatibility of circuit action with wire permutations:
conjugation naturality and equality on finite marker permutations. -/
class Compatible (X : Type*) [MulAction Sym X] [MulAction Circuit X] : Prop where
  conj (g : Sym) (c d : Circuit)
    (h : ∀ q : Config, g • c q = d (g • q)) (x : X) :
    g • c • x = d • g • x
  rename (s : Set Wire) (hs : s.Finite) (hm : ∀ w ∈ s, IsMarker w.tag)
    (g : Sym) (hg : ∀ w, w ∉ s → g • w = w)
    (c : Circuit) (h : ∀ q : Config, g • q = c q) (x : X) :
    g • x = c • x

/-- Strong support (also fixed by gates on the complement). -/
def Holds {X : Type*} [SMul Sym X] [SMul Circuit X] (s : Set Wire) (x : X) : Prop :=
  Supports s x ∧ ∀ c : Circuit, Moves sᶜ c → c • x = x

/-- Nominal objects in the strong sense. -/
def Nominal (X : Type*) [SMul Sym X] [SMul Circuit X] : Prop :=
  ∀ x : X, ∃ s : Set Wire, Local s ∧ Holds s x

end OAI.NumberTheory.Langlands.Mark
