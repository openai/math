module

public import OAI.NumberTheory.Langlands.Rack.Defs

/-!
# Marking families

The `Mark` predicate extends joint generators by families that remain
joint with *every* extension on the given LMS. Equivalently they are
present in every maximal joint extension. Thus marking can be applied
iteratively, and all marked families are themselves joint.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Rack

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} {A : Row C}

def Mark (J : JensenTest Ω) (S : LMS C) (g : Gens S Ω) (x : Ω → S A) : Prop :=
  ∀ ⦃g'⦄, g ≤ g' → Maximal (Joint J S) g' → x ∈ g' A

variable {J : JensenTest Ω} {S : LMS C} {g g' : Gens S Ω}

lemma Mark.of_mem {x} (hx : x ∈ g A) : Mark J S g x := fun _ h _ ↦ h _ hx

lemma Mark.mono {x : Ω → S A} (hx : Mark J S g x) (h : g ≤ g') : Mark J S g' x :=
  fun _ h' ↦ hx (h.trans h')

end OAI.NumberTheory.Langlands.Rack
