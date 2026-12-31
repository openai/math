module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.OrderSale

/-!
# Two-way order tag
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

@[expose] public section

open FundamentalCurve Sites
variable {k : Type} [CommRing k] {D : Display k} {P : Type} [AddCommGroup P] [Lattice P]

/-- The chart element is a unit after deletion, and bounded below and above. -/
def Stamp (L : Orders D P) (X : D.Test) (s : L.S) (a : X.base.unop) (p q : P) : Prop :=
  ∃ v : (L.O s X)ˣ, ↑v = L.inc s X a ∧ L.Bound s p X v ∧ L.Bound s (-q) X ↑(v⁻¹)

namespace Stamp
variable {L : Orders D P} {X : D.Test} {s : L.S} {a : X.base.unop} {p q : P}

section
variable {R : Type} [Ring R] [Algebra k R] {f : X.base.unop →ₐ[k] R}

lemma sell (h : Stamp L X s a p q) : OrderSale L X s f (f a) p := by
  obtain ⟨v,e,hv,-⟩ := h
  exact ⟨_,⟨a,1,by simp,by simp,by rw [e];simp⟩,p,le_rfl,hv⟩

lemma inverse (h : Stamp L X s a p q) {x : R} (hx : x * f a = 1) :
    OrderSale L X s f x (-q) := by
  obtain ⟨v,e,-,hv⟩ := h
  refine ⟨_,⟨1,a,⟨v,e⟩,by rwa [map_one],?_⟩,_,le_rfl,hv⟩
  rw [map_one]
  change _ * L.inc s X a = _
  rw [← e]
  simp

end
end Stamp
end
end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
