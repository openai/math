module

public import OAI.NumberTheory.Langlands.LatticeModifications.TagsResidue
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Depths

/-!
# Bounded reduction in a scene
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} (C : Scene S F)

/-- Denominator bound on the reduction of each string endpoint. -/
def Bounded (x : C.Strings) (m : ℤ) : Prop := ∀ i, (x i).Bounded m

lemma exists_bounded (x : C.Strings) : ∃ m, C.Bounded x m := by
  choose b hb using fun i => (x i).exists_bounded
  obtain ⟨m, hm⟩ := (Set.finite_range b).bddAbove
  exact ⟨m, fun i => (hb i).weaken (hm (Set.mem_range_self _))⟩

variable {C} {x y : C.Strings} {a b : ℤ}

lemma Bounded.weaken (hx : C.Bounded x a) (h : a ≤ b) : C.Bounded x b :=
  fun i => (hx i).weaken h

lemma Near.bounded_iff {d} (h : C.Near d x y) (hd : d.Native) :
    C.Bounded x a ↔ C.Bounded y a :=
  forall_congr' fun i => (h i).bounded_iff (hd i)

lemma bounded_iff_of_mem_ball {s : ℝ} (h : y ∈ C.ball x s) (hs : 0 < s) :
    C.Bounded x a ↔ C.Bounded y a :=
  Near.bounded_iff h (.const hs)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
