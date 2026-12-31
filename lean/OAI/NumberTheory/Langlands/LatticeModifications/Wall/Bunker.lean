module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Transplant

/-!
# Directed supplies of farms

We also want supplies for peak arguments, not just those from a
fixed trait and precision; so we axiomatize the relation between
farms on refinement.

`Bunker` here contains the data only. For laws see `WallPolicy`. The
dimension is an effective dimension, not usually the Krull dimension
of a special fibre. Depth is the value assigned to the parameter on
this farm; pullbacks respect this normalization.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG
variable {R : Roster}


structure Bunker (S : Shape R) where
  I : Type 1
  O : I → Layer S
  M (i) : Farm (O i)
  depth : I → ℝ
  dim : ℕ
  moves (i j : I) : Set ((M i).Transplant (M j))

namespace Bunker

variable {S : Shape R} (B : Bunker S)

abbrev Fee (i) := VDivR (B.M i).param
abbrev Line (i) := EPicR (B.M i).special.gd

def Below (i j : B.I) := (B.moves i j).Nonempty

def Up (P : B.I → Prop) : Prop := ∀ ⦃i j⦄, B.Below i j → P i → P j

def trim (P : B.I → Prop) : Bunker S where
  I := {i // P i}
  O i := B.O i
  M i := B.M i
  depth i := B.depth i
  dim := B.dim
  moves i j := B.moves i j

def above (i : B.I) := B.trim (B.Below i)

/-- Laws for the underlying index category. -/
structure Filtered : Prop where
  id (i) : Farm.Transplant.id _ ∈ B.moves i i
  comp {i j k f g} : g ∈ B.moves j k → f ∈ B.moves i j → g.comp f ∈ B.moves i k
  uniq {i j f g} : f ∈ B.moves i j → g ∈ B.moves i j → f = g
  inhabited : Nonempty B.I
  upper (i j) : ∃ k, B.Below i k ∧ B.Below j k

variable {B} {i j k : B.I} {f : (B.M i).Transplant (B.M j)}

lemma below (h : f ∈ B.moves i j) : B.Below i j := ⟨f,h⟩


namespace Filtered

variable (h : B.Filtered)
include h

lemma refl (i) : B.Below i i := below (h.id i)
lemma trans : B.Below i j → B.Below j k → B.Below i k
  | ⟨_,a⟩, ⟨_,b⟩ => below (h.comp b a)

lemma upper_finset (s : Finset B.I) : ∃ k, ∀ i ∈ s, B.Below i k := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨h.inhabited.some,by simp⟩
  | insert i _ _ ih =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨k,hi,hjk⟩ := h.upper i j
    refine ⟨k,fun a ha => ?_⟩
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact hi
    · exact h.trans (hj a ha) hjk

lemma upper_many {ι : Type*} [Finite ι] (v : ι → B.I) : ∃ k, ∀ a, B.Below (v a) k := by
  obtain ⟨k,hk⟩ := h.upper_finset (Set.finite_range v).toFinset
  exact ⟨k,fun a => hk _ (by simp)⟩

lemma up (i) : B.Up (B.Below i) := fun _ _ a b => h.trans b a

lemma trim {P} (hp : B.Up P) (ex : ∃ i, P i) : (B.trim P).Filtered where
  id _ := h.id _
  comp hg hf := h.comp hg hf
  uniq hf hg := h.uniq hf hg
  inhabited := nonempty_subtype.mpr ex
  upper i j := by
    obtain ⟨k,hi,hj⟩ := h.upper i.val j.val
    exact ⟨⟨k,hp hi i.property⟩,hi,hj⟩

end Filtered
end Bunker
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
