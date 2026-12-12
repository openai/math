module

public import OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Maps

/-!
# Gluing families of related states

Suppose a family has a common lower bound and maps to and from finitely many related families.
If the sum of the composites on labels is the identity, the original family is related as
well. The proof builds lower approximations indexed by partial sums.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open DiskDiagram Growth

variable {ι J : Type} {R : DiagramScale ι J} {P : Type} {slot : P → J} [StateSpace.Facts]

/-- The pieces map both ways to the target, and the composite sum
through the pieces is identity on labels. Then if all the pieces
are PP-related and the target is bounded below by some anchor,
it is also PP-related. -/
lemma reassemble {D : Type} [Fintype D]
    (g : PP R P slot) (X : Wire R) (x : X.States slot)
    (l : ℝ) (lower : ∀ p, LimitState.anchor _ _ l ≤ x p)
    (Y : D → Wire R) (y : ∀ d, (Y d).States slot)
    (related : ∀ d, g.Related (Y d) (y d))
    (toPiece : ∀ d k, X k →+ Y d k)
    (toPiece_map : ∀ d p, LimitState.Map (fun i t => toPiece d (R.k i) t) (x p) (y d p))
    (fromPiece : ∀ d k, Y d k →+ X k)
    (fromPiece_map : ∀ d p, LimitState.Map (fun i t => fromPiece d (R.k i) t) (y d p) (x p))
    (split : ∀ k t, ∑ d, fromPiece d k (toPiece d k t) = t) :
    g.Related X x := by
  classical
  -- For each set of pieces make a PP approximation from below that
  -- also maps to the target along the corresponding partial sum.
  have approx (s : Finset D) :
      ∃ a : X.States slot, g.Related X a ∧ ∀ p, a p ≤ x p ∧ LimitState.Map
        (fun i t => ∑ d ∈ s, fromPiece d (R.k i) (toPiece d (R.k i) t))
        (a p) (x p) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, g.anchor X l, fun p => ⟨lower p, by simp⟩⟩
    | @insert d s h ih =>
      obtain ⟨a, ha, ha'⟩ := ih
      refine ⟨_, g.sup (g.back (related d) X (toPiece d) l) ha, fun p =>
        ⟨sup_le ((toPiece_map d p).back_le (lower p)) (ha' p).1, ?_⟩⟩
      simp only [Finset.sum_insert h]
      have h1 := (fromPiece_map d p).comp (LimitState.map_back (toPiece_map d p).quasi l _)
      exact (h1.mono_left le_sup_left).add ((ha' p).2.mono_left le_sup_right)
  obtain ⟨a, ha, ha'⟩ := approx Finset.univ
  have he : a = x := funext fun p => le_antisymm (ha' p).1 <|
    LimitState.le_of_map_id <| (ha' p).2.congr fun i t => split _ _
  exact he ▸ ha

end OAI.NumberTheory.Transcendence.Schanuel.Specialization
