module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsBadge

/-!
# Cues: shared requests for packing

Vocabulary to make requests within a fixed epoch. `budget`: upper
bound for limiting total normalized patch area (before dividing
by factorial of the simplex dimension). Players are badge words
along with a fee and an aperture. `plays`: requests detection at
that aperture; `hits`: in addition requests the sharp fee income
through the aperture. This file is only syntax. Intended semantics:
every *finite list* of requests from one ready Cue can be served by
a single packing Era.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

structure Cue (M : Type*) where
  budget : ℝ
  plays : Badges → (M → ℝ) → ℝ → Prop
  hits : Badges → (M → ℝ) → ℝ → Prop

namespace Cue

variable {M : Type*} (q : Cue M)

/-- Basic shape conditions for nonnegative fees. -/
structure Sound (ok : Badges → Prop) : Prop where
  budget_nonneg : 0 ≤ q.budget
  hit {A f a} : q.hits A f a → q.plays A f a
  ok_of {A f a} : q.plays A f a → ok A
  nonneg {A f a} : q.plays A f a → 0 ≤ f
  bounded {A f a} : q.plays A f a → BddAbove (Set.range f)
  pos {A f a} : q.plays A f a → 0 < a

end Cue
end OAI.NumberTheory.Langlands.LatticeModifications
