module

public import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Post

/-!
# Subunion geometry

These are symbolic hypotheses describing a family of exceptional
fees indexed additively by a color set J. We require no strict
additivity (support dominance suffices), except we need additivity
of the fee **symbol** modulo top.

When not using all colors, simply index the fees via
`s ↦ fee (s ∩ eligible)` (and similarly for residual support).
The payable colors are separately specified.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Subunion
open Collapse

structure Board {α : Type} (a : Regalia α)
    (P : Desk) (J : Type) where
  h : α → P.ι → ℝ
  g : Set J → P.E
  f : Set J → P.E

namespace Board
variable {α : Type} {a : Regalia α}
  {P : Desk} {J : Type} (b : Board a P J)

def post (s : Set J) : Post a P := ⟨b.h,b.g s,b.f s⟩

structure Split (s t : Set J) : Prop where
  apart : P.apart (b.f s) (b.f t)
  join : Dom (b.f (s ∪ t)) (b.f s + b.f t)
  left : Dom (b.f s) (b.f (s ∪ t))
  rest : Dom (b.g s) (b.g (s ∪ t) + b.f t)
  down : Dom (b.g (s ∪ t)) (b.g s)
  meet : Dom (b.f t) (b.g s)
  fee : P.ZeroOn [P.top] ((b.post (s ∪ t)).fee - ((b.post s).fee + (b.post t).fee))

structure Valid : Prop where
  covers (s) : (b.post s).Covers
  split {s t} : Disjoint s t → b.Split s t

end Board
end OAI.NumberTheory.Langlands.LatticeModifications.Subunion
