module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Action

/-!
# Mixer backing
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

class RotorFacts : Prop where
  mix_rotate {R : Type} [RCLike R] {κ : Type} [Fintype κ] [DecidableEq κ]
      (ι : Type) [Fintype ι] [DecidableEq ι] {g : Matrix κ κ R} (h : star g * g = 1) :
    star (mixMatrix ι g) * mixMatrix ι g = 1
  mix_det {R : Type} [RCLike R] {κ : Type} [Fintype κ] [DecidableEq κ]
      (ι : Type) [Fintype ι] [DecidableEq ι] {g : Matrix κ κ R} (h : g.det ≠ 0) :
    (mixMatrix ι g).det ≠ 0
  realify_rotate {κ : Type} [Fintype κ] [DecidableEq κ]
      {g : Matrix κ κ ℂ} (h : star g * g = 1) :
    star (realify g) * realify g = 1

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
