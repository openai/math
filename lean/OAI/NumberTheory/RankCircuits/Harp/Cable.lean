/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.PatternSlice
public import OAI.NumberTheory.RankCircuits.Harp.Voucher

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Pattern

open EC Igneous Square NSA Growth IPred
open scoped Classical
variable {E : Env}

open Atlas

/-- Two high factors at independent exponents in intervals. -/
@[internal] def cable (a b : Line E) (d e : ℕˢ) :=
  overlay (powers a d) (powers b e)

theorem cable_apply (a b : Line E) (d e p) :
    cable a b d e p =
      a ^ hval (ifst p) * b ^ hval (isnd p) := by
  rw [cable,overlay_apply,powers_apply,powers_apply]

end OAI.NumberTheory.RankCircuits.Harp.Pattern
