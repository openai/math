module

public import OAI.NumberTheory.ShaFiniteness.Terminal.Stage
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# Winning condition on switching tests

This is the objective in the crossing argument. Positive value
for `Carries` means a witness has strictly more signal credit than test costs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Terminal
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory
open Set hiding pair_comm
open scoped unitInterval
universe u

variable [FlagTheory.{u}]
variable {n k : ℕ} {L M : Type u} [RankLat L] [RankLat M] {m : Meter (F L)}
variable {moves : Moves n k} {d : ℝ} {S H : F L}

open Filter Topology

/-- A family of projections, asymptotically distance-preserving
(up to the length factor d) as we vary the auxiliary prime. -/
structure Family (m : Meter (F L)) (moves : Moves n k) where
  d : ℝ
  pos : 0 < d
  M : Type u
  [rankLat : RankLat M]
  proj : Nat.Primes → Projection m moves M d
  limit (x y) :
    Tendsto (fun q => dist ((proj q).showFlag x) ((proj q).showFlag y) ^ 2)
      cofinite (𝓝 (d * dist x y ^ 2))

attribute [instance] Family.rankLat

namespace Projection

/-- Find a witness within distance √d of the projected H, worth at least v*d. -/
def Won (p : Projection m moves M d) (S H : F L) (v : ℝ) : Prop :=
  p.Carries S (p.showFlag H) (√d) (v * d)

end Projection

/-- Simultaneous winning in each projection (for sufficiently large primes),
for good leaves in an arbitrary finite set. -/
def Winnable {α : Type*} (m : Meter (F L)) (moves : Moves n k) (S : F L)
    (leaf : α → F L) (good : α → Prop) (v : ℝ) : Prop :=
  ∀ req : Finset α, ∃ f : Family m moves, ∀ a ∈ req, good a →
    ∀ᶠ q in cofinite, (f.proj q).Won S (leaf a) v

end Terminal
end OAI.NumberTheory.ShaFiniteness
