module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Prism

/-! Charting the wheel-lattice interface by plates. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Filter
open scoped Topology

variable [Serre.Available.{0}] {I : Type} {g : PIT.Fog I} {d : Dial g}
variable {A : Type}

structure Cabin (A : Type) (d : Dial g) (Y : g.world) where
  prism : Prism A d
  icon : Mor prism.X Y

namespace Cabin

variable {Y : g.world} (a : Cabin A d Y)

/-- Baseline readings through the icon (to be matched with the high and low plates). -/
abbrev top := a.icon.push a.prism.m

abbrev tail := (d.τ d.W Y).push a.top

structure Stable (hi lo : Sb Y) : Prop where
  iso : a.icon.IsIso
  high : a.top = hi
  low : a.tail = lo

/-- Leaf, margin and penetration obligations at cell `m`, season `n`.

`H` is a delay here, not an object. Used with `H` nonnegative. -/
structure Horn (c : Clock) (j : ℚ) (m : A) (n : ℕ) (H : ℝ)
    (hi lo : Sb Y) : Prop where
  high : a.icon.pull hi ⊓ a.prism.m = a.prism.leaf c j m n 0
  low : a.icon.pull lo ⊓ a.prism.m = a.prism.leaf c j m n d.W
  upper : a.icon.pull hi ≤
    (d.τ H _).pull (a.prism.leaf c j m n H)
  lower : (d.τ H _).pull (a.prism.leaf c j m n (H + d.W)) ≤ a.icon.pull lo

end Cabin

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
