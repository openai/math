module
public import Mathlib.Topology.Instances.Real.Lemmas

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Menu
public import Mathlib.Topology.Order.LeftRightNhds
/-!
# Two independent parameters of the mixed-tie bake

After fixing the tensions, freely choose depth and inverse price w.
`milk` scales as a fixed multiple of 1/w; thus the ceiling/chunk
in the hot region also has such a bound, independently of depth.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point
open Wall Insertion Filter Topology

variable {X B I : Type*} [Fintype B] [LinearOrder I] [OrderTop I] [Fintype I]
  {w : Bean X B I} {J : Type*} [LinearOrder J] [Fintype J]

structure Oven (I : Type*) where
  t : I → ℝ
  Z : ℝ
  hot : ℝ

namespace Oven

def tension (o : Oven I) (i) := o.t i + 1

structure Sets (o : Oven I) (f : Flare I) : Prop where
  t : f.t = o.t

structure Bakes (o : Oven I) {f : Flare I} {n} (m : Menu f J n) : Prop extends o.Sets f where
  milk : m.milk = o.Z / f.w
  hot : m.κ = o.hot
  cold : m.K = o.hot * f.D

/-- Given precision P. Static tensions. -/
structure Loaded (o : Oven I) (w : Bean X B I) (P : ℝ)
    (J : Type*) [LinearOrder J] [Fintype J] : Prop where
  rich : 2 ≤ o.Z
  hot : 0 < o.hot
  holds (i) : o.tension i ∈ Set.Icc 1 o.Z
  trials {f : Flare I} (set : o.Sets f) :
    ∀ᶠ u in 𝓝[>] 0, ∀ d ∈ Set.Icc (1:ℝ) f.D, w.Trial (f.cut d) (d/4) P u
  menu {v D : ℝ} (pos : 0 < v) (le : v ≤ 1) (far : 2 ≤ D)
      (cash : Till.Cash v) (day : Till.Cash D) :
    ∃ (f : Flare I) (m : Menu f J w.F.r), o.Bakes m ∧ f.w = v ∧ f.D = D

end Oven

end OAI.NumberTheory.Langlands.LatticeModifications.Point