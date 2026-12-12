module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.DirectedIsometries

/-!
# Geodesic polygons

*Arithmetic estimates* §C6 mentions approximating circle data by piecewise geodesic
data in stages of a directed union, also lifting vertices when
the target is a metric ultralimit. Here are precise formulations
for both. No disk structure needed for these steps.

Use a regular mesh in angle; piecewise geodesic means a
constant-speed geodesic (possibly constant) on each piece.
Cf. `ThetaGates.Polygon` (integer-indexed parametrization).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Supply
open OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped unitInterval

def tile {n : ℕ} (j : Fin n) (t : I) : Circle :=
  Circle.exp (2 * Real.pi * (((j.val : ℝ) + t) / n))

def polygon {X : Type*} [MetricSpace X] [Space X]
    (n : ℕ) (g : C(Circle, X)) : Prop :=
  0 < n ∧ ∀ j : Fin n, ∀ t : I,
    g (tile j t) = chord (g (tile j 0)) (g (tile j 1)) t

def tile.joints (n : ℕ) : Set Circle :=
  {z | ∃ j : Fin n, z = tile j 0 ∨ z = tile j 1}

universe i u v

structure Polygons : Prop where
  cover {n : ℕ} (hn : 0 < n) (z : Circle) :
    ∃ j : Fin n, ∃ t, tile j t = z
  localApprox {X : Type u} [MetricSpace X] [Space X]
    (f : C(Circle,X)) {ε : ℝ} (e : 0 < ε) :
    ∃ n g, polygon n g ∧ ∀ z : Circle, dist (f z) (g z) < ε
  stage
    {ι : Type i} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {X : ι → Type u} [∀ j, MetricSpace (X j)] [∀ j, Space (X j)]
    {Y : Type v} [MetricSpace Y] [Space Y]
    {F : Flight X} (P : F.Port Y)
    (f : C(Circle,Y)) {ε : ℝ} (e : 0 < ε) :
    ∃ n j g, polygon n g ∧ ∀ z : Circle, dist (f z) (P j (g z)) < ε
  lift
    {ι : Type i} {X : ι → Type u} [∀ j, MetricSpace (X j)] [∀ j, Space (X j)]
    (U : Ultrafilter ι) (o : ∀ j, X j)
    {n : ℕ} {f : C(Circle, UL U o)} (h : polygon n f) :
    ∃ g : ∀ j, C(Circle, X j), (∀ j, polygon n (g j)) ∧ UL.LimC (fun j => g j) f
  lace
    {ι : Type i} {X : ι → Type u} [∀ j, MetricSpace (X j)] [∀ j, Space (X j)]
    (U : Ultrafilter ι) (o : ∀ j, X j)
    {n : ℕ} {f : C(Circle, UL U o)} (h : polygon n f)
    (p : tile.joints n → ∀ j, X j) (hp : ∀ z, UL.Lim (p z) (f z)) :
    ∃ g : ∀ j, C(Circle, X j), (∀ j, polygon n (g j)) ∧
      (∀ j, ∀ z : tile.joints n, g j z = p z j) ∧ UL.LimC (fun j => g j) f

end OAI.NumberTheory.Transcendence.PeriodBounds.Supply
