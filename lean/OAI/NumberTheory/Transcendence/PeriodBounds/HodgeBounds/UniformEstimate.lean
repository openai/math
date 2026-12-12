module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.StageNodes
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.ArcCost
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CoordinateHeights

/-!
# Uniform ticket format for the hodgeEstimate

*Arithmetic estimates* H and §11.
Includes the budget convention:
height + logarithmic scale, as in MetricVelocity,
plus arc cost in case H.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Filter OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Asymptotics

variable [Digit] {V : Chapel} {I ι : Type} {u : Ultrafilter ι}

structure ControlledRate (k : LogScale u) (a : ι → Hour V I) (B : ι → ℝ) : Prop extends MetricVelocity k a B where
  low : ∀ᶠ n in u, 1 ≤ B n
  arcs : (fun n => CompositeHeights.arcCost (a n).u) =O[↑u] B

abbrev FixedList := Finset (Option Nat.Primes)

/-- If b is fixed can insist on estimates at fixed rational places
(the case of straight arcs used in §11 and *p-adic Schanuel*). -/
def JointRate (k : LogScale u) (a : ι → Hour V I) (B : ι → ℝ) (fixed : FixedList) : Prop :=
  ControlledRate k a B ∧ (fixed.Nonempty →
    ∃ b, ∀ᶠ n in u, (a n).b = b ∧ ∀ j, (a n).u j = Polynomial.X)

/-- A scale-indexed recipe. -/
abbrev OrderedInputs (V : Chapel) (I : Type) :=
  Tent V → Hour V I → ℝ → ℕ → ℕ → ℝ → FixedList → Prop

/-- Uniformity directive once tent selected.
D format bound; N overhead constant (can choose any sufficiently large). -/
def UniformRun (k : LogScale u) (a : ι → Hour V I) (t : Tent V) (R : OrderedInputs V I) : Prop :=
  ∀ D B fixed, JointRate k a B fixed → ∀ᶠ N in atTop,
    ∀ᶠ n in u, R t (a n) (k.height n) D N (B n) fixed

def Hour.Interested (a : Hour V I) (g : RouteSelection V) : Prop :=
  ∃ (i : I) (p : a.Choice i), a.TunedIn p g

/-- A tent after paths have been chosen (and after truncation constant C),
before scale or budget. -/
def Venue (k : LogScale u) (a : ι → Hour V I)
    (m : Stage V) (normalize : Bool) (R : OrderedInputs V I) : Prop :=
  ∀ᶠ rw in nhdsWithin 0 (Set.Ioi 0),
    ∀ g : RouteSelection V, g.Fits m → (∀ᶠ n in u, (a n).Anchored m g.O ∧ (a n).Interested g) →
      ∀ᶠ C in atTop, ∀ᶠ rs in nhdsWithin 0 (Set.Ioi 0),
        ∀ t : Tent V, t.m = m → t.rw = rw → t.rs = rs → t.normalize = normalize →
          t.g = g → t.C = C → UniformRun k a t R

structure ControlledChoices (a : ι → Hour V I) (u : Ultrafilter ι)
    (m : Stage V) (normalize : Bool) : Prop where
  h : normalize = false → HodgeSpread ↑u a
  k : normalize = true → HeightSpread ↑u a
  stage : ∀ᶠ n in u, (a n).AdmissibleStage m

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
