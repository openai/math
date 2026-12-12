module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CoordinateHeights
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArchChart
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.DiagramLists
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.MarkerFunctions

/-!
# Vistas

Matching arithmetic prescriptions uniformly over all geometric
specializations. For *Arithmetic estimates* §§10,11,14.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter

variable [Digit] {V : Chapel} {I ι : Type} {u : Ultrafilter ι}

abbrev ArchCharts (V : Chapel) := ∀ j, ArchChart (V.f j).brass

/-- K1 hypotheses concerning geometry and height.
I indexes packets, finite (repeat entries if using fewer than the bound).
-/
structure KEnv (k : LogScale u) (a : ι → Hour V I) (E : ArchCharts V)
    (N : ℕ) (α : ℝ) : Prop where
  big (i) : 2 ≤ k.height i
  spread : HeightSpread ↑u a
  plays (j) : (E j).Plays N
  size : 1 ≤ N
  alpha : α ∈ Set.Ioo 0 1
  pulse : CoordinateGrowth k a α

abbrev Collection (a : ι → Hour V I) :=
  Shelf V.RankI (fun i => (a i).SectorChart)

/-- Packet sequences and seed states in a stabilization. -/
structure EvaluationWindow (a : ι → Hour V I) where
  packet : ι → I
  pick (i) : (a i).Choice (packet i)
  arch : ι → Arena
  motifs (i) : Motifs V (arch i)

namespace EvaluationWindow

variable {a : ι → Hour V I}

/-- `s` physical, `θ` in radians (log cover). -/
def sings (v : EvaluationWindow a) (t : Therm) (k : ι → ℝ) (C : ℝ) (i : ι) :=
  (a i).notesOn t (v.motifs i) (v.pick i) (C * k i)

/-- The prefix comparison for the pair of vistas. -/
def Match (k : LogScale u) (t : Therm) (s : Collection a) (h : ι → ℕ) (v w : EvaluationWindow a) :=
  s.Agrees ↑u t.width k.height h (v.sings t k.height s.fmt.C) (w.sings t k.height s.fmt.C)

/-- The prefix comparison setwise. -/
def Aligned (k : LogScale u) (t : Therm) (s : Collection a) (h : ι → ℕ)
    (seen : EvaluationWindow a → Prop) : Prop :=
  ∀ ⦃v w⦄, seen v → seen w → Match k t s h v w

end EvaluationWindow

/-- K1 conclusion, for any type of acceptable outcomes (choices of
arithmetic data) with a relation for the vistas visible from each.
Countable shelves indexed by κ. -/
def Framed {a : ι → Hour V I} {O : Type*} (k : LogScale u) (t : Therm) (α : ℝ)
    (sees : O → EvaluationWindow a → Prop) : Prop :=
  ∀ {κ : Type} [Countable κ] (s : κ → Collection a),
    (∀ c, (s c).Valid ↑u k.height α) →
    ∃ (h : ι → ℕ) (o : O), Tendsto h u atTop ∧ ∀ c, EvaluationWindow.Aligned k t (s c) h (sees o)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
