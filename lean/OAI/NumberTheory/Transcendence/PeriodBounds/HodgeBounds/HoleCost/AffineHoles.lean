module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SphereDegree
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DeckModels
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open TopologicalSpace Set Metric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT

def circ (U : Opens ℂ) (a : ℂ) : Set ℂ :=
  {z | closedBall a ‖z‖ ⊆ (U : Set ℂ)}

/-- Two disjoint holes with common log-radius. -/
structure Twins (U : Opens ℂ) (a b : ℂ) (l : ℝ) : Prop where
  left : closedBall a (Real.exp l) ⊆ (U : Set ℂ)
  right : closedBall b (Real.exp l) ⊆ (U : Set ℂ)
  sep : 2 * Real.exp l < dist a b

/-- Affine-coordinate size and separation bound of §H.4b. -/
structure Edges (U : Opens ℂ) (a b : ℂ) (C k : ℝ) : Prop where
  left : ‖a‖ ≤ C
  right : ‖b‖ ≤ C
  ball_left : ball a (Real.exp (-C*k)) ⊆ (U : Set ℂ)
  ball_right : ball b (Real.exp (-C*k)) ⊆ (U : Set ℂ)
  sep : Real.exp (-C*k) ≤ dist a b

variable {U : Opens ℂ} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]

structure WindowOf (p : T → U) (x : T) (t : Tile T) : Prop where
  source : t.source = circ U (p x)
  center : t 0 = x
  add : ∀ z ∈ t.source, (p (t z) : ℂ) = (p x : ℂ) + z

def window [IsSurface T] (p : T → U) (x : T) : Tile T :=
  letI : Nonempty (Tile T) := ⟨Tile.here x⟩
  Classical.epsilon (WindowOf p x)

namespace Roof

variable {p : T → U} (r : Roof p)

/-- Use when U cofinite. -/
def globe : r.cap.X → OnePoint ℂ :=
  Classical.epsilon (fun f => ∀ h, Prolong r.cap (Sail.cap U h) r.b f)

/-- Meromorphic coordinate for U cofinite (unspecified value at infinity). -/
def coord (x : r.cap.X) : ℂ :=
  Sail.land.symm (r.globe x)

def win (x : r.T) : Tile r.cap.X :=
  letI : Nonempty (Tile r.cap.X) := ⟨Tile.here (r.cap.ι x)⟩
  Classical.epsilon fun t =>
    t.source = (window r.b x).source ∧
    (t : ℂ → r.cap.X) = r.cap.ι ∘ window r.b x

def bin (x : r.T) (l : ℝ) : SurfaceEnergy.Port r.cap.X :=
  ⟨r.win x, l⟩

def duo (x y : r.T) (l : ℝ) : deck r.b ⊕ deck r.b → SurfaceEnergy.Port r.cap.X :=
  Sum.elim (fun γ => r.bin (γ.val x) l) (fun γ => r.bin (γ.val y) l)

/-- Fee of a lifted pair with data `a,b` indexed by deck transformations;
divided by degree. -/
def tab {X : Type*} [MetricSpace X] [WSpace X] [Space X]
    (x y : r.T) (l : ℝ) (a b : deck r.b → X) : ℝ :=
  fee (r.duo x y l) (Sum.elim a b) / Nat.card (deck r.b)

end Roof
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
