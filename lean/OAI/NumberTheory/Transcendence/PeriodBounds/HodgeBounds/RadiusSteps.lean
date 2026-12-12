module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.StepRoutes
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.MarkedLines
public import Mathlib.Topology.Homotopy.Affine
public import Mathlib.Analysis.Normed.Module.Convex


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Metric Filter Set _root_.Topology

section

variable {T Y : Type} [TopologicalSpace Y]

/-- Flat step with explicit extra room, centered at the destination. -/
def DirectedRadiusStep (p : Y → T × ℂ) (δ : ℝ) (x y : Y) : Prop :=
  let t := (p x).1
  let a := (p x).2
  let b := (p y).2
  let D := ball b (4 * dist a b + δ)
  ∃ f : ℂ → Y, ContinuousOn f D ∧
    (∀ z ∈ D, p (f z) = (t,z)) ∧ f a = x ∧ f b = y

/-- Flat step both ways (in the fiber), holding stably. -/
def LocalRadiusStep (p : Y → T × ℂ) (δ : ℝ) (x y : Y) : Prop :=
  ∀ᶠ w : Y × Y in 𝓝 (x,y), (p w.1).1 = (p w.2).1 →
    DirectedRadiusStep p δ w.1 w.2 ∧ DirectedRadiusStep p δ w.2 w.1

variable {p : Y → T × ℂ} {δ : ℝ}

lemma DirectedRadiusStep.travel {x y : Y} (h : DirectedRadiusStep p δ x y) (hδ : 0 < δ) :
    ∃ q : Path x y, ∀ t, p (q t) = ((p x).1, Path.segment (p x).2 (p y).2 t) := by
  obtain ⟨f, cont, proj, src, tgt⟩ := h
  let s := Path.segment (p x).2 (p y).2
  let d := dist (p x).2 (p y).2
  have hn : 0 ≤ d := dist_nonneg
  have a : (p x).2 ∈ ball (p y).2 (4*d + δ) := mem_ball.2 (show d < _ by linarith)
  have inside (t) : s t ∈ ball (p y).2 (4*d + δ) :=
    (convex_ball ..).segment_subset a (mem_ball_self (by positivity)) <| by
      rw [← Path.range_segment]
      exact mem_range_self t
  exact ⟨⟨⟨_, cont.comp_continuous s.continuous inside⟩,
    show f (s 0) = x by rw [s.source]; exact src,
    show f (s 1) = y by rw [s.target]; exact tgt⟩,fun t => proj _ (inside t)⟩

end

namespace RadiusSteps
variable {T : Type} [TopologicalSpace T] (P : MarkedLines T)

/-- Geometric criterion on the pair of vertices. -/
def Disk (t : T) (a b : ℂ) : Prop :=
  closedBall b (4 * dist a b) ⊆ (P.U t : Set ℂ)

def Pair (t : T) (a b : ℂ) : Prop := Disk P t a b ∧ Disk P t b a

def Moves (x y : P.Y) : Prop :=
  ∃ q : Path x y, ∀ s, P.co (q s) = (P.base x, Path.segment (P.z x) (P.z y) s)

def Clear (x y : P.Y) : Prop := Pair P (P.base x) (P.z x) (P.z y) ∧ Moves P x y

/-- Radius-four short steps at a limiting point are an open condition, and have
uniform slack on a neighborhood, including when a step there has length zero. -/
def Opens : Prop :=
  ∀ {T : Type} [TopologicalSpace T] (P : MarkedLines T),
    IsOpen {p : T × ℂ × ℂ | Pair P p.1 p.2.1 p.2.2} ∧
    (∀ (x : P.Y) (b : ℂ), Pair P (P.base x) (P.z x) b →
      ∃ y : P.Y, P.z y = b ∧ Clear P x y) ∧
    (∀ x y, Clear P x y → ∀ᶠ δ in 𝓝[>] (0:ℝ), LocalRadiusStep P.co δ x y) ∧
    (∀ x y, P.base x = P.base y →
      ∀ δ : ℝ, 0 < δ → LocalRadiusStep P.co δ x y → Clear P x y)

end RadiusSteps
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
