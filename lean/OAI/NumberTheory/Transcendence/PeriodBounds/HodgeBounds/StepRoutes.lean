module

public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Connected.PathConnected

/-!
# Short-step itineraries

*Arithmetic estimates* H/K. Compare the path constructions for iterated periods and Schanuel.PathTransport.Itinerary:
dense induction to chain up short steps with arithmetic vertices.
We want an actual chain with internal vertices, adjacent projections distinct.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Set _root_.Topology Metric Filter

variable {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y]
variable (p : Y → T × ℂ)

/-- Disk suitable for the two directions of a step. -/
def SmallStep (x y : Y) : Prop :=
  let t := (p x).1
  let a := (p x).2
  let b := (p y).2
  let D := ball a (16 * dist a b)
  a ≠ b ∧ ∃ f : ℂ → Y, ContinuousOn f D ∧
    (∀ z ∈ D, p (f z) = (t,z)) ∧ f a = x ∧ f b = y

/-- Small step stably (for pairs in the same fiber). -/
def Stride (x y : Y) : Prop :=
  ∀ᶠ w : Y × Y in 𝓝 (x,y), (p w.1).1 = (p w.2).1 → SmallStep p w.1 w.2

omit [TopologicalSpace T] in
lemma Stride.step {x y} {p : Y → T × ℂ} (h : Stride p x y) :
    (p x).1 = (p y).1 → SmallStep p x y := h.self_of_nhds

omit [TopologicalSpace T] in
lemma Stride.local {x y} {p : Y → T × ℂ} (h : Stride p x y) :
    ∀ᶠ w : Y × Y in 𝓝 (x,y), Stride p w.1 w.2 := h.eventually_nhds

-- Generation: StrideProof.

/-- Mesh vertices follow a path closely at a subdivision
(repetitions allowed). -/
def PathMesh {n : ℕ} (γ : unitInterval → ℂ) (ε : ℝ) (z : Fin (n+1) → ℂ) : Prop :=
  ∃ t : Fin (n+1) → unitInterval, t 0 = 0 ∧ t (Fin.last _) = 1 ∧
    Monotone t ∧
    ∀ i : Fin n, ∀ s ∈ Icc (t i.castSucc) (t i.succ),
      dist (z i.castSucc) (γ s) < ε ∧ dist (z i.succ) (γ s) < ε

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
