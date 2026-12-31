module

public import OAI.NumberTheory.Langlands.LatticeModifications.Match
public import OAI.NumberTheory.Langlands.Theta
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Minor

/-!
# Meromorphic step frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n : ℕ} {E : Type}

/-- Balanced with pole bound. -/
structure Gauge.Clean {R : Type} [NormedCommRing R] (x : Gauge n E R) (b : ℝ) : Prop where
  balanced : x.Balanced
  pole : x.Pole b

namespace Step

variable (s : Step n E)

variable {p : ℕ} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

variable (t : Tag p K)

/-- The frame at the tail of a meromorphic step presents actual lattices. -/
structure Renders (f : Gauge n E M) (X Y : Coset n E A R) : Prop where
  src : Coset.mk B f = Coset.toMer X
  dst : Coset.mk B (f * s.diag t.merZ) = Coset.toMer Y

/-- An adapter from an integral frame to the meromorphic frame
(change of basis, acting on right). -/
def Adapts (f : Gauge n E M) (g : s.Edge t.mer) : Prop :=
  (f * (Gauge.map MF.ofWB (Edge.src g))⁻¹).Pole 0

/-- Norm bound on both quotient blocks of a transition, and their inverses. -/
def Twin (f f' : Gauge n E M) (r : ℝ) : Prop :=
  ∃ g : s.Edge t.mer, f' = f * Gauge.map MF.ofWB (Edge.src g) ∧
    ∀ e i j, (s.High e i ↔ s.High e j) →
    ‖t.theta (Gauge.matrix (Edge.src g) e i j)‖ ≤ Real.exp r ∧
    ‖t.theta (Gauge.matrix (Edge.src (g⁻¹)) e i j)‖ ≤ Real.exp r

open Classical in
/-- Value of the low-block determinant in the active factor, from
actual to meromorphic basis. Agrees with any choice of adapter. -/
def voltage (f : Gauge n E M) : ℝ :=
  if h : ∃ g, s.Adapts t f g then
    -Real.log ‖t.theta (s.lowMinor (Edge.src h.choose))‖
  else 0

end Step
end OAI.NumberTheory.Langlands.LatticeModifications
