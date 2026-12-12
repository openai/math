module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.LiftConstruction


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation VolumeComparison Puiseux

structure Room (K : Type) [Field K] where
  P : Set (K →+* ℂ)
  rs : ℝ
  rw : ℝ
  H : ℝ
  W : ℝ
  rw_le : rw ≤ 1
  H_nonneg : 0 ≤ H
  W_nonneg : 0 ≤ W

variable {K : Type} [Field K]

namespace Room

/-- Ports in the packet over the domain. -/
structure Here (r : Room K) (d : ℕ+) (p : Port Bool K .arch) : Prop where
  mem : p.σ ∈ r.P
  small : ‖p.z true‖ < r.rs
  nz : p.z false ≠ 0
  low : ‖p.z false‖ ^ d.val < r.rw

structure Includes (r : Room K) (a : PrescribedBranch K) : Prop where
  small : Real.exp (-a.S true) < r.rs
  low : Real.exp (-a.S false) < r.rw

/-- RHS based on D; offset allowed. -/
def cost (r : Room K) (d : ℕ+) (D : ℕ) (p : Port Bool K .arch) : ℝ :=
  (r.H * D + r.W) * (1 - Real.log (‖p.z false‖ ^ d.val))

/-- Archimedean gate growth at multiplier c. -/
def Fits (r : Room K) (d : ℕ+) (D c : ℕ)
    {X : Type} [Fintype X] [DecidableEq X] (g : Air Bool K X) :=
  ∀ p : Port Bool K .arch, r.Here d p → p.Spot 1 (c * r.cost d D p) g

end Room

variable [NumberField K]

/-- Stamp on input job: format, phase views, gate estimates.
Cost bases D needn't name mode widths exactly, e.g. one can use
a common upper bound if several widths are involved. -/
structure Job.Stamp (j : Job K) (k : ℝ) (n N : ℕ)
    (r : Room K) (mode : ℕ → ℕ) (s : ℕ → GrowthBudget K j.e) : Prop where
  form : j.Form k n N
  reference : j.D.gates = []
  view [OperatorBounds] (F : Pod ℕ) (σ : K →+* ℂ) :
    F.Check → σ ∈ r.P → j.View k n N F σ
  includes : r.Includes j.toPrescribedBranch
  carries (i) : j.Carries i (s i)
  fits (i) : j.Both fun _ g => r.Fits j.d (mode i) 1 (g i)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
