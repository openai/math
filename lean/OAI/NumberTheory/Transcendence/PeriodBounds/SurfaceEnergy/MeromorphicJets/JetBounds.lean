module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.GraphEvaluation
public import Mathlib.Data.Matrix.ColumnRowPartitioned


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Metric Filter
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}

/-- Positive modes m, negative n. -/
abbrev Raw (ι : Type) (m n : ℕ) : Type := (ι × Fin n) ⊕ (ι × Fin m)

def dock {m n : ℕ} : Raw ι m n → ι := Sum.elim Prod.fst Prod.fst

def mode {m n : ℕ} : Raw ι m n → ℤ :=
  Sum.elim (fun x => -((x.2 : ℕ) : ℤ) - 1) (fun x => x.2)

/-- Taylor observation at w through coordinate w on port i of a
finite [-n,m)-mode Laurent tuple; no geometry involved. -/
def laurJet [DecidableEq ι] (p m n : ℕ) (i : ι) (w : ℂ) :
    Matrix (Fin p) (Raw ι m n) ℂ :=
  .of fun k r => if dock r = i then
    PowerSeries.coeff k.val (taylorSeries w (fun z => z ^ mode r))
  else 0

/-- Entrywise. -/
def eBound {ι κ : Type} (M : Matrix ι κ ℂ) (a : ℝ) : Prop :=
  ∀ i j, ‖M i j‖ ≤ Real.exp a

namespace Seed

variable [Fintype ι] [DecidableEq ι] (s : Seed S ι) (P : ι → Port S)

/-- Total finite graph matrix of `s.mat`. -/
def graph (m n : ℕ) : Matrix (Raw ι m n) (ι × Fin n) ℂ :=
  Matrix.fromRows 1 (s.mat P m n)

/-- Obstruction. -/
def obst (m n : ℕ) : Matrix (ι × Fin m) (Raw ι m n) ℂ :=
  Matrix.fromCols (-s.mat P m n) 1

/-- Obstruction plus Taylor jets. -/
def extra (t : Scope S) (p m n : ℕ) (x : S) :
    Matrix ((ι × Fin m) ⊕ Fin p) (Raw ι m n) ℂ :=
  Matrix.fromRows (s.obst P m n) (Matrix.fromCols (s.jets P t p n x) 0)

/-- Bounds for one level. Widths b (fixed) and b' (shrinks with ε). -/
structure JetKit (t : Scope S) (a C b ε b' : ℝ) (p n : ℕ)
    (E : S → Matrix (ι × Fin (2*n)) (Fin p) ℂ) : Prop where
  jets_bound : ∀ x ∈ wet P, eBound (s.jets P t p n x) (ε * n)
  extra_bound : ∀ x ∈ wet P, eBound (E x) (ε * n)
  extra_hol : ∀ x ∈ wet P, ∀ i j, HolAt (fun y => E y i j) x
  surj : ∀ x ∈ wet P, ∃ B : Matrix (ι × Fin n) (Fin p) ℂ,
     s.jets P t p n x * B = 1 ∧ eBound B (C * p)
  transfer : ∀ x ∈ wet P, ∃ (M : Matrix (Raw ι n n) (Raw ι (2*n) (n/2)) ℂ)
      (T T' : Matrix (Fin p) (Fin p) ℂ)
      (J : Matrix ((ι × Fin n) ⊕ Fin p) (ι × Fin (2*n)) ℂ),
    s.extra P t p n n x * M = J * s.obst P (2*n) (n/2) ∧
    J * E x = Matrix.fromRows 0 T ∧
    T * T' = 1 ∧ T' * T = 1 ∧ eBound T (C * p) ∧ eBound T' (C * p) ∧
    eBound M (C * p) ∧ (∀ i j, dock i ≠ dock j → M i j = 0) ∧
    eBound J (C * n)
  rim_fw (i : ι) (w : ℂ) : 1 ≤ ‖w‖ → ‖w‖ ≤ Real.exp b' →
    ∃ B : Matrix (Fin p) (Raw ι n n) ℂ,
       eBound (s.jets P t p n (place (P i) w) - B * s.graph P n n) (-a * n) ∧
      eBound B (ε * n) ∧ ∀ k j, dock j ≠ i → B k j = 0
  rim_bw (i : ι) (w : ℂ) : 1 ≤ ‖w‖ → ‖w‖ ≤ Real.exp b' →
    ∃ B : Matrix (Raw ι (2*n) (n/2)) (Fin p) ℂ,
       eBound (E (place (P i) w) - s.obst P (2*n) (n/2) * B) (-a * n) ∧
      eBound B (ε * n) ∧ ∀ j k, dock j ≠ i → B j k = 0
  collar (i : ι) (w : ℂ) : 1 ≤ ‖w‖ → ‖w‖ ≤ Real.exp b →
    ∃ B : Matrix (Fin p) (Fin p) ℂ,
       eBound (laurJet p n n i w * s.graph P n n -
      B * s.jets P t p n (place (P i) w)) (-a * n) ∧ eBound B (C * p)

def JetKits (t : Scope S) : Prop :=
  ∃ a > 0, ∃ C > 0, ∃ b > 0, ∀ ε > 0, ∃ b' > 0, ∃ δ > 0,
    ∀ p n : ℕ, 1 ≤ p → (p : ℝ) ≤ δ * n → ∃ E, s.JetKit P t a C b ε b' p n E

end Seed

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
