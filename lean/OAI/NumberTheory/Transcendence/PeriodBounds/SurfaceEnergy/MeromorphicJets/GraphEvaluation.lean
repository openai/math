module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Basic
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-!
# Laurent graph and its jet evaluations (§C.3 of *Arithmetic estimates*)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Metric Filter
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}

/-- Unit scale coordinate on a port. -/
def coord (p : Port S) : S → ℂ := fun x => p.tile.symm x / p.radius

def place (p : Port S) : ℂ → S := fun z => p.tile (p.radius * z)

/-- At a point with local coordinate h, the germ of s as a function of
h, centered at that point. Only its Taylor coefficients will matter. -/
def germ (h : S → ℂ) (x : S) (s : S → ℂ) : ℂ → ℂ :=
  Classical.epsilon fun f =>
    AnalyticAt ℂ f 0 ∧ (∀ᶠ y in 𝓝 x, s y = f (h y - h x))

/--
Finite part convention: assign the polar monomials value zero
at the pole; a pole solution is identified with a total function
by requiring its regularized part to be holomorphic also at that point.
-/
def Line.Solves (L : Line S) (x : S) (Sng s : S → ℂ) : Prop :=
  L.Regular (s - Sng) x ∧ ∀ y, y ≠ x → L.Regular s y

def Line.part (L : Line S) (x : S) (Sng : S → ℂ) : S → ℂ :=
  Classical.epsilon (L.Solves x Sng)

def polarMono (h e : S → ℂ) (x : S) (l : ℕ) : S → ℂ :=
  fun y => e y / (h y - h x) ^ (l+1)

/-- Components carrying boundary data. -/
def loadedSet (P : ι → Port S) : Set S :=
  {x | ∃ i, (P i).center ∈ connectedComponent x}

/-- Closed surface-with-holes region, in the loaded components. -/
def wet (P : ι → Port S) : Set S :=
  loadedSet P \ ⋃ i, (P i).tile '' ball 0 (P i).radius

structure Seed (S ι : Type) [TopologicalSpace S] [ChartedSpace ℂ S] where
  line : Line S
  portFrame : ι → S → ℂ

structure Scope (S : Type) where
  frame : S → ℂ
  height : S → ℂ

structure Seed.Good (s : Seed S ι) (P : ι → Port S) : Prop where
  acyclic : s.line.Acyclic
  frame (i : ι) : ∀ x ∈ (P i).disk, s.line.Frame (s.portFrame i) x

structure Scope.Ready (t : Scope S) (s : Seed S ι) (P : ι → Port S) : Prop where
  frame : ∀ x ∈ wet P, s.line.Frame t.frame x
  coord : ∀ x ∈ wet P, Coord t.height x

namespace Seed

variable (s : Seed S ι) (P : ι → Port S)

def polar (j : ι) (l : ℕ) : S → ℂ :=
  polarMono (coord (P j)) (s.portFrame j) (P j).center l

def sectionFn (j : ι) (l : ℕ) : S → ℂ :=
  s.line.part (P j).center (s.polar P j l)

open Classical in
def tail (i j : ι) (l : ℕ) : ℂ → ℂ :=
  (((s.sectionFn P j l) - if i = j then s.polar P j l else 0) / s.portFrame i) ∘ place (P i)

/-- Entry from exponent `-(l+1)` at j to exponent m at i. -/
def G (i j : ι) (m l : ℕ) : ℂ :=
  PowerSeries.coeff m (taylorSeries 0 (s.tail P i j l))

def jet (t : Scope S) (x : S) (k : ℕ) (j : ι) (l : ℕ) : ℂ :=
  PowerSeries.coeff k (taylorSeries 0 (germ t.height x (s.sectionFn P j l / t.frame)))

/-- Truncations of G and the jet map. -/
def mat (m n : ℕ) : Matrix (ι × Fin m) (ι × Fin n) ℂ :=
  .of fun i j => s.G P i.1 j.1 i.2 j.2

def jets (t : Scope S) (p n : ℕ) (x : S) : Matrix (Fin p) (ι × Fin n) ℂ :=
  .of fun i j => s.jet P t x i j.1 j.2

end Seed

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
