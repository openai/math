module

public import OAI.NumberTheory.Langlands.LatticeModifications.LeafJob
public import OAI.NumberTheory.Langlands.LatticeModifications.Traj.Bracket
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Scan
public import OAI.NumberTheory.Langlands.Digit.Moves

/-!
# Warm experiments at a fixed width

Interface for the quantitative sweep in Paper 4, `rates:sweep`. This is for
a single `LeafJob`, all row endpoints in one window pair of durations. The
potentials themselves are for words, combining many such experiments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Micro

/-- Long endpoint duration in sweep at window width H. -/
def long (m : Micro) (H : ℝ) := m.M ^ 50 * H

/-- Short endpoint duration. -/
def short (m : Micro) (H : ℝ) := m.M ^ (1/10 : ℝ) * H

/-- Allowed total offsets size (see `Warm.Ready`). -/
def offsets (m : Micro) (H : ℝ) := m.M ^ (0.0001 : ℝ) * H

/-- Sweep bound as fraction of width/scaled move, per leaf, before
dividing by the quantile parameter. -/
def drift (m : Micro) := m.M ^ (-0.001 : ℝ)

end Micro

namespace LeafJob

open Digit Real

variable {Leg : Type} {c : ClockData Leg} {h : Chassis c}

/-- Fixed presentation for comparing warm experiments on this leaf.
`base` is the baseline row moment. -/
structure Loft (j : LeafJob h) (p : Nat.Primes) where
  env : (r : j.Row) → Traj.Env p (j.Axis r)
  base : j.Row → ℝ

variable {p : Nat.Primes} {j : LeafJob h}

namespace Loft

variable (a : j.Loft p)

/-- Warm experiment: two shells and moment per row. -/
abbrev Seat := (r : j.Row) → (a.env r).WarmPair

/-- Equality on the inputs used to compute the sweep potential. -/
def Same (x y : a.Seat) : Prop :=
  ∀ r, Set.EqOn (x r).upper (y r).upper (slit p) ∧ Set.EqOn (x r).lower (y r).lower (slit p)

/-- Calibration conditions including the trajectory bound and
the per-row moment variation. -/
structure Fits (H C : ℝ) (x : a.Seat) (z : j.Route p) : Prop where
  sane (r) : (z r).Sane
  bounded (r) : (z r).Bounded j.m.coarse
  holds (r) : (a.env r).Holds j.m (z r) (x r) (j.m.offsets H)
    (j.amp * j.m.long H) (j.amp * j.m.short H)
  deviation (r) : |(x r).moment - a.base r| ≤ C * H * exp (-j.shift r)

/-- Tiny move. t∈[0,1] is a relative length: the error bound will contain
a factor t. -/
def Tiny (H t : ℝ) (x y : a.Seat) : Prop :=
  ∀ r, (x r).Tiny (y r) (j.m.M ^ 60 * H) ((j.m.M ^ 700)⁻¹ * t)

/-- Interior affine motion; all change of moments allowed at the `Fits`
scale. Apply to compare at 0 and t∈[0,1]. -/
def Affine (x : ℝ → a.Seat) : Prop :=
  ∀ r, Warm.Affine (fun s => x s r) (Set.Icc (-1) 2)

variable [Fintype Leg]

/-- Leaf correction. -/
def correction (x : a.Seat) :=
  ∑ r, j.wt r * j.amp * ((x r).moment - a.base r)

end Loft

lemma Loft.Fits.abs_correction_le [Fintype Leg] {a : j.Loft p}
    {x : a.Seat} {z} {H C : ℝ} (q : a.Fits H C x z) :
    |a.correction x| ≤ C * H * j.aperture := by
  rw [correction, LeafJob.aperture_eq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun r _ => ?_)
  have h := mul_nonneg (j.wt_pos r).le j.amp_pos.le
  rw [abs_mul, abs_of_nonneg h, mul_left_comm (C * H)]
  exact mul_le_mul_of_nonneg_left (q.deviation r) h

end LeafJob
end OAI.NumberTheory.Langlands.LatticeModifications


/-!
## Sweep certificate

An input-output interface for Paper 4 `rates:sweep`. This file only records
the form of the estimate, not hypotheses ensuring it.

A sweep uses a fixed chassis, finitely many leaf jobs, a prime, width H>0,
0<α≤1/4, and an allowance C≥0 for moment movements. At each leaf a route
specifies an ordinary (unwarmed) input. The independent datum is a cost
function for quantile probes on such routes (request s in [0,H], cost
in the same units). `Sweeps` says that for **any** lofts (fixed bases,
markings and reference moments), there is a potential on warm seats.
-/


namespace OAI.NumberTheory.Langlands.LatticeModifications

open BLine

variable {Leg : Type} {c : ClockData Leg} {h : Chassis c} {j : LeafJob h}
variable {p : Nat.Primes}

namespace LeafJob.Loft

/-- Analytic motion of all shells in this leaf. -/
structure Motion (a : j.Loft p) (S : Study (Tilt p.val (Cp p.val)))
    (V : Set (BLine (Tilt p.val (Cp p.val))))
    (x : Tilt p.val (Cp p.val) → a.Seat) : Prop where
  upper (r) : Digit.MovesOn S V (fun t => (x t r).upper)
  lower (r) : Digit.MovesOn S V (fun t => (x t r).lower)

end LeafJob.Loft

namespace Rates

variable {ι : Type}

/-- Routes on all jobs. -/
abbrev Routes (J : ι → LeafJob h) (p : Nat.Primes) :=
  (i : ι) → (J i).Route p

variable {J : ι → LeafJob h}

/-- A collection of lofts. -/
@[ext] structure Deck (J : ι → LeafJob h) (p : Nat.Primes) where
  loft (i : ι) : (J i).Loft p

namespace Deck

variable (D : Deck J p)

abbrev Seat := (i : ι) → (D.loft i).Seat

def Fits (H C : ℝ) (x : D.Seat) (z : Routes J p) :=
  ∀ i, (D.loft i).Fits H C (x i) (z i)

def Good (H C : ℝ) (x : D.Seat) :=
  ∃ z, D.Fits H C x z

def Tiny (H t : ℝ) (x y : D.Seat) :=
  ∀ i, (D.loft i).Tiny H t (x i) (y i)

def Affine (x : ℝ → D.Seat) :=
  ∀ i, (D.loft i).Affine (fun s => x s i)

def Same (x y : D.Seat) :=
  ∀ i, (D.loft i).Same (x i) (y i)

def Motion (S : Study (Tilt p.val (Cp p.val))) (V) (x : Tilt p.val (Cp p.val) → D.Seat) :=
  ∀ i, (D.loft i).Motion S V (fun t => x t i)

def correction [Fintype Leg] [Fintype ι] (x : D.Seat) :=
  ∑ i, (D.loft i).correction (x i)

end Deck

variable [Fintype Leg] [Fintype ι]

local notation "K" => Tilt p.val (Cp p.val)

/-- A potential certificate with relative error ε (including the cost
of dividing by α). -/
structure Potential (D : Deck J p) (H α C ε : ℝ)
    (cost : Routes J p → ℝ → ℝ) (w : D.Seat → ℝ) : Prop where
  valid {x z} : D.Fits H C x z → ScanCost H (cost z)
  estimate {x z} : D.Fits H C x z →
    |w x + D.correction x - scan H α (cost z)| ≤ ε * H
  same {x y} : D.Good H C x → D.Good H C y → D.Same x y → w x = w y
  tiny {x y t} : D.Good H C x → D.Good H C y →
    t ∈ Set.Icc 0 1 → D.Tiny H t x y →
    |w x + D.correction x - (w y + D.correction y)| ≤ ε * H * t
  affine {x : ℝ → D.Seat} {z t} : D.Affine x →
    (∀ s ∈ Set.Icc (-1) 2, D.Fits H C (x s) z) → t ∈ Set.Icc 0 1 →
    |w (x 0) + D.correction (x 0) - (w (x t) + D.correction (x t))| ≤ ε * H * t
  motion {S : Study K} {V} {x : K → D.Seat} : S.Admissible → V ⊆ S.region →
    IsOpen V → D.Motion S V x →
    (∀ t, pt t ∈ V → D.Good H C (x t)) →
    WPSHOn V (fun t => -w (x t))

/-- Sweep conclusion for a given cost. -/
def Sweeps (J : ι → LeafJob h) (p : Nat.Primes) (H α C ε : ℝ)
    (cost : Routes J p → ℝ → ℝ) : Prop :=
  ∀ D : Deck J p, ∃ w, Potential D H α C ε cost w

end Rates
end OAI.NumberTheory.Langlands.LatticeModifications


/-!
## Routes for the blade estimate

For a study and harmonic height bounded by A>0, a family of routes
admits a blade comparison if at a common endpoint for each leaf
(the long duration for A), there is an analytic presentation of the
raw unperturbed shells.
-/


namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open BLine

variable {Leg : Type} {c : ClockData Leg} {h : Chassis c} {p : Nat.Primes}

local notation "K" => Tilt p.val (Cp p.val)

/-- Common bounds and motion for an unperturbed endpoint. -/
def PlaysOn {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Study K) (V : Set (BLine K))
    (t : ℝ) (z : K → Traj p ι) :=
  ∃ E : Traj.Env p ι, (∀ v, pt v ∈ V → E.Bounds (z v) t) ∧
    Digit.MovesOn S V (fun v => E.path (z v).M t)

/-- Hypotheses on the deformation of a sample. -/
structure BladeOn {ι : Type} (J : ι → LeafJob h) (S : Study K) (V : Set (BLine K))
    (A : ℝ) (z : K → Routes J p) : Prop where
  sane (v) : pt v ∈ V → ∀ i r, (z v i r).Sane
  bounded (v) : pt v ∈ V → ∀ i r, (z v i r).Bounded (J i).m.coarse
  plays (i r) : PlaysOn S V ((J i).amp * (J i).m.long A) (fun v => z v i r)

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
