module

public import Mathlib.Topology.Algebra.Group.Matrix
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.UnitaryAction
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements

/-!
# Disk fields
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter MeasureTheory OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Topology ComplexConjugate ENNReal Matrix.Norms.Frobenius
open SurfaceEnergy SurfaceMetric
open scoped UpperHalfPlane MatrixGroups

local notation "Sl" => SL(2, ℝ)
local notation "Q" => (Bool × Bool)
local notation "I₀" => UpperHalfPlane.I

def form : Two := twoByTwo 0 Complex.I (-Complex.I) 0

def fromF (g : Sl) : Two := ((motion g)⁻¹).transpose.map Complex.ofReal

/-- Takes the second line to the line through `(ζ, 1)` in Cayley coordinates. -/
def Hits (g : Two) (ζ : ℂ) : Prop :=
  g true true ≠ 0 ∧ g false true = ζ * g true true

/-- Disk coordinate on ℍ. -/
def aperture (z : ℂ) : ℂ := (Complex.I - z) / (Complex.I + z)

/-- The elliptic action in Cayley coordinates is exactly SU(1,1).
Before the coordinate change it preserves `form`, an imaginary multiple
of the real symplectic matrix. In these formulas `g` acts on ℍ by
fractional linear transformations. -/
structure Rotation : Prop extends UnitaryActionLaws where
  wire_mem (g : Sl) : wireRot g ∈ special
  label_eq (g : Sl) : labelRot g = realify ((wireRot g)⁻¹).transpose
  label_mul (f g : Sl) : labelRot (f * g) = labelRot f * labelRot g
  label_one : labelRot 1 = 1
  label_det (g : Sl) : (labelRot g).det ≠ 0
  toF_orthogonal : toF.transpose * toF = 1
  toF_det : toF.det ≠ 0
  intertwine (g : Sl) : toF * labelRot g = scene Bool g * toF
  dual : ∀ i j, toF i j = realify ((cayley⁻¹).transpose) (i.2, i.1) j
  hermitian : star cayley * form * cayley = signature
  preserve (g : Sl) : star (fromF g) * form * fromF g = form
  onto (M : Two) (h : M ∈ special) : ∃ g : Sl, wireRot g = M
  line (g : Sl) :
    let M := fromF g * cayley
    M false true ≠ 0 ∧ M true true = M false true * ((g • I₀ : ℍ) : ℂ)
  transitive (z : ℍ) : ∃ g : Sl, g • I₀ = z
  hol : ∀ z : ℂ, AnalyticAt ℂ (fun w => ((1 : ℂ), w)) z
  center : aperture Complex.I = 0
  aperture_bij : Set.BijOn aperture {z | 0 < z.im} (Metric.ball 0 1)
  aperture_hol {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ aperture z ∧
    2 * ‖deriv aperture z‖ / (1 - ‖aperture z‖^2) = z.im⁻¹
  hit (z : ℍ) (g : Sl) : Hits (wireRot g) (aperture z) ↔ g • I₀ = z
  aperture_onto (ζ : ℂ) (h : ‖ζ‖ < 1) : ∃ z : ℍ, aperture z = ζ
  hits (z : ℍ) : ∃ g ∈ special, Hits g (aperture z)
  cont : Continuous wireRot

variable [Digit] {A : Arena} {t : Therm}

local notation "N" => ComplexState A t Unit
local notation "Y" => ComplexState A t Bool

/-- Original wire basis. -/
def pairDisk (a b : N) (z : ℍ) : Y := (pair a b).wire (wireRot z.toSL2R)

/-- In the elliptic basis. -/
def disk (a b : N) (z : ℍ) : Y := (pairDisk a b z).act toF

def DiskBound (a b : N) (C : ℝ) : Prop :=
  0 ≤ C ∧ LipschitzWith C.toNNReal (disk a b)

structure DiskFacts : Prop where
  pair_I (a b : N) : pairDisk a b I₀ = pair a b
  disk_I (a b : N) : disk a b I₀ = (pair a b).act toF
  pair_smul {a b : N} (ha : a.Maxwell) (hb : b.Maxwell) (g : Sl) (z : ℍ) :
    pairDisk a b (g • z) = (pairDisk a b z).wire (wireRot g)
  projection {a b : N} (ha : a.Maxwell) (hb : b.Maxwell) {z : ℍ}
      {M : Two} (hm : M ∈ special) (h : Hits M (aperture z)) :
    pairDisk a b z = (pair a b).wire M
  label (g : Sl) (x : Y) : x.act (labelRot g) = x.wire (wireRot g)
  disk_smul {a b : N} (ha : a.Maxwell) (hb : b.Maxwell) (g : Sl) (z : ℍ) :
    disk a b (g • z) = (disk a b z).act (scene Bool g)
  disk_unique {f : ℍ → Y} {a b : N}
    (hom : ∀ (g : Sl) (z : ℍ), f (g • z) = (f z).act (scene Bool g))
    (base : f I₀ = (pair a b).act toF) : f = disk a b
  disk_dist (a b c d : N) (z : ℍ) :
    dist (disk a b z) (disk c d z) = dist (pair a b) (pair c d)
  diskLip {a b : N} (ha : a.Maxwell) (hb : b.Maxwell) :
    SULip (pair a b) ↔ LocallyLipschitz (disk a b)
  bound {a b : N} (ha : a.Maxwell) (hb : b.Maxwell) {C : ℝ}
    (h : SUCap (pair a b) C) : DiskBound a b (10 * C)
  pair_bound {a b : N} {C : ℝ} (h : DiskBound a b C) :
    LipschitzWith C.toNNReal (pairDisk a b)
  suCap {a b : N} (ha : a.Maxwell) (hb : b.Maxwell) {C : ℝ} (h : DiskBound a b C) :
    SUCap (pair a b) (10 * C)
  dial {a b : N} {C : ℝ} (h : DiskBound a b C) (s : ℝ) : DiskBound (a.dial s) (b.dial s) C
  closed (C : ℝ) : IsClosed {p : N × N | DiskBound p.1 p.2 C}

section Quotient

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [MeasurableSpace S]
  {p : ℍ → S} (g : ConformalMetric S) (P : PairGauge)

structure DiskCostLaws : Prop where
  pair_fee {a b : N} (h : Arc a b)
    (ρ : deck p → Matrix Q Q ℤ) (hρ : IsIntegralRep ρ)
    (ha : ∀ d : deck p, ∃ γ : Sl, (∀ z, d.val z = γ • z) ∧ (ρ d).map Int.cast = labelRot γ) :
    StateSpace.House g ρ (pairDisk a b) ∧
      StateSpace.price p (pairDisk a b) = g.area.real Set.univ * P.H a b / 4
  disk_fee {a b : N} (h : Arc a b)
    (ρ : deck p → Matrix Q Q ℤ) (hρ : IsIntegralRep ρ)
    (ha : ∀ d : deck p, ∃ γ : Sl, (∀ z, d.val z = γ • z) ∧ (ρ d).map Int.cast = scene Bool γ) :
    StateSpace.House g ρ (disk a b) ∧
      StateSpace.price p (disk a b) = g.area.real Set.univ * P.H a b / 4

end Quotient

class Mission : Prop where
  rotation : Rotation
  facts [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm} :
    DiskFacts (A := A) (t := t)
  fees [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm}
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S] {p : ℍ → S} (hp : Fleet .hyp p)
      {g : ConformalMetric S} (hg : Fits .hyp p g) {P : PairGauge} (hP : Matches P) :
    DiskCostLaws (A := A) (t := t) (p := p) g P

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
