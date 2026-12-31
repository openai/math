module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Register

/-!
# Separator-to-detector interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections.Toric (DyadRoot)
open scoped Ac Reg

/-- Fixed parameters for short jet detection. -/
structure Lens where
  n : ℕ
  h : ℝ
  gap : ℝ
  big : 2 < n
  pos : 0 < h
  diff : 0 < gap

def Lens.f (l : Lens) := l.n * l.h

abbrev Grid (s : Spin) := DyadRoot.grid s.k

variable {R : Arith} {s : Spin}

/-- Family of shifted cuts. -/
structure Sensor (R : Arith) (s : Spin) where
  band : Reg R
  x : Grid s → band.Cut

namespace Sensor
variable [Coherent R] (d : Sensor R s)

def pool (H : Axes R) (l : Lens) :
    ((H l.f).E.tensor d.band.b).Cut :=
  ⨆ t : Grid s, ((H l.f).pkt (.ofDyad t.1) (2*l.h)).tensor (d.x t)

structure Good (H : Axes R) (l : Lens) : Prop where
  rank : d.band.b.rank = 1
  slide t : ∃ e : Link d.band d.band, ∀ u, e.iso.hom.push (d.x u) = d.x (u*t)
  cheap t : (-3 : EReal) ≤ d.band.b.d (d.x t)
  pool : ((-3*l.f : ℝ) : EReal) ≤ ((H l.f).E.tensor d.band.b).d (d.pool H l)
  separates : ∃ t, rk (d.pool H l) ≤ l.f * (rk (d.x 1 ⊔ d.x t) - l.gap)

end Sensor

/-- Tolerances for one comparison; can be taken arbitrarily small,
also making d/A and d A/(grid size) small. -/
structure Spin.Era (s : Spin) (ε : ℝ) : Prop extends s.OK where
  large : 1 ≤ s.T * ε
  thin : s.d / (s.A : ℝ) ≤ ε
  fine : s.d * ((s.A : ℝ) / 2^s.k) ≤ ε

/-- Signed subset difference. -/
def Signed (e : Fin s.d → ℤ) := (∀ i, |e i| ≤ 1) ∧ ∃ i, e i ≠ 0

def key (e : Fin s.d → ℤ) (a : s.posn) : Grid s := ∏ i, a i ^ e i

def Sensor.brand [Coherent R] (d : Sensor R s) (H : Axes R)
    (e : Fin s.d → ℤ) (k : ℕ) :
    ((s.surf (H s.A)).tensor d.band.b).Cut :=
  ⨆ a, (s.stamp (H s.A) a).tensor (d.x (key e a ^ k))

variable {B : Base} [Coherent B.R] {G : Type} [Finite G]

/-- Intermediate output: fresh centers, some signed subset, low
cost on sums keyed to that subset. -/
def BeaconHits (H : Axes B.R) (S : SectorRay B G) (σ : Set Nat.Primes) :=
  ∃ l : Lens, ∀ ε > (0:ℝ), ∀ M : ℕ,
    ∃ p ∈ σ, M ≤ p.val ∧
    ∃ (s : Spin) (_ : s.Era ε) (d : Sensor B.R s) (_ : d.Good H l),
    ∀ cen : Fin s.d → ℚ,
      ∃ e : Fin s.d → ℤ, Signed (s := s) e ∧
      ∀ k ≤ l.n, tax (B.prime p) s.T
        ((s.shelf (H s.A) S (fun i => cen i)).tensor d.band.b)
        (Score.ind (d.brand H e k)) ≤ ε
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
