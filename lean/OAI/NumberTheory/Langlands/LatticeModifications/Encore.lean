module

public import OAI.NumberTheory.Langlands.LatticeModifications.Program
public import OAI.NumberTheory.Langlands.Soloist
public import OAI.NumberTheory.Langlands.LatticeModifications.Mean

/-!
# Encore

A family of arithmetic samples, enabling single-evaluation or
mean pressure in our arithmetic program.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open Filter ArithmeticIntersections Arith
open scoped Ac

section
variable [GenericKit.{0}] {R : Arith} [HaveSys] [LengthComplete R.G] [SlopeTensor R]
    (v : R.Place) [v.Central]

structure EncoreSeat where
  C : Ac.{0}
  [ab : Abel C]
  [td : TauDepth C]
  [me : Measured C]
  [lc : LengthComplete C]
  [core : LocalCore C]
  [sem : SemTensor C]
  [tail : TailTensor C]
  [star : StarTensor C]
  [window : WindowTensor C]
  [solo : Subsingleton (Eval C)]
  s : SkySample v C
  actual : s.Actual

namespace EncoreSeat
attribute [instance] ab td me lc core sem tail star window solo
end EncoreSeat

structure Encore where
  seat : v.Eval → EncoreSeat v
  agrees (e) : (seat e).s.e = e

end

open _root_.MeasureTheory

variable [GenericKit.{0}] [VelocityKit.{0}] [HaveSys] {B : Base} {T : PlaceTower}
    {K : LabelKit} {R : RateAtlas K}
    [LengthComplete B.R.G] [SlopeTensor B.R] [NeutralTensor B.R]
    {p : Nat.Primes} [(B.prime p).Central] (f : Festival B T R)

def EncoreSeat.perform (a : EncoreSeat (B.prime p)) : (f.fleet p).Single where
  C := a.C
  D := (f.soloist a.s).vox
  has := ⟨inferInstance,a.s,a.actual,rfl⟩

namespace Encore
variable (e : Encore (B.prime p))

def perform (w : (B.prime p).Eval) := (e.seat w).perform f

include e in
lemma nonempty_single : Nonempty (f.fleet p).Single :=
  ⟨e.perform f Classical.ofNonempty⟩

def atSeat (w : (B.prime p).Eval) : Statistic (f.fleet p).Single :=
  Statistic.pin (e.perform f w)

lemma atSeat_fair (w) : (e.atSeat f w).Fair :=
  Statistic.pin_fair _

variable (μ : Measure (B.prime p).Eval) [IsProbabilityMeasure μ]

def mean : Statistic (f.fleet p).Single :=
  Statistic.upper μ (e.perform f)

lemma mean_fair : (e.mean f μ).Fair :=
  Statistic.upper_fair μ (e.perform f)

end Encore
end OAI.NumberTheory.Langlands.LatticeModifications
