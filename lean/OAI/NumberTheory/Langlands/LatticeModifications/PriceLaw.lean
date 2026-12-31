module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Setup.HeatedPrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Detector
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.RawPrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet

/-!
# Uniform unmasked pricing law

At high speeds, across all evaluations in a fleet. Also auxiliary
guarantees valid at the same speeds.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Rates Compression Filter

variable [GenericKit.{0}] {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

namespace Rates.Band

variable {h : Chassis c} {R : Reel c} (b : Band h R)

structure Ready (m : Micro) (B L : ℝ) : Prop where
  pos : 0 < B
  size : B ≤ b.zoom.M
  ripe (j : R.Slot) : RipeAt b.zoom L (b.msg j)
  total : R.total m ≤ B

def Listens (f : Fleet A p) (m : Micro) (B L : ℝ) (g : R.Groups) : Prop :=
  ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox A p C}, f.has D →
    ∀ i, Detects D m B (b.bank A g i) (b.energy D.choir m g i) ∧
      ∀ {T}, Reel.Reasonable T L →
        (b.echo D.choir g T i).energy m = b.energy D.choir m g i

end Rates.Band

namespace Fleet

variable (f : Fleet A p)

structure RawWeek (h : Chassis c) (m : Micro) : Prop where
  ready {w : Stock m} {R : Reel c} {k : Hire w R} {g : R.Groups} :
    k.RawFits g → (k.raw f.tuner h).Ready m (rawCap m) m.coarse
  listens {w : Stock m} {R : Reel c} {k : Hire w R} {g : R.Groups} :
    k.RawFits g → (k.raw f.tuner h).Listens f m (rawCap m) m.coarse g
  price {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox A p C} :
    f.has D → RawPrice D h m

structure HeatWeek (h : Chassis c) (s : ℝ) : Prop where
  ready {q : Setup A f.tuner h s} : q.Fits → q.band.Ready q.m (cap s) (body s)
  listens {q : Setup A f.tuner h s} :
    q.Fits → q.band.Listens f q.m (cap s) (body s) q.g
  price {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox A p C} :
    f.has D → ∀ {q : Setup A f.tuner h s}, q.Fits → q.MixedPrice D

structure PriceLaw : Prop where
  raw {Leg : Type} [Fintype Leg] {c : ClockData Leg} (h : Chassis c) :
    ∀ᶠ m in comap Micro.M atTop, f.RawWeek h m
  heat {Leg : Type} [Fintype Leg] {c : ClockData Leg} (h : Chassis c) :
    ∀ᶠ s in atTop, f.HeatWeek h s

end Fleet
end OAI.NumberTheory.Langlands.LatticeModifications
