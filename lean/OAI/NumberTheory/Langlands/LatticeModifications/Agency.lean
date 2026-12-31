module

public import OAI.NumberTheory.Langlands.LatticeModifications.PriceLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Firing
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.MaskPrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LocalMarks

/-!
# Common presses

Uniform mask law. The press is common across evaluations matching
the cLen calibration at unit rate.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Rates Compression _root_.Filter EN

variable [GenericKit.{0}] {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
variable [VelocityKit.{0}] {t : Tuner}

namespace Vocalist

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)] (v : Vocalist A p C)

def Marks (T : Thermometer v.rep.fiber) : Prop :=
  ∀ L, (T.m L).Marks (fun t => v.vocal.draw (anchor v.geo L t))

def Fires {ι : Type} [Fintype ι] {input : Lab K} {bank : Option ι → Lab K}
    (M : Press input bank) (a : M.Prep v.vox) : Prop :=
  ∃ T, v.Marks T ∧ (gen C).map a = M.fire T

def Cal (b : ℝ) : Prop := cLen (v.geo.pull (A 1)) 1 = b

end Vocalist

namespace Rates
variable {h : Chassis c} {m : Micro}

def Hire.Shipped {w : Stock m} {R : Reel c} (k : Hire w R)
    {g : R.Groups} (M : k.Layout A t h g) : Prop :=
  ∀ {p : Nat.Primes} {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)] {v : Vocalist A p C},
    v.Valid → v.tuner = t → ∀ {a}, v.Fires M a → k.License a

def Setup.Shipped {s : ℝ} (q : Setup A t h s) (b : ℝ) (M : q.Layout) : Prop :=
  ∀ {p : Nat.Primes} {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)] {v : Vocalist A p C},
    v.Valid → v.tuner = t → v.Cal b → ∀ {a}, v.Fires M a → q.License a

variable (A t h)

structure RawAgency (m : Micro) : Prop where
  ship {w : Stock m} {R : Reel c} {k : Hire w R} {g : R.Groups} :
    k.RawFits g → ∃ M : k.Layout A t h g, k.Shipped M
  week {p : Nat.Primes} {f : Fleet A p} : f.Rigorous → f.tuner = t → f.RawWeek h m

structure HeatAgency (s : ℝ) : Prop where
  ship {q : Setup A t h s} : q.Fits → ∀ b, ∃ M, q.Shipped b M
  week {p : Nat.Primes} {f : Fleet A p} : f.Rigorous → f.tuner = t → f.HeatWeek h s

structure AgencyLaw (A : RateAtlas K) (t : Tuner) : Prop where
  raw {Leg : Type} [Fintype Leg] {c : ClockData Leg} (h : Chassis c) :
    ∀ᶠ m in comap Micro.M atTop, RawAgency A t h m
  heat {Leg : Type} [Fintype Leg] {c : ClockData Leg} (h : Chassis c) :
    ∀ᶠ s in atTop, HeatAgency A t h s

class AgencyAPI [GenericKit.{0}] [VelocityKit.{0}] : Prop where
  law {K : LabelKit} (A : RateAtlas K) (t : Tuner) : AgencyLaw A t

end Rates

theorem Fleet.Rigorous.priceLaw [AgencyAPI] {f : Fleet A p} (hf : f.Rigorous) :
    f.PriceLaw where
  raw h := (AgencyAPI.law A f.tuner).raw h |>.mono fun _ ha => ha.week hf rfl
  heat h := (AgencyAPI.law A f.tuner).heat h |>.mono fun _ ha => ha.week hf rfl

end OAI.NumberTheory.Langlands.LatticeModifications
