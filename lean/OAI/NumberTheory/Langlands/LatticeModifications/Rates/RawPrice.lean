module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.StationBand
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.WorkerSample
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Pays

/-!
# Pricing unrecoded rows

Low mode; specification for a scalarized local evaluation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Real
open scoped Ac

variable {Leg : Type} {c : ClockData Leg} {m : Micro}
variable {K : LabelKit} {A : RateAtlas K}

/-- Size allowance when recoding/heating not required. -/
def rawCap (m : Micro) : ℝ := exp √(m.lg)

lemma rawCap_pos (m : Micro) : 0 < rawCap m := exp_pos _

positivity_by rawCap _ using rawCap_pos

variable [Fintype Leg]

structure Hire.RawFits {w : Stock m} {R : Reel c}
    (k : Hire w R) (g : R.Groups) : Prop where
  hire : k.Fits
  leaves : Fintype.card w.Leaf ≤ m.lg ^ 10
  total : R.total m ≤ rawCap m
  colors : Fintype.card g.Color ≤ rawCap m

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C]
  [Measured C] [LengthComplete C] [SemTensor C]
variable {p : Nat.Primes}

/-- Raw pricing guarantee. No mask; use a net as needed. -/
def RawPrice (D : Vox A p C) (h : Chassis c) (m : Micro) : Prop :=
  ∀ {w : Stock m} {R : Reel c} {k : Hire w R} {g : R.Groups},
  k.RawFits g →
  ∀ {u H : ℝ}, Counter (rawCap m) u H →
  ∀ {b : (k.raw D.tuner h).Tests D.choir g},
  (k.raw D.tuner h).TestsFit D.choir m (rawCap m) u b →
  ∀ {ι : Type} [Fintype ι] {x : ι → w.Songs h p} {lo hi : ι → ℝ},
  (∀ i, k.Testable D m.coarse (x i)) →
  (∀ i, (k.raw D.tuner h).Fees D.choir m (rawCap m) u H b
    (k.film (x i)) (lo i) (hi i)) →
  Pays H (fun i => w.ticket D H (x i)) w.target lo hi (w.toll u)

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
