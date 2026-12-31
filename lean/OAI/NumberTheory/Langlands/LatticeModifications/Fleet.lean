module

public import OAI.NumberTheory.Langlands.LocalCore
public import OAI.CategoryTheory.Langlands.TailTensor
public import OAI.NumberTheory.Langlands.LatticeModifications.Vox
public import OAI.NumberTheory.Langlands.LatticeModifications.Gears

/-!
# A fleet of physical realizations

A Fleet groups the evaluations admitted via `f.has D` with common
numeric parameters (`f.gears h` for every chassis `h`) and Tuner.
The asymptotic laws, to be stated separately, will apply uniformly
across these evaluations (e.g. with thresholds permitted to depend
on the fleet but not on the member).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open scoped Ac

variable [GenericKit.{0}] {K : LabelKit}

structure Fleet (R : RateAtlas K) (p : Nat.Primes) where
  tuner : Tuner
  lam : Micro → ℝ
  lam_pos : ∀ m, 0 < lam m
  lam_bdd : ∃ c, 0 < c ∧ ∀ m, lam m ∈ Set.Icc c c⁻¹
  has {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] (D : Vox R p C) : Prop

namespace Fleet
variable {R : RateAtlas K} {p : Nat.Primes} (f : Fleet R p)
  {Leg : Type} {c : ClockData Leg}

positivity_by lam _ _ using lam_pos

abbrev gears (h : Chassis c) : Gears where
  g := h.g
  haar := h.haar
  haar_pos := h.haar_pos
  lam := f.lam
  lam_pos := f.lam_pos
  lam_bdd := f.lam_bdd

end Fleet

end OAI.NumberTheory.Langlands.LatticeModifications
