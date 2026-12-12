module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Word

/-!
# Cut syntax for rectangular regions

Re-exporting `DigitBand.Parts.split` with handy raw columns (I → W)
rather than Labels, for transparency.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Region

variable [Digit]

def chop (K : Region) (I : Type) (c : ℤ) :
    (I → Word K) ≃ (I → Word (K.low c)) × (I → Word (K.high c)) :=
  ((K.all I).cut (fun _ => c)).split

theorem good_chop (K : Region) (I : Type) (c : ℤ) :
    GoodChart (K.chop I c) :=
  DigitBand.Parts.good _

theorem width_chop (K : Region) (I : Type) [Finite I] (c : ℤ) :
    width (I → Word K) = width (I → Word (K.low c)) + width (I → Word (K.high c)) :=
  (width_congr (K.chop I c)).trans (width_prod ..)

theorem width_columns (K : Region) (I : Type) [Finite I] :
    width (I → Word K) = Nat.card I * K.len * Real.log Digit.val :=
  width_all K

end OAI.NumberTheory.Transcendence.PeriodBounds.Region
