module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.LatticeOperations

/-!
# Direct sum of registers

Adapted from Schanuel.Presentation.DimensionRatio, Schanuel.Presentation.CellSum; see for further credits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type}

lemma fits_inl (P : Pace ι) (X Y : Reg ι) : P.Fits X.bulk (X.sum Y).bulk :=
  Pace.fits_of_le fun i => by
    simp only [Reg.bulk_apply, Reg.sum, Frame.dim_sum]
    exact le_add_of_nonneg_right (Y.dim_pos i).le

lemma fits_inr (P : Pace ι) (X Y : Reg ι) : P.Fits Y.bulk (X.sum Y).bulk :=
  Pace.fits_of_le fun i => by
    simp only [Reg.bulk_apply, Reg.sum, Frame.dim_sum]
    exact le_add_of_nonneg_left (X.dim_pos i).le

def stack {C : PriceSystem ι} {X Y : Reg ι} (x : Ground C X) (y : Ground C Y) :
    Ground C (X.sum Y) :=
  (x.rescale (fits_inl _ X Y)).sum (y.rescale (fits_inr _ X Y))

end OAI.NumberTheory.Transcendence.PeriodBounds
