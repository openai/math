module

public import OAI.Yamabe.Gauge.OperatorPair
public import OAI.Analysis.Fredholm.Index

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Gauge

open Filter Topology

namespace OperatorPair

variable {G X Y : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable (P : OperatorPair G X Y)

/-- A Fredholm quasicomplex incorporating infinitesimal gauge transformations. -/
structure IsFredholm : Prop where
  compact : IsCompactOperator (P.D.comp P.L)
  exists_fredholm_augmentation : ∃ B, P.Admissible B ∧ (P.augment B).IsFredholm

/-- The index with gauge symmetries removed. Meaningful for good pairs. -/
def index : ℤ := P.gaugeFixed.index

/-- Free Fredholm pair (at a solution). -/
structure Free : Prop where
  fredholm : P.IsFredholm
  is_complex : ∀ g, P.D (P.L g) = 0
  gauge_injective : Function.Injective P.L

end OperatorPair
end Yamabe.Gauge

end

end

end OAI
