module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.Profile.Pull
public import OAI.NumberTheory.Langlands.Sb.SbPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Price linkage on a finite Galois quotient

Return to emitter arithmetic to compare a height involving both slot and
static cuts. Unlike `Spools`, here we need slots of *colored* profiles;
but only prices, not compatibility of specializations or integral maps.
Used also in P7.
-/

namespace Seat

open ArithmeticIntersections Arith OrderDual

variable {E R : Arith} [E.Coherent] [R.Coherent] {K : Sky}

/-- Heights match across the reversal on joins of rectangles
of active slots and passive cuts. -/
structure SamePrice (k : Seat R K) (r : Reversal E R) (s : Mixed.Spindle E)
    (F : GField) (proj : K.G →ₜ* F.G) : Prop where
  price {w : ℝ} (hw : 0 < w) {C : E.Bundle} (hC : C.Neutral) (hc : 0 < C.rank)
      {ι : Type} (f : ι → Profile F.G) (y : ι → C.Cut) :
    k.ht (r.bundle C) w
      (⨆ i, k.slot (r.bundle C) w ((f i).pull proj) ⊓ k.st (r.bundle C) w (toDual (r.cut (y i)))) =
    -((s.X w).tensor C).d
      (⨆ i, (Sb.pair (s.X w).gen C.gen).rect (s.slot w F (f i)) (y i))

end Seat
end OAI.NumberTheory.Langlands.GaloisReciprocity
