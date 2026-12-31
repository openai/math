module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase

/-!
# Seat, assumptions

Conditions on a concrete P8 tape, including P1 energy identity
for the *scalar* slots.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open MeasureTheory.Langlands

open ArithmeticIntersections

/-- Conditions on a seat. Normally used with additional arithmetic
hypotheses (`Ambient`, `IsDense`) and peel/seam data. -/
structure Valid {R : Arith} {K : Sky} (S : Seat R K) : Prop where
  phase : S.l.Phase S.m
  full : S.t.Full
  mult : S.t.mult = 1
  retained {p : Nat.Primes} : K.good p → p ∈ S.m.retained
  law {p : Nat.Primes} (hp : K.good p) :
    S.m.law p = (haarProb K.G).map (fun k ↦ k * K.frob p * k⁻¹)
  height (F : Profile K.G) (hF : K.Regular F) {w : ℝ} (hw : F.mass < w) :
    - (S.t.T w).d (S.l.kernel w F)
      = (K.energy F : EReal) + ↑((w - F.mass) * F.moment : ℝ)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
