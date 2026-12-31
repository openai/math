module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WindPay.Pay
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.GLiftMarkers
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Interpolable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PhysicalStencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.PassiveSeat
public import OAI.NumberTheory.Langlands.LMS.Solar.Ticks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.TupleLoss
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
public import OAI.NumberTheory.Langlands.Base.Regular

/-!
# The winding payment theorem (statement)

The coefficient-budget constant is uniform
also over arithmetic realizations including Gaussian lifts. Payment
against the passive sensor, at every prime and evaluation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Arith Mixed Meters

def PaymentLaw {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : ZpMatRep ℓ (AbsGal ℚ) ι) (c : ℝ)
    [HaveSun] {B : Base} [B.R.Full] {T : PlaceTower} (s : Spindle B.R)
    {N : Sky finiteKit B.R} (G : GLift N) (M : Sky.Screen B N (Physical.script T)) : Prop :=
  ∀ (p : Nat.Primes) (K : GField) {w}, 0 < w →
    ∀ (hx : 0 < (s.X w).rank) (m : ℕ) (t : ℝ) (D E : ALab finiteKit),
    let v := B.prime p
    let X := (s.X w).row hx
    let claim := WindPay (markers G) ρ c p K w (s.X w) (s.slot w K) m t D E
    claim v.canSpec.loss
      (v.canSun.ticks _ (v.system.mul (0 : v.system X) (seat G M p ℓ m t D E))) ∧
    ∀ [EvalRank] (e : v.Eval), claim (v.canSpec.evalLoss e)
      (e.canSun.ticks _ (e.system.mul (0 : e.system X) (seatEval G M e ℓ m t D E)))

class WindPayAPI : Prop where
  windPay {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : ZpMatRep ℓ (AbsGal ℚ) ι) (hρ : Interpolable ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ [HaveSun]
      {B : Base} [B.Regular] [B.R.Full] {T : PlaceTower} {s : Spindle B.R} {d : Flow B s}
      {N : Sky finiteKit B.R} {G : GLift N} {M : Sky.Screen B N (Physical.script T)},
      s.Valid B.pal Set.univ 1 → d.Good T → G.Good → M.Valid Set.univ Physical.rate 1 →
      Marking.Joint (d.marking T ⊔ M.mark G Physical.stencil) →
      PaymentLaw ρ c s G M

export WindPayAPI (windPay)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
