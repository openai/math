module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.NarrowCost
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.PayAPI

/-!
# Payments on a narrow tape, from graph payments

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Mixed Arith Meters

class NarrowAPI : Prop where
  pay {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    [HaveSun] {B : Base} [B.Regular] [B.R.Full] [B.R.Ambient] [B.R.Excess]
    {T : PlaceTower} {s : Spindle B.R}
    {N : Sky finiteKit B.R} {G : GLift N} {M : Sky.Screen B N (Physical.script T)}
    (hs : s.Valid B.pal Set.univ 1) (hg : G.Good) (hv : M.Valid Set.univ Physical.rate 1)
    {ρ : ZpMatRep ℓ (AbsGal ℚ) ι} {c : ℝ} (hc : 0 < c)
    (hp : PaymentLaw ρ c s G M) :
    NarrowPay B s (markers G) ρ (4 * c * Real.log ℓ)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
