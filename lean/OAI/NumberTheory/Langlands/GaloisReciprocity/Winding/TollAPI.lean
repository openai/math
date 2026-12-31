module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.SpeedPay
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.PayAPI

/-!
# Toll bound by entropy doubling

Works irrespective of slot losses or height.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Arith Meters Price Real

class TollAPI : Prop where
  toll [HaveSun] {B : Base} [B.Regular] [B.R.Full]
    {T : PlaceTower} {N : Sky finiteKit B.R} {G : GLift N}
    {M : Sky.Screen B N (Physical.script T)}
    (hg : G.Good) (hv : M.Valid Set.univ Physical.rate 1)
    (p : Nat.Primes) (ℓ m : ℕ) [Fact ℓ.Prime] (hm : 0 < m)
    (D E : ALab finiteKit) (hD : ∀ x : D, ℓ^m • x = 0)
    (hE : 1 < Nat.card E) (t : ℝ) (ht : 0 < t)
    {K : GField} (A : K.G → D →+ E)
    (X : Row B.R.B) {w : ℝ} {P : Profile K.G → X.bdl.Cut}
    (hs : IsSlots X.bdl 1 w P)
    {b} (I : FBand b) (c : K.G → ℝ) (hc : 0 ≤ c)
    (hw : (coat I c).mass ≤ w) (κ : ℝ) (hk : 0 ≤ κ) :
    let u := B.prime p
    let Y := G.row 1 (D.prod E).lab
    let q := u.canSun.ticks (X * Y) (u.system.mul 0 (seat G M p ℓ m t D E))
    let marks := fun i => (markers G).mark (graph D E (A i))
    Under (fun z => q (⨆ i, strike X.bdl Y.bdl P I marks c κ z i))
      (X.dim * (log (Nat.card D) * t / √(log (Nat.card E))))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
