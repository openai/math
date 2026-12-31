module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Head
public import OAI.NumberTheory.Langlands.LatticeModifications.BrocadeInvoice
public import OAI.NumberTheory.Langlands.LatticeModifications.CounterLedger

/-! # Coupon reading on a single unary axis -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Mandate Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
  {H : Head P}

/-- Yaw name and its annual price. -/
abbrev levy (H : Head P) (d) (X : H.D.Rig) (z : (H.counter d X).Yaw) :
    H.k.province.O.Fee :=
  (H.price d X).read ((H.counter d X).costs.cost (qr z))

lemma levy_smul {d} {X : H.D.Rig} (z : (H.counter d X).Yaw) (u : ℚ) :
    levy H d X (u • z) = (u:ℝ) • levy H d X z := by
  unfold levy
  rw [map_smul, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, Rat.cast_smul_eq_qsmul]

lemma levy_val {d} {X : H.D.Rig} (e : (H.counter d X).E) :
    levy H d X e.val = (H.price d X).read ((H.counter d X).costs.eCost e) := rfl

lemma levy_coupon {d} {X : H.D.Rig} {z : (H.counter d X).Yaw}
    {m : Brocade (H.rise.shape H.rise.base)} {c n U}
    (ord : H.rise.Ordinary) (t : m.Trade H.D.A c n)
    (pr : m.Prices c n U X ((H.counter d X).costs.cost (qr z))) :
    levy H d X z = H.k.coupon m c n U := by
  have h := H.k.ordinary ord X
  rw [H.k.coupon_eq t h pr, ← H.k.bill_on X h]
  rfl

/-- Actual unary pose price for the levy. -/
abbrev tune (H : Head P) (d) (X : H.D.Rig) (z : (H.counter d X).Yaw)
    (x : P.s.q.Pair) : ℝ :=
  levy H d X z (H.k.province.site P.s.q x)

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
