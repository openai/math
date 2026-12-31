module
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Prelude
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Sally

/-! # Unary sales on paid brackets -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee.Wages
open PIT Supply Peak Lighthouse Rees Cleaver

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
variable [Serre.Available.{0}] {I : Type} {M : Machine I}
variable {j : Jubilee P} {r : Cab M P} {s : Staff M} {c : Census}
variable {R i : ℚ} (W : j.Wages r c s) (w : i ∈ Rees.Window R)
variable {a} (o : Bracket.Open (j.duo r s) R a)
include W w o

theorem unaryX (e : a.right.yaw = 0) (k : Bool) :
    Fissure.Sale r.wheel (width a) P.X.slots
      (((j.booth r s).chest a).vault k)
      ((j.portCaller r s).fee.cut a.left.yaw k) := by
  rw [booth, Lighthouse.booth_left _ _ _ e]
  exact unary_sale (i := j.sailX r s)
    W.start.good.left (reinsX W.powder W.chest) W.powder.receives.sealed
    W.powder.turn.valid.province.sound
    (W.radiance.ready o _ w).flat.valid.pos.le
    (W.radiance.row o _ w).left.yaw.live.valid _ _ _

theorem unaryY (e : a.left.yaw = 0) (k : Bool) :
    Fissure.Sale r.wheel (width a) P.Y.slots
      (((j.booth r s).chest a).vault k)
      ((j.starboardCaller r s).fee.cut a.right.yaw k) := by
  rw [booth, Lighthouse.booth_right _ _ _ e]
  exact unary_sale (i := j.sailY r s)
    W.start.good.right (reinsY W.powder W.chest) W.powder.receives.sealed
    W.powder.turn.valid.province.sound
    (W.radiance.ready o _ w).flat.valid.pos.le
    (W.radiance.row o _ w).right.yaw.live.valid _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee.Wages
