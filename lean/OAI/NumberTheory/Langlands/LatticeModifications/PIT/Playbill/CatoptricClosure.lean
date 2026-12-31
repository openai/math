module

public import OAI.NumberTheory.Langlands.LatticeModifications.Catoptric.Unseal
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Laser
import OAI.NumberTheory.Langlands.LatticeModifications.Spall
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.CloseLaser
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill

open Catoptric

variable [Serre.Available.{0}]
    {I D ι : Type} [AddCommGroup D] {M : Machine I}
    {B : Playbill M D ι} {o : Office M D} {b : ℕ}
    (s : B.Stocked b) (v : B.Sent o)
    {x y : B.seeds.Obj}

include s v

/-- Bare multiplier pays zero at every live plate if its entries vanish
through the window. -/
theorem spall (a : B.Across x y)
    (f : B.Multiplier x y) (d : Dark B.edict.st.U o.toViewer f)
    (t) (hx : B.roll.live x t) (hy : B.roll.live y t) : B.pays f t = 0 := by
  let := haveCastLaw
  let := openWater
  have w := v.fluent.aboard.sail.ward _ _ v.fluent.heading
    v.fluent.regular.toRates v.fluent.regular.stretch
  exact spall_of s v w a f d t hx hy

theorem pays_dark {f g : B.Multiplier x y} (a : B.Ray f) (a' : B.Ray g)
    (d : Dark B.edict.st.U o.toViewer (f - g))
    (t) (hx : B.roll.live x t) (hy : B.roll.live y t) :
    B.pays f t = B.pays g t := by
  rw [← sub_eq_zero, ← (facet s v).sub a a' hx hy]
  exact spall s v a.2 _ d t hx hy

/-- Through-window descent reaches actual display arrows. -/
theorem act_dark {Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint B.reader.heart} {r} (h : Y.Good r) (p : B.PrintFrame Y)
    {f g : B.Multiplier x y} (a : B.Ray f) (a' : B.Ray g)
    (d : Dark B.edict.st.U o.toViewer (f - g)) :
    B.act Y p f = B.act Y p g := by
  exact (laser s v h p).equal a a' (pays_dark s v a a' d)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
