module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mint.Tails
public import OAI.NumberTheory.Langlands.DG.Mist
public import OAI.NumberTheory.Langlands.Price.Factor
import OAI.NumberTheory.Langlands.Price.Display

/-! # A glowing mint -/

@[expose] public section

namespace OAI.NumberTheory.Langlands
open _root_.CategoryTheory DG

namespace Price.Factor
variable {C D : TriCat.{0}} {P : Price C} {Q : Price D}

lemma pull {F : C ⥤ D} {a : C → C} {b : D → D} {w : ℝ}
    (h : Q.Factor Q b w) (d : P.Display Q F)
    (e : ∀ x, b (F.obj x) ≅ F.obj (a x)) :
    P.Factor P a w where
  nonneg := h.nonneg
  charge x := by rw [← d.charge,← Q.Z_iso (e x),h.charge,d.charge]
  mass x := by rw [← d.mass,← Q.mass_iso (e x),h.mass,d.mass]
  high g := d.high_iff.mp (Q.high_iso (h.high (d.high g)) (e _))
  low g := d.low_iff.mp (Q.low_iso (h.low (d.low g)) (e _))

end Price.Factor

namespace LatticeModifications.Mint

structure Glows {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {H : Heart} (Y : Mint H) (s : ActionA H.C N)
    (t : Play Y.metal.C N) : Prop where
  good : Y.Good 1
  coherent : t.Coherent
  rises : Nonempty (s.ModData t.action Y.rise)
  factor (a) : Y.metal.price.Factor Y.metal.price (fun x => t.action x a) (len N a)
  cloud : ∃ m : Mist, m.Cloudy t.obj
  lit : Calibration.Lit t.action Y.metal.price

end LatticeModifications.Mint
end OAI.NumberTheory.Langlands
