module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Shop
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness
import OAI.NumberTheory.Langlands.Price.IntegralBasic
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# True wages in enhancement
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open DG

private lemma equal {H : Heart} {Y : Mint H} (y : Y.Good 1) (x) :
    Y.metal.price.Z (Y.lift x).1 = (len H.C x : ℂ) := by
  have z : Y.metal.price.Icc 0 0 (Y.lift x).1 := by
    -- cf. Metal.ok_zero
    constructor
    · simpa using y.metal.integral (-1) (Y.lift x).1
        (Y.metal.price.high_mono (Y.lift x).2.1 (by norm_num))
    · simpa using (y.metal.integral.low_iff (k := 0) (p := -(1:ℝ)/2 + 1)
        (by norm_num) (by norm_num)).mp (Y.lift x).2.2
  rw [Y.metal.price.Z_pure z, y.mass]
  simp

theorem truthful [RoofLaw] [CoinLaw] [Test.TariffLaw] : CandorLaw where
  candor {_ _ _ Y} c y := {
    good := y
    priced := c.rich.priced y.metal.complete
    positive := c.positive
    clean := Test.clean c.rich.resolves
    draws := c.shadow y
    paid := fun {x p} live =>
      (Y.metal.price.Z_iso (((c.shadow y).some.vertex x).iso p live)).trans (equal y _)
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
