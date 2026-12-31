module

public import OAI.NumberTheory.Langlands.LatticeModifications.Poster
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Rote
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Hum
import OAI.NumberTheory.Langlands.OcarinaTurn
import OAI.NumberTheory.Langlands.MeasuredOp

/-!
# Palace years hum at all widths
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Palace

open ArithmeticIntersections Arith Couture

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  (W : Palace S) [W.Practiced]

theorem hum_poster (p : Nat.Primes) (e : (W.B.prime p).Eval) (w : ℝ)
    (h : (W.venue p e).Aligned (len W.B.R.N.op)) :
    (W.hall.year (W.poster p e w)).Hum (.id _) where
  rank := h
  rote := by
    let := (W.act p e).minusQ
    exact (W.act p e).A.wearsNeg (Cloud.normalize w) (W.act p e).emb (W.rote p e _)

end OAI.NumberTheory.Langlands.LatticeModifications.Palace
