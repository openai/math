module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Excellent
public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Currency
import OAI.NumberTheory.Langlands.LatticeModifications.Festival.SpecClosure

/-!
# Currency exchange by calibrated Festival (closure)
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace OZero

open scoped Ac

open ArithmeticIntersections Arith

variable [HaveSys] {B : Base} {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {f : Festival B P R}

theorem currency (cal : f.Calibrated p) (l : S.Scope p) (y : ℕ → S.QuakeShape) :
    Currency f l y := by
  intro I U r A hr q
  exact ⟨hr.exists_fastest, hr.actualMass, fun _ => Festival.unit_spec cal hr⟩

end OZero

namespace Palace

open ArithmeticIntersections Arith OZero

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  (W : Palace S) [W.Excellent]

theorem cashier :
    W.gears.Standard S ∧ ∀ p (l : S.Scope p) y, Currency W.f l y := by
  refine ⟨W.f.standard S, fun p l y => currency ?_ l y⟩
  let := W.center p
  exact (W.headliner.ready p).calibrated

end Palace
end OAI.NumberTheory.Langlands.LatticeModifications
