module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Art
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Kite
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.SeedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.InkClosure

/-! Closure. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fleet

set_option autoImplicit false

universe u

variable [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {f : Fleet R p}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

theorem Rigorous.opens (hf : f.Rigorous) (l : S.Scope p) :
    f.Opens.{u} l := by
  exact opens_of (CloseBox.brisk hf l) (CloseBox.wings hf l)

end OAI.NumberTheory.Langlands.LatticeModifications.Fleet

