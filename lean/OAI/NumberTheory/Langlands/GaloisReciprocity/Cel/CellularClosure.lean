module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Cellular
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Daybreak
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SignedClosure

/-!
# Cell explicit formula from the mixed inequality
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

universe u

theorem cellular : Cellular.{u} := by
  let : Primer := ⟨_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.scalar_exists⟩
  let := _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.signedTheory
  exact derive

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
