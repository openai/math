module
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Menu
import OAI.NumberTheory.Langlands.LatticeModifications.Locker.Elbow
import OAI.NumberTheory.Langlands.LatticeModifications.Gild.ElevClosure

/-!
# Bare and Marker salons are stocked
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveLocale] {p : Nat.Primes} {l : S.Scope p}

theorem menu (g : Rise l Unit) (o : g.Ordinary)
    (portrait : (l.setting Unit).Portrait) : Moray.Menu g := by
  exact Locker.menu_of_fare (Gild.fare g) o portrait

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
