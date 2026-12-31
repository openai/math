module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Cast
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Ahead
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics

/-!
# Owner's axis shear as an active stage turn

The `Peg` predicate here is spelled out. We only require information on
the panel itself; e.g. a main probe can ignore the auxiliary string
vertices, and an auxiliary probe can ignore every main vertex.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin

open ArithmeticGeometry.Langlands

open FieldSetup Digit Fr

class Spotting : Prop where
  light {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {w : S.Reading}
    (X : q.Loupe w) (i : S.clock.Osc) {J : Pin} {t j}
    (ht : Ordered p q.shape (w i.1) t) (op : J.Open)
    (hs : Slot S J t i.1 j) :
    Nonempty (Spotlight X.center (w i.1) t i.1 j J (fun y d exact ↦
      ∃ a, ∃ w' : ℚ, ∃ u, X.Writes y i.1 J.depth a ∧ 0 ≤ w' ∧ d = Real.log p * w' ∧
        (q.tag i.1).α ∣ a (q.shape.markCoord w i.1 i.2) - boxBracket p w' * u ∧
        (exact → IsUnit u)))

end OAI.NumberTheory.Langlands.LatticeModifications.Pin
