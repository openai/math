module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Cake.Icon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TranslateCompat

/-!
# Ferry by window translation
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections Fwd.Delivery
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {t : ETape P crumb}

theorem Cake.ferry_valid (ht : t.Valid) (V : Set Nat.Primes) :
    (ferry t).Valid V := by
  constructor
  intro w p a b c d _ _ _ he
  have h : Arith.width a b = Arith.width c d := by rw [Arith.width, Arith.width, he]
  rw [ferry_move h]
  have := ht.places.spec (Set.mem_univ p)
  exact ⟨fun x => (P.place p).deg_translate h x,
    ((P.place p).translate h _).map_inf, ((P.place p).translate h _).map_sup,
    (P.spec p).translate_sp h _⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
