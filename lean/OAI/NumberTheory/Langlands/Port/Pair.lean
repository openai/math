module

public import OAI.NumberTheory.Langlands.Port.Tensor
import OAI.NumberTheory.Langlands.AcBasic

/-! # Pairing passes through ports -/

public section

namespace OAI.NumberTheory.Langlands.Port

open scoped Ac

theorem through_tensor {C : Ac} [Tensor C]
    (F : C → Type*)
    (through : ∀ {X Y : C}, Port X Y → F X → F Y)
    (pair : ∀ {X Y : C}, F X → F Y → F (X ⊗ₒ Y))
    (empty : ∀ X : C, F X)
    (carry : ∀ {X Y : C}, IsoA X Y → F X → F Y)
    (hempty : ∀ X Y : C, pair (empty X) (empty Y) = empty _)
    (hrefl : ∀ {X : C} (x : F X), carry (.refl X) x = x)
    (htrans : ∀ {X Y Z : C} (e : IsoA X Y) (f : IsoA Y Z) (x : F X),
      carry (e.trans f) x = carry f (carry e x))
    (hnat : ∀ {X Y Z W : C} (e : IsoA X Z) (f : IsoA Y W) (x : F X) (y : F Y),
      carry (e.tensor f) (pair x y) = pair (carry e x) (carry f y))
    (hassoc : ∀ {X Y Z : C} (x : F X) (y : F Y) (z : F Z),
      carry (tAssoc X Y Z) (pair (pair x y) z) = pair x (pair y z))
    (hbraid : ∀ {X Y : C} (x : F X) (y : F Y), carry (tBraid X Y) (pair x y) = pair y x)
    (hmk : ∀ {X Y : C} (Z : C) (e : IsoA (X ⊗ₒ Z) Y) (x : F X),
      through (.mk Z e) x = carry e (pair x (empty Z)))
    {X Y Z W : C} (p : Port X Z) (q : Port Y W) (x : F X) (y : F Y) :
    through (p.tensor q) (pair x y) = pair (through p x) (through q y) := by
  have hsymm {X Y Z : C} (x : F X) (y : F Y) (z : F Z) :
      carry (tAssoc X Y Z).symm (pair x (pair y z)) = pair (pair x y) z := by
    rw [← hassoc, ← htrans, IsoA.self_trans_symm, hrefl]
  cases p; cases q
  rw [tensor_mk, hmk, ← hempty, hmk, hmk]
  simp only [tInterchange, htrans, hassoc, hnat, hrefl, hsymm, hbraid]

end OAI.NumberTheory.Langlands.Port
